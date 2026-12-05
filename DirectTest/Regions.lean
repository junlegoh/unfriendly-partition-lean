module

public import DirectTest.Graph

@[expose] public section
namespace DirectTest
open scoped BigOperators
noncomputable section
open Classical
attribute [local instance] propDecidable

abbrev Bag := Multiset Vertex

/-- All vertices of a finite collection of banks, with no repetitions. -/
def fibre (g : Bank) : Finset Vertex :=
  Finset.univ.map ⟨Sigma.mk g, fun _ _ h => by cases h; rfl⟩
@[simp] theorem mem_fibre (v : Vertex) (g) : v ∈ fibre g ↔ v.1 = g := by
  rcases v with ⟨a,j⟩
  constructor
  · intro h; obtain ⟨i,_,e⟩ := Finset.mem_map.mp h; exact (congrArg Sigma.fst e).symm
  · rintro rfl; exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
@[simp] theorem card_fibre (g) : (fibre g).card = size g := by simp [fibre]

def collect (s : Finset Bank) : Finset Vertex := s.biUnion fibre
@[simp] theorem mem_collect (v : Vertex) (s) : v ∈ collect s ↔ v.1 ∈ s := by
  simp [collect]
@[simp] theorem card_collect (s : Finset Bank) :
    (collect s).card = ∑ g ∈ s, size g := by
  unfold collect
  rw [Finset.card_biUnion]
  · simp
  · intro a _ b _ ne
    exact Finset.disjoint_left.mpr fun v h j => ne ((mem_fibre v a).mp h |>.symm.trans ((mem_fibre v b).mp j))

def one (g : Bank) : Bag := (fibre g).val
def rowBanks (k : Nat) (b : Bool) :=
  (Finset.range k).image (fun i => Bank.voter i k b)
def starBanks (i k : Nat) (b : Bool) :=
  (Finset.range (cell i k).outputs).image (fun p => Bank.star i k p b)
def users (k : Nat) (b : Bool) : Bag := (collect (rowBanks k b)).val
def stars (i k : Nat) (b : Bool) : Bag := (collect (starBanks i k b)).val
def whole (i k : Nat) : Bag := stars i k false + stars i k true
def tests (k : Nat) (prime : Bool) : Bag :=
  one (.test k prime false) + one (.test k prime true)
def switches (i k : Nat) : Bag := one (.voter i k false) + one (.voter i k true)

@[simp] theorem card_one (g) : Multiset.card (one g) = size g := card_fibre g
@[simp] theorem card_users (k b) : Multiset.card (users k b) + 1 = m k := by
  change (collect _).card + 1 = _
  rw [card_collect, rowBanks, Finset.sum_image]
  · apply Eq.trans _ (total_voters k)
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [size,Finset.mem_range.mp hi]
  · intro a _ b _ h; injection h
@[simp] theorem card_stars {i k} (h : i < k) (b : Bool) :
    Multiset.card (stars i k b) = (cell i k).outputs * (if b then (cell i k).leaves else 1) := by
  change (collect _).card = _
  rw [card_collect, starBanks, Finset.sum_image]
  · calc
      _ = ∑ _p ∈ Finset.range (cell i k).outputs, (if b then (cell i k).leaves else 1) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [size,h,Finset.mem_range.mp hp]
      _ = _ := by simp
  · intro a _ b _ h; injection h

@[simp] theorem card_whole {i k} (h : i < k) : Multiset.card (whole i k) = d i k := by
  simp [whole,card_stars h,d,Shape.size,Nat.mul_add,Nat.add_comm]

def Mono (c : Vertex → Bool) (n : Bag) (b : Bool) := ∀ v ∈ n, c v = b
theorem mono_add {c X Y b} : Mono c (X+Y) b ↔ Mono c X b ∧ Mono c Y b := by
  simp [Mono, or_imp, forall_and]

/-- Unfriendly at every vertex of the actual countable graph. -/
abbrev Good (c : Vertex → Bool) := ∀ v, UnfriendlyAt graph c v

/-- An exact neighbourhood multiset for every vertex of a bank. -/
structure Chart (g : Bank) (n : Bag) : Prop where
  nodup : n.Nodup
  mem : ∀ v : Vertex, v ∈ n ↔ near g v.1

def votes (c : Vertex → Bool) (b : Bool) (s : Bag) : Nat :=
  Multiset.card (s.filter (fun v => c v = b))

def margin (c : Vertex → Bool) (b : Bool) (n : Bag) : Int :=
  (votes c b n : Int) - votes c (!b) n

theorem votes_total (c b s) : votes c b s + votes c (!b) s = Multiset.card s := by
  have hn : (fun v => c v = !b) = (fun v => ¬c v = b) := by
    funext v; apply propext; cases b <;> cases c v <;> decide
  unfold votes
  simp_rw [hn]
  rw [← Multiset.card_add, Multiset.filter_add_not]
@[simp] theorem margin_add (c b X Y) :
    margin c b (X+Y) = margin c b X + margin c b Y := by
  simp [margin,votes,Multiset.filter_add]; ring
@[simp] theorem margin_neg (c b n) : margin c (!b) n = -margin c b n := by
  simp [margin]
theorem margin_bounds (c b n) : -(Multiset.card n : Int) ≤ margin c b n ∧ margin c b n ≤ Multiset.card n := by
  have t : (votes c b n : Int) + votes c (!b) n = Multiset.card n := by exact_mod_cast votes_total c b n
  unfold margin; constructor <;> linarith [Int.natCast_nonneg (votes c b n), Int.natCast_nonneg (votes c (!b) n)]
theorem margin_mono {c b n} (h : Mono c n b) : margin c b n = Multiset.card n := by
  have eq : n.filter (fun v => c v = b) = n := Multiset.filter_eq_self.mpr h
  have z := votes_total c b n
  have p : votes c b n = Multiset.card n := congrArg Multiset.card eq
  rw [p] at z
  have hz : votes c (!b) n = 0 := by linarith
  simp [margin,p,hz]

theorem Chart.minority {g n} (h : Chart g n) {c} (good : Good c)
    (v : Vertex) (hv : v.1 = g) : margin c (c v) n ≤ 0 := by
  let s : Finset Vertex := ⟨n,h.nodup⟩
  have cover : ∀ w, graph.Adj v w ↔ ∃ j : ↥s, j.val = w := by
    intro w
    rw [show graph.Adj v w ↔ near g w.1 from hv ▸ Iff.rfl, ← h.mem]
    exact ⟨fun hw => ⟨⟨w,hw⟩,rfl⟩,fun ⟨j,hj⟩ => hj ▸ j.property⟩
  have hm := chart_minority graph c v (fun j : ↥s => j.val) Subtype.coe_injective cover (good v)
  have count (b : Bool) : tally (fun j : ↥s => c j.val) b = votes c b n := by
    change _ = (s.filter (fun w => c w = b)).card
    unfold tally
    calc
      _ = ∑ w ∈ s, (if c w = b then 1 else 0 : Nat) := Finset.sum_attach s _
      _ = _ := by simp [Finset.sum_boole]
  rw [count,count] at hm
  unfold margin; exact sub_nonpos.mpr (by exact_mod_cast hm)

theorem Chart.force {g n c b} (h : Chart g n) (good : Good c)
    (pos : 0 < margin c b n) : Mono c (one g) (!b) := by
  intro v hv
  have hh := h.minority good v ((mem_fibre v g).1 hv)
  by_contra ne
  have eq : c v = b := by cases b <;> cases he : c v <;> simp_all
  rw [eq] at hh; exact (not_lt_of_ge hh) pos

theorem Chart.odd {g n c} (h : Chart g n) (good : Good c) (q : Nat)
    (hn : Multiset.card n = q+q+1) : ∃ b, Mono c (one g) b := by
  have z := votes_total c true n
  have ne : votes c true n ≠ votes c false n := by
    intro eq
    change votes c true n + votes c false n = _ at z
    rw [eq,hn] at z
    omega
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨_,h.force (b:=false) good (by unfold margin; apply sub_pos.mpr; exact_mod_cast lt)⟩
  · exact ⟨_,h.force (b:=true) good (by unfold margin; apply sub_pos.mpr; exact_mod_cast gt)⟩

end
end DirectTest
