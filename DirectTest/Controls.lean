module

public import DirectTest.Counts

@[expose] public section

namespace DirectTest
noncomputable section

/-- The colours forced at the reference pair and the two matched test halves. -/
structure Signals (c : Vertex → Bool) (k : Nat) where
  s : Bool
  bit : Bool → Bool
  ref : Mono c (one (.ref k false)) s
  inv : Mono c (one (.ref k true)) (!s)
  test : ∀ j, Mono c (one (.test k false j)) (bit j)
  partner : ∀ j, Mono c (one (.test k true j)) (!(bit j))

def Signals.Yes {c k} (x : Signals c k) := ∃ j, x.bit j = x.s

local macro "sizes" : tactic => `(tactic|
  simp only [Multiset.card_add, tests, card_one, size, ite_eq_right Bool.false_ne_true,
    ite_true, ite_false, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *)

theorem first_card (k) : Multiset.card (stars k (k+1) false) = 5*m k := by
  rw [card_stars (Nat.lt_succ_self k),first]; simp

theorem signals_exist {c} (good : Good c) (k : Nat) : Nonempty (Signals c k) := by
  have f := card_users k false
  have t := card_users k true
  obtain ⟨a,ha⟩ := (refPrimeChart k).odd good (4*m k + Multiset.card (users k true))
    (by rw [Multiset.card_add,Multiset.card_add,first_card]; sizes; linarith)
  have hf := (refChart k).force (b:=a) good (by
    rw [margin_add,margin_add,margin_mono ha]
    have b := (margin_bounds c a (tests k false)).1
    have u := (margin_bounds c a (users k false)).1
    have f' := users_count k false
    sizes; linarith)
  have th (j : Bool) : ∃ b, Mono c (one (.test k false j)) b :=
    (testChart k j).odd good (7*m k + Multiset.card (users k false)) (by sizes; linarith)
  choose b hb using th
  refine ⟨⟨!a,b,hf,by simpa using ha,hb,?_⟩⟩
  intro j
  apply (partnerChart k j).force good
  rw [margin_add,margin_mono (hb j)]
  have u := (margin_bounds c (b j) (users k true)).1
  have t' := users_count k true
  sizes; linarith

noncomputable def signals {c} (good : Good c) (k) : Signals c k := (signals_exist good k).some

/-- The two reversals recover any unanimous first output colour. -/
theorem Signals.fidelity {c k} (x : Signals c k) (good : Good c) {b}
    (h : Mono c (stars k (k+1) false) b) : b = x.s := by
  have forced := (refPrimeChart k).force (b:=b) good (by
    rw [margin_add,margin_add,margin_mono h,first_card]
    have r := (margin_bounds c b (one (.ref k false))).1
    have u := (margin_bounds c b (users k true)).1
    have t := users_count k true
    sizes; linarith)
  have eq := mono_unique (g:=.ref k true) (by exact Nat.mul_pos (by decide) (scale_pos _)) forced x.inv
  simpa using congrArg (fun b : Bool => !b) eq

theorem Signals.of_terminals {c k} (x : Signals c k) (good : Good c)
    (h : Mono c (one (.terminal k)) (!x.s)) : x.Yes := by
  refine ⟨false,?_⟩
  have z := (testChart k false).force (b:=!x.s) good (by
    simp only [margin_add,margin_mono h]
    have r := (margin_bounds c (!x.s) (one (.ref k false))).1
    have p := (margin_bounds c (!x.s) (one (.test k true false))).1
    have u := (margin_bounds c (!x.s) (users k false)).1
    have f := users_count k false
    sizes; linarith)
  exact mono_unique (g:=.test k false false) (by exact Nat.mul_pos (by decide) (scale_pos _))
    (x.test false) (by simpa using z)

/-- One agreeing half suffices to force a terminal margin of at least two. -/
theorem Signals.certifies {c k} (x : Signals c k) (good : Good c) (yes : x.Yes) :
    2 ≤ margin c (!x.s) (one (.terminal k)) := by
  obtain ⟨j,hj⟩ := yes
  have t := card_users k false
  have win := margin_strict (testChart k j) good (hj ▸ x.test j)
    (by exact Nat.mul_pos (by decide) (scale_pos _))
    (7*m k + Multiset.card (users k false)) (by sizes; linarith)
  have p := (margin_bounds c x.s (one (.test k true j))).1
  have u := (margin_bounds c x.s (users k false)).1
  have f := users_count k false
  simp only [margin_add,margin_mono x.ref] at win
  rw [margin_neg]
  sizes; linarith

end
end DirectTest
