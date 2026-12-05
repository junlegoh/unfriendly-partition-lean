module

public import DirectTest.Regions

@[expose] public section
namespace DirectTest
noncomputable section
open Classical

private theorem memOne (v : Vertex) (g) : v ∈ one g ↔ v.1 = g := mem_fibre v g
private theorem memUsers (v : Vertex) (k b) :
    v ∈ users k b ↔ ∃ i < k, Bank.voter i k b = v.1 := by
  change v ∈ collect _ ↔ _
  simp [rowBanks]
private theorem memStars (v : Vertex) (i k b) :
    v ∈ stars i k b ↔ ∃ p < (cell i k).outputs, Bank.star i k p b = v.1 := by
  change v ∈ collect _ ↔ _
  simp [starBanks]
private theorem ndOne (g) : (one g).Nodup := (fibre g).nodup
private theorem ndUsers (k b) : (users k b).Nodup := (collect _).nodup
private theorem ndStars (i k b) : (stars i k b).Nodup := (collect _).nodup

/-- Empty banks have no representatives in the vertex type. -/
private def Valid : Bank → Prop
  | .voter i k _ => i < k
  | .star i k p _ => i < k ∧ p < (cell i k).outputs
  | _ => True
private theorem valid (v : Vertex) : Valid v.1 := by
  obtain ⟨g,j⟩ := v
  cases g with
  | voter i k b =>
    change i < k
    by_contra h
    exact Nat.not_lt_zero j.val (by simpa [size,h] using j.isLt)
  | star i k p b =>
    change i < k ∧ p < (cell i k).outputs
    by_contra h
    exact Nat.not_lt_zero j.val (by simpa [size,h] using j.isLt)
  | _ => trivial

-- All bank neighbourhoods below are disjoint unions. The checks reduce to
-- comparing constructors, column numbers, the half bit, and the owner index.
local macro "bank_simp" : tactic => `(tactic|
  (simp_all [near,link,Valid,memOne,memUsers,memStars,
    and_assoc,Multiset.mem_add] <;> first | tauto | (aesop) | (push_neg; intros; subst_vars; linarith)))
local macro "check_chart" : tactic => `(tactic|
  (constructor
   · simp only [tests,whole,switches,Multiset.nodup_add,ndOne,ndStars,ndUsers,
       true_and,and_true,Multiset.disjoint_left]
     repeat' apply And.intro
     all_goals intro v; rcases v with ⟨g,j⟩; cases g <;> (repeat' cases_type Bool) <;> bank_simp
   · intro v; have ok := valid v
     rcases v with ⟨g,j⟩; cases g <;>
       simp only [tests,whole,switches,Multiset.mem_add,memOne,memUsers,memStars] <;>
       (repeat' cases_type Bool) <;> bank_simp))

theorem refPrimeChart (k) : Chart (.ref k true)
    (stars k (k+1) false + one (.ref k false) + users k true) := by check_chart

theorem refChart (k) : Chart (.ref k false)
    (one (.ref k true) + tests k false + users k false) := by check_chart

theorem testChart (k b) : Chart (.test k false b)
    (one (.terminal k) + one (.ref k false) + one (.test k true b) + users k false) := by
  check_chart

theorem partnerChart (k b) : Chart (.test k true b)
    (one (.test k false b) + users k true) := by check_chart

theorem voterChart {i k} (hi : i < k) (b) : Chart (.voter i k b)
    (whole i k + stars i (k+1) false + one (.ref k b) + tests k b) := by check_chart

theorem readerChart {i k p} (_hi : i < k) : Chart (.star i k p true)
    (one (.terminal i) + one (.star i k p false) + switches i k) := by check_chart

theorem firstOutputChart (i p) : Chart (.star i (i+1) p false)
    (one (.ref i true) + one (.star i (i+1) p true) + switches i (i+1)) := by check_chart

theorem nextOutputChart {i k} (hi : i < k) (p) : Chart (.star i (k+1) p false)
    (switches i k + one (.star i (k+1) p true) + switches i (k+1)) := by check_chart

end
end DirectTest
