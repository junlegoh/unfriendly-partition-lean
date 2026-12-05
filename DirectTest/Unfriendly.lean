module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.CasesM
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! Local unfriendly inequalities on an ordinary simple graph. A chart
transports the actual cardinal inequality to a finite majority calculation. -/
namespace DirectTest

open scoped BigOperators

def UnfriendlyAt {V : Type} (G : SimpleGraph V) (c : V → Bool) (v : V) : Prop :=
  Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
    Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}

def tally {I : Type} [Fintype I] (f : I → Bool) (b : Bool) : Nat :=
  ∑ i, if f i = b then 1 else 0

theorem chart_minority {V I : Type} [Fintype I] (G : SimpleGraph V)
    (c : V → Bool) (v : V) (f : I → V)
    (hinj : Function.Injective f) (covers : ∀ w, G.Adj v w ↔ ∃ i, f i = w)
    (h : UnfriendlyAt G c v) :
    tally (fun i => c (f i)) (c v) ≤ tally (fun i => c (f i)) (!(c v)) := by
  classical
  have card (b : Bool) : Cardinal.mk {w : V // G.Adj v w ∧ c w = b} =
      (tally (fun i => c (f i)) b : Cardinal) := by
    let e : {i : I // c (f i) = b} → {w : V // G.Adj v w ∧ c w = b} :=
      fun i => ⟨f i.val, (covers _).2 ⟨_,rfl⟩, i.property⟩
    have hbij : Function.Bijective e := by
      constructor
      · intro i j eq; exact Subtype.ext (hinj (congrArg Subtype.val eq))
      · rintro ⟨w,hw,hc⟩
        obtain ⟨i,rfl⟩ := (covers w).1 hw
        exact ⟨⟨i,hc⟩, rfl⟩
    rw [← Cardinal.mk_congr (Equiv.ofBijective e hbij), Cardinal.mk_fintype]
    congr 1
    simp [Fintype.card_subtype, tally, Finset.sum_boole]
  have neq (x y : Bool) : (x ≠ y) = (x = !y) := by cases x <;> cases y <;> decide
  unfold UnfriendlyAt at h
  simp only [neq, card, Nat.cast_le] at h
  exact h

end DirectTest
