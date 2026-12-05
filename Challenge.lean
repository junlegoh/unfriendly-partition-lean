module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.SetTheory.Cardinal.Basic

/-- Some countable simple graph admits no unfriendly two-colouring. -/
public theorem UnfriendlyPartition.counterexample :
    ∃ (V : Type) (G : SimpleGraph V), Countable V ∧
      ¬ ∃ c : V → Bool, ∀ v : V,
        Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
        Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v} :=
  by sorry

