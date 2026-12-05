module

public import DirectTest

private theorem expanded_existence_statement :
  ∃ (V : Type) (G : SimpleGraph V), Countable V ∧
    ¬ ∃ (c : V → Bool), ∀ (v : V),
      Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤
      Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v} :=
  DirectTest.exists_countable_graph_no_unfriendly_colouring

set_option pp.funBinderTypes true in
#check expanded_existence_statement
#print axioms expanded_existence_statement
