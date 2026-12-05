module

public import DirectTest.Cells

@[expose] public section
namespace DirectTest
noncomputable section

private theorem output_unique {i k a b c} (h : i < k)
    (ha : Mono c (stars i k false) a) (hb : Mono c (stars i k false) b) : a = b := by
  have hp := (cell_nonempty h).1
  have pos : 0 < size (.star i k 0 false) := by simp [size,h,hp]
  apply mono_unique pos
  · intro v hv; exact ha v (star_member hp hv)
  · intro v hv; exact hb v (star_member hp hv)

/-- With only no answers ahead, successive monochromatic cells in row i
agree. Their common reader colour determines the terminals of row i. -/
theorem yes_of_no_later {c} (good : Good c) (i : Nat)
    (none : ∀ k, i < k → ¬ (signals good k).Yes) : (signals good i).Yes := by
  have start := Nat.lt_succ_self i
  obtain ⟨b,hb⟩ := no_mono start good _ (none _ start)
  have row (n : Nat) : Mono c (whole i (i+1+n)) b := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      have hk : i < i+1+n := Nat.lt_of_lt_of_le start (Nat.le_add_right _ _)
      have ht := Nat.lt_succ_of_lt hk
      obtain ⟨a,ha⟩ := no_mono ht good _ (none _ ht)
      have copied := no_copy hk good _ (none _ hk) (mono_add.1 ha).1
      have eq := output_unique hk (mono_add.1 copied).1 (mono_add.1 ih).1
      exact eq ▸ ha
  have ref := (signals good i).fidelity good (mono_add.1 hb).1
  apply (signals good i).of_terminals good
  rw [← ref]
  apply row_terminals good
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  exact (mono_add.1 (row n)).2

/-- Any later yes would send the opposite of the reference colour back
to the first outputs in an already-yes row. -/
theorem no_later_of_yes {c} (good : Good c) {i : Nat} (yes : (signals good i).Yes)
    {j : Nat} (ij : i < j) : ¬ (signals good j).Yes := by
  intro later
  have major := (signals good i).certifies good yes
  have back (n k : Nat) (hk : i < k) (last : (signals good (k+n)).Yes) :
      Mono c (stars i k false) (!(signals good i).s) := by
    induction n generalizing k with
    | zero => exact yes_output hk good _ last major
    | succ n ih =>
      by_cases y : (signals good k).Yes
      · exact yes_output hk good _ y major
      · have tail := ih (k+1) (Nat.lt_succ_of_lt hk)
            (by rwa [show k+1+n = k+Nat.succ n by linarith])
        exact (mono_add.1 (no_copy hk good _ y tail)).1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ij)
  have bad := (signals good i).fidelity good (back n (i+1) (Nat.lt_succ_self i) later)
  have impossible (b : Bool) : (!b) ≠ b := by cases b <;> decide
  exact impossible _ bad

/-- A column answers yes exactly when every later column answers no. -/
theorem yes_iff_no_later {c} (good : Good c) (i : Nat) :
    (signals good i).Yes ↔ ∀ j, i < j → ¬ (signals good j).Yes :=
  ⟨fun y _ h => no_later_of_yes good y h, yes_of_no_later good i⟩

private theorem no_unfriendly_colouring :
    ¬ ∃ c : Vertex → Bool, ∀ v, UnfriendlyAt graph c v := by
  rintro ⟨c,good⟩
  by_cases ex : ∃ i, (signals good i).Yes
  · obtain ⟨i,hi⟩ := ex
    have step := Nat.lt_succ_self i
    have later := (yes_iff_no_later good i).mp hi
    exact later (i+1) step ((yes_iff_no_later good (i+1)).mpr
      (fun j hk => later j (lt_trans step hk)))
  · exact ex ⟨0,yes_of_no_later good 0 (fun k _ y => ex ⟨k,y⟩)⟩

theorem exists_countable_graph_no_unfriendly_colouring :
    ∃ (V : Type) (G : SimpleGraph V), Countable V ∧
      ¬ ∃ c : V → Bool, ∀ v, UnfriendlyAt G c v :=
  ⟨Vertex, graph, countable_vertices, no_unfriendly_colouring⟩

end
end DirectTest
