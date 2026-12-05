module

public import DirectTest.Counts

@[expose] public section

namespace DirectTest
noncomputable section

theorem star_member {i k p b} (hp : p < (cell i k).outputs) {v : Vertex}
    (hv : v ∈ one (.star i k p b)) : v ∈ stars i k b := by
  apply (mem_collect _ _).2
  rw [(mem_fibre _ _).1 hv]
  exact Finset.mem_image.mpr ⟨p,Finset.mem_range.mpr hp,rfl⟩

theorem mono_stars {c i k b a}
    (h : ∀ p < (cell i k).outputs, Mono c (one (.star i k p b)) a) :
    Mono c (stars i k b) a := by
  intro v hv
  obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp ((mem_collect _ _).1 hv)
  exact h p (Finset.mem_range.mp hp) v ((mem_fibre _ _).2 eq.symm)

theorem star_valid {i k p b} (j : Fin (size (.star i k p b))) :
    i < k ∧ p < (cell i k).outputs := by
  by_contra h
  exact Nat.not_lt_zero j.val (by simpa [size,h] using j.isLt)

/-- Infinitely many actual readers, and only finitely many test neighbours:
the infinite-degree step is an inequality of cardinals. -/
theorem row_terminals {c} (good : Good c) (i b)
    (all : ∀ k, i < k → Mono c (stars i k true) b) :
    Mono c (one (.terminal i)) (!b) := by
  classical
  intro v hv
  have vt := (mem_fibre _ _).1 hv
  apply opposite_of_ne
  intro same
  let Opp := {w : Vertex // graph.Adj v w ∧ c w ≠ c v}
  let Same := {w : Vertex // graph.Adj v w ∧ c w = c v}
  let exceptions := (tests i false).toFinset
  have exceptional (w : Opp) : w.val ∈ exceptions := by
    obtain ⟨⟨g,j⟩,adj,opp⟩ := w
    change near v.1 g at adj
    rw [vt] at adj
    change (⟨g,j⟩ : Vertex) ∈ (tests i false).toFinset
    simp only [Multiset.mem_toFinset,tests,Multiset.mem_add]
    cases g with
    | test k prime half =>
      cases prime <;> simp [near,link] at adj
      subst k
      cases half
      · exact Or.inl ((mem_fibre _ _).2 rfl)
      · exact Or.inr ((mem_fibre _ _).2 rfl)
    | star r k p leaf =>
      cases leaf <;> simp [near,link] at adj
      subst r
      have ok := star_valid j
      exact False.elim (opp ((all k ok.1 ⟨.star i k p true,j⟩ (star_member ok.2 ((mem_fibre _ _).2 rfl))).trans same.symm))
    | terminal => simp [near,link] at adj
    | ref k prime => cases prime <;> simp [near,link] at adj
    | voter k r prime => simp [near,link] at adj
  have : Finite Opp := Finite.of_injective
    (fun w : Opp => (⟨w.val,exceptional w⟩ : ↥exceptions))
    (fun _ _ h => Subtype.ext (congrArg (fun z : ↥exceptions => (z : Vertex)) h))
  let reader (n : Nat) : Vertex := ⟨.star i (i+n+1) 0 true,⟨0,by
    have hk : i < i+n+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    simpa [size,hk,(cell_nonempty hk).1] using (cell_nonempty hk).2⟩⟩
  have belongs (n) : reader n ∈ stars i (i+n+1) true :=
    star_member (cell_nonempty (Nat.lt_succ_of_le (Nat.le_add_right i n))).1 ((mem_fibre _ _).2 rfl)
  let f (n : Nat) : Same := ⟨reader n,by
    change near v.1 (.star i (i+n+1) 0 true)
    rw [vt]; exact Or.inl rfl,
    (all _ (Nat.lt_succ_of_le (Nat.le_add_right _ _)) _ (belongs n)).trans same.symm⟩
  have : Infinite Same := Infinite.of_injective f (by
    intro a b h
    have eq : Bank.star i (i+a+1) 0 true = Bank.star i (i+b+1) 0 true :=
      congrArg (fun x : Same => x.val.1) h
    have cols := congrArg (fun g => match g with | Bank.star _ k _ _ => k | _ => 0) eq
    exact Nat.add_left_cancel (Nat.succ.inj cols))
  have impossible : Finite Same := Cardinal.lt_aleph0_iff_finite.mp
    (lt_of_le_of_lt (good v) (Cardinal.lt_aleph0_iff_finite.mpr (inferInstance : Finite Opp)))
  exact @not_finite Same inferInstance impossible

end
end DirectTest
