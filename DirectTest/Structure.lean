module

public import DirectTest.Charts

@[expose] public section

/-! The countable direct-test construction. The finite neighbourhoods are
listed in DirectTest.Charts. Terminals are shared by the entire row. -/
namespace DirectTest

theorem terminal_neighbours (i : Nat) (v : Vertex) :
    near (.terminal i) v.1 ↔
      (∃ b, v.1 = .test i false b) ∨
      (∃ k p, i < k ∧ p < (cell i k).outputs ∧ v.1 = .star i k p true) := by
  obtain ⟨g,j⟩ := v
  cases g with
  | star r k p b =>
    have ok : r < k ∧ p < (cell r k).outputs := by
      by_contra bad
      exact Nat.not_lt_zero j.val (by simpa [size,bad] using j.isLt)
    cases b <;> simp_all [near,link,eq_comm]
    aesop
  | terminal k => simp [near,link]
  | ref k b => cases b <;> simp [near,link]
  | test k a b => cases a <;> simp [near,link,eq_comm]
  | voter r k b => simp [near,link]

theorem cell_nonempty {i k : Nat} (h : i < k) :
    0 < (cell i k).outputs ∧ 0 < (cell i k).leaves := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
    · rw [next hi]; exact ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
    · rw [first]; exact ⟨Nat.mul_pos (by decide) (scale_pos _), Nat.zero_lt_succ _⟩

/-- The first reader of the first star in each later column gives a
different neighbour of every terminal in the row. -/
theorem terminal_infinite {i : Nat} (v : Vertex) (hv : v.1 = .terminal i) :
    Infinite {w : Vertex // graph.Adj v w} := by
  let reader (n : Nat) : Vertex := ⟨.star i (i+n+1) 0 true,⟨0,by
    have hk : i < i+n+1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
    simpa [size,hk,(cell_nonempty hk).1] using (cell_nonempty hk).2⟩⟩
  let f (n : Nat) : {w : Vertex // graph.Adj v w} := ⟨reader n,by
    change near v.1 (.star i (i+n+1) 0 true)
    rw [hv]; exact Or.inl rfl⟩
  apply Infinite.of_injective f
  intro a b eq
  have cols := congrArg (fun w : {w : Vertex // graph.Adj v w} =>
    match w.val.1 with
    | .star _ k _ _ => k
    | _ => 0) eq
  change i+a+1 = i+b+1 at cols
  exact Nat.add_left_cancel (Nat.succ.inj cols)

/-- Every vertex outside the terminal banks has a finite neighbourhood. -/
theorem nonterminal_finite (v : Vertex) (hv : ∀ i, v.1 ≠ .terminal i) :
    Finite {w : Vertex // graph.Adj v w} := by
  classical
  suffices cover : ∃ n, Chart v.1 n by
    obtain ⟨n,h⟩ := cover
    let s : Finset Vertex := ⟨n,h.nodup⟩
    exact Finite.of_injective
      (fun w : {w : Vertex // graph.Adj v w} => (⟨w.val,(h.mem w.val).2 w.property⟩ : ↥s))
      (fun _ _ eq => Subtype.ext (congrArg (fun z : ↥s => (z : Vertex)) eq))
  obtain ⟨g,j⟩ := v
  change ∃ n, Chart g n
  cases g with
  | terminal i => exact False.elim (hv i rfl)
  | ref k b => cases b
               exact ⟨_,refChart k⟩
               exact ⟨_,refPrimeChart k⟩
  | test k b a => cases b
                  exact ⟨_,testChart k a⟩
                  exact ⟨_,partnerChart k a⟩
  | voter i k b =>
    have hi : i < k := by
      by_contra bad
      exact Nat.not_lt_zero j.val (by simpa [size,bad] using j.isLt)
    exact ⟨_,voterChart hi b⟩
  | star i k p b =>
    have ok : i < k ∧ p < (cell i k).outputs := by
      by_contra bad
      exact Nat.not_lt_zero j.val (by simpa [size,bad] using j.isLt)
    cases b with
    | true => exact ⟨_,readerChart ok.1⟩
    | false =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ ok.1)
      | succ k =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ok.1) with hi|rfl
        · exact ⟨_,nextOutputChart hi p⟩
        · exact ⟨_,firstOutputChart i p⟩

end DirectTest
