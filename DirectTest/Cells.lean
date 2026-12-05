module

public import DirectTest.Switch

@[expose] public section
namespace DirectTest
noncomputable section

def leftSide (i : Nat) : Nat → Bag
  | 0 => 0
  | k+1 => if i=k then one (.ref i true) else switches i k

theorem output_chart {i k} (h : i < k) (p) : Chart (.star i k p false)
    (leftSide i k + one (.star i k p true) + switches i k) := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
    · simpa [leftSide,Nat.ne_of_lt hi] using nextOutputChart hi p
    · simpa [leftSide] using firstOutputChart i p

theorem leaves_count {i k} (h : i < k) : Multiset.card (leftSide i k) + 1 = (cell i k).leaves := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
    · simp [leftSide,Nat.ne_of_lt hi,switches,size,hi,next hi,two_mul]
    · simp [leftSide,size]

private theorem other_small {i k} (h : i < k) {p} (hp : p < (cell i k).outputs) (leaf : Bool) :
    Multiset.card (if leaf then one (.terminal i) + one (.star i k p false)
      else leftSide i k + one (.star i k p true)) < 2*d i k := by
  have l := leaves_count h
  have s := leaves_small h
  have t := terminals_small h
  cases leaf
  · simp [size,h,hp,two_mul]
    have small : Multiset.card (leftSide i k) < d i k := by
      apply lt_of_lt_of_le (Nat.lt_succ_self _)
      change Multiset.card (leftSide i k) + 1 ≤ d i k
      rw [l]
      exact Nat.le_of_lt s
    exact Nat.add_lt_add small s
  · simp [size,h,hp]; exact lt_of_lt_of_le t (Nat.le_mul_of_pos_left _ (show 0 < (2 : Nat) by decide))

theorem agree_forces_cell {c i k b} (h : i < k) (good : Good c)
    (agree : Mono c (switches i k) (!b)) : Mono c (whole i k) b := by
  have per (leaf : Bool) : Mono c (stars i k leaf) b := by
    apply mono_stars
    intro p hp
    let other := if leaf then one (.terminal i) + one (.star i k p false)
      else leftSide i k + one (.star i k p true)
    have chart : Chart (.star i k p leaf) (other + switches i k) := by
      cases leaf
      · exact output_chart h p
      · exact readerChart h
    have bound : (Multiset.card other : Int) < 2*(d i k : Int) := by exact_mod_cast other_small h hp leaf
    have forced := chart.force (b:=!b) good (by
      rw [margin_add,margin_mono agree]
      have a := (margin_bounds c (!b) other).1
      have card : (Multiset.card (switches i k) : Int) = 2*(d i k : Int) := by simp [switches,size,h,two_mul]
      rw [card]; linarith only [a,bound])
    simpa using forced
  exact mono_add.2 ⟨per false,per true⟩

/-- At a no column, the two voter groups agree even when the next outputs split. -/
theorem no_mono {c i k} (h : i < k) (good : Good c) (x : Signals c k)
    (no : ¬x.Yes) : ∃ a, Mono c (whole i k) a := by
  obtain ⟨a,ha⟩ := chooseMajority c _ _ (input_card h)
  exact ⟨a,agree_forces_cell h good (no_voters h good x no ha)⟩

theorem no_copy {c i k a} (h : i < k) (good : Good c) (x : Signals c k)
    (no : ¬x.Yes) (tail : Mono c (stars i (k+1) false) a) : Mono c (whole i k) a := by
  apply agree_forces_cell h good
  apply no_voters h good x no
  rw [input,margin_add,margin_mono tail,card_stars (Nat.lt_succ_of_lt h),next h]
  have bd := (margin_bounds c a (whole i k)).1
  rw [card_whole h] at bd
  simp; linarith

/-- At a yes column the switch contributions cancel, so a margin of two
at the terminals reaches each output through its own readers. -/
theorem yes_output {c i k a} (h : i < k) (good : Good c) (x : Signals c k)
    (yes : x.Yes) (major : 2 ≤ margin c a (one (.terminal i))) :
    Mono c (stars i k false) a := by
  apply mono_stars
  intro p hp
  have r := (readerChart (p:=p) h).force (b:=a) good (by
    simp only [margin_add,yes_cancel h good x yes,add_zero]
    have bd := (margin_bounds c a (one (.star i k p false))).1
    simp [size,h,hp] at bd
    linarith)
  have forced := (output_chart h p).force (b:=!a) good (by
    simp only [margin_add,yes_cancel h good x yes,add_zero,margin_mono r,card_one]
    have bd := (margin_bounds c (!a) (leftSide i k)).1
    have eq : (Multiset.card (leftSide i k) : Int) + 1 = (cell i k).leaves := by exact_mod_cast leaves_count h
    rw [show size (.star i k p true) = (cell i k).leaves by simp [size,h,hp]]
    linarith only [bd,eq])
  simpa using forced

end
end DirectTest
