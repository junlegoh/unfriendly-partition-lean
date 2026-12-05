module

public import DirectTest.Controls
public import DirectTest.Terminal

@[expose] public section
namespace DirectTest
noncomputable section

/-- The shared residual input after the control contributions cancel. -/
def input (i k : Nat) := whole i k + stars i (k+1) false

theorem input_card {i k} (h : i < k) : Multiset.card (input i k) = d i k + d i k + 1 := by
  rw [input,Multiset.card_add,card_whole h,card_stars (Nat.lt_succ_of_lt h),next h]
  simp [Nat.add_assoc]

private theorem control_no {c k} (x : Signals c k) (no : ¬x.Yes) (v b : Bool) :
    margin c b (one (.ref k v)) + margin c b (tests k v) = 0 := by
  have ht (j) := opposite_of_ne (show x.bit j ≠ x.s from fun e => no ⟨j,e⟩)
  have hm (j) : Mono c (one (.test k true j)) x.s := by simpa [ht] using x.partner j
  have hn (j) : Mono c (one (.test k false j)) (!x.s) := ht j ▸ x.test j
  have base : margin c x.s (one (.ref k v)) + margin c x.s (tests k v) = 0 := by
    cases v <;> simp [tests,margin_mono x.ref,mono_opposite x.inv,mono_opposite (hn _),
      margin_mono (hm _),size] <;> ring
  by_cases eq : b = x.s
  · simpa [eq] using base
  · rw [opposite_of_ne eq,margin_neg,margin_neg]; linarith

theorem no_voters {c i k} (h : i < k) (good : Good c) (x : Signals c k)
    (no : ¬x.Yes) {b} (pos : 0 < margin c b (input i k)) :
    Mono c (switches i k) (!b) := by
  have both (v) : Mono c (one (.voter i k v)) (!b) := by
    apply (voterChart h v).force good
    change 0 < margin c b (input i k + one (.ref k v) + tests k v)
    simp only [margin_add]
    linarith [control_no x no v b]
  exact mono_add.2 ⟨both false,both true⟩

/-- An agreeing half contributes a margin of 4m at U and 6m at V.
Enumerating the two half bits also covers the mixed case. -/
private theorem reinforced {c k} (x : Signals c k) (yes : x.Yes) :
    4*(m k : Int) ≤ margin c x.s (one (.ref k false)) + margin c x.s (tests k false) ∧
    6*(m k : Int) ≤ margin c (!x.s) (one (.ref k true)) + margin c (!x.s) (tests k true) := by
  have half (j) : margin c x.s (one (.test k false j)) =
      (if x.bit j = x.s then 2*(m k : Int) else -(2*(m k : Int))) ∧
      margin c (!x.s) (one (.test k true j)) =
      (if x.bit j = x.s then 3*(m k : Int) else -(3*(m k : Int))) := by
    by_cases eq : x.bit j = x.s
    · have t := x.test j; have p := x.partner j; rw [eq] at t p
      rw [ite_eq_left eq,ite_eq_left eq,margin_mono t,margin_mono p]; simp [size]
    · have t := x.test j; have p := x.partner j
      rw [opposite_of_ne eq] at t p
      simp only [Bool.not_not] at p
      have pp : Mono c (one (.test k true j)) (!(!x.s)) := by simpa using p
      rw [ite_eq_right eq,ite_eq_right eq,mono_opposite t,mono_opposite pp]; simp [size]
  obtain ⟨j,hj⟩ := yes
  simp only [tests,margin_add,margin_mono x.ref,margin_mono x.inv,
    (half false).1,(half false).2,(half true).1,(half true).2,card_one,size]
  cases j <;> simp [hj] <;> split_ifs <;> constructor <;> linarith [Int.natCast_nonneg (m k)]

theorem yes_voters {c i k} (h : i < k) (good : Good c) (x : Signals c k)
    (yes : x.Yes) :
    Mono c (one (.voter i k false)) (!x.s) ∧ Mono c (one (.voter i k true)) x.s := by
  have force (v b) (limit : 2*(m k : Int) ≤ margin c b (one (.ref k v)) + margin c b (tests k v)) :
      Mono c (one (.voter i k v)) (!b) := by
    apply (voterChart h v).force good
    have low := (margin_bounds c b (input i k)).1
    rw [input_card h] at low
    have sm : (d i k : Int) + 1 ≤ m k := by exact_mod_cast Nat.succ_le_of_lt (d_lt_scale h)
    change 0 < margin c b (input i k + one (.ref k v) + tests k v)
    rw [margin_add,margin_add]
    push_cast at low
    linarith
  have re := reinforced x yes
  exact ⟨force false x.s (by linarith [re.1,Int.natCast_nonneg (m k)]),
    by simpa using force true (!x.s) (by linarith [re.2,Int.natCast_nonneg (m k)])⟩

theorem yes_cancel {c i k} (h : i < k) (good : Good c) (x : Signals c k)
    (yes : x.Yes) (b) : margin c b (switches i k) = 0 := by
  have hv := yes_voters h good x yes
  have base : margin c x.s (switches i k) = 0 := by
    simp [switches,mono_opposite hv.1,margin_mono hv.2,size,h]
  by_cases e : b = x.s
  · simpa [e] using base
  · rw [opposite_of_ne e,margin_neg,base,neg_zero]

end
end DirectTest
