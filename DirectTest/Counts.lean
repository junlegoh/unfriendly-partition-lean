module

public import DirectTest.Structure
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace DirectTest
open scoped BigOperators
noncomputable section

theorem d_lt_scale {i k} (h : i < k) : d i k < m k := by
  have le : d i k ≤ ∑ j ∈ Finset.range k, d j k :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (d j k)) (Finset.mem_range.mpr h)
  exact Nat.lt_succ_of_le le

theorem terminals_small {i k} (h : i < k) : 8*m i + 1 < d i k := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|rfl
    · have z := ih hi
      change _ < (cell i (k+1)).size
      rw [next hi]; simp only [Shape.size]
      exact lt_of_lt_of_le (Nat.lt_succ_of_lt z) (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
    · change _ < (cell i (i+1)).size
      rw [first]; simp only [Shape.size]
      have pos := scale_pos i
      nlinarith only [pos, Nat.mul_self_le_mul_self pos.le]

theorem leaves_small {i k} (h : i < k) : (cell i k).leaves + 1 ≤ d i k := by
  exact Nat.le_mul_of_pos_left _ (cell_nonempty h).1

theorem mono_opposite {c b n} (h : Mono c n (!b)) : margin c b n = -(Multiset.card n : Int) := by
  have eq := margin_mono h
  rw [margin_neg] at eq
  linarith

theorem pos_odd (c b n) (q : Nat) (h : Multiset.card n = q+q+1) : margin c b n ≠ 0 := by
  intro z
  have eq : votes c b n = votes c (!b) n := by
    have eq := sub_eq_zero.mp z
    exact_mod_cast eq
  have t := votes_total c b n
  rw [eq,h] at t
  omega

theorem chooseMajority (c : Vertex → Bool) (n : Bag) (q : Nat) (h : Multiset.card n = q+q+1) : ∃ b, 0 < margin c b n := by
  rcases lt_or_gt_of_ne (pos_odd c true n q h) with lt|gt
  · exact ⟨!true,by rw [margin_neg]; linarith⟩
  · exact ⟨true,gt⟩

theorem margin_strict {g c n b} (h : Chart g n) (good : Good c) (mono : Mono c (one g) b)
    (pos : 0 < size g) (q) (odd : Multiset.card n = q+q+1) : margin c b n < 0 := by
  let v : Vertex := ⟨g,⟨0,pos⟩⟩
  have eq : c v = b := mono v ((mem_fibre v g).2 rfl)
  have le := h.minority good v rfl
  rw [eq] at le
  exact lt_of_le_of_ne le (pos_odd c b n q odd)

theorem mono_unique {c g a b} (p : 0 < size g) (ha : Mono c (one g) a)
    (hb : Mono c (one g) b) : a = b := by
  let v : Vertex := ⟨g,⟨0,p⟩⟩
  have hv : v ∈ one g := (mem_fibre v g).2 rfl
  exact (ha v hv).symm.trans (hb v hv)

theorem opposite_of_ne {x y : Bool} (h : x ≠ y) : x = !y := by cases x <;> cases y <;> first | rfl | exact False.elim (h rfl)
theorem users_count (k b) : (Multiset.card (users k b) : Int) + 1 = m k := by exact_mod_cast card_users k b

end
end DirectTest
