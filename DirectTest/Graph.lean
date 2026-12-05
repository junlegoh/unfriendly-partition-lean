module

public import DirectTest.Unfriendly

@[expose] public section

/-! The direct terminal test with two matched test halves. Column and row
indices start at zero. The Boolean on a reference or a test means "primed";
the Boolean on a voter distinguishes V from U. The other Boolean on a test
distinguishes B from A. -/
namespace DirectTest
open scoped BigOperators

structure Shape where
  outputs : Nat
  leaves : Nat
  deriving DecidableEq

def Shape.size (c : Shape) := c.outputs * (c.leaves+1)
def scaleOf (k : Nat) (cells : Nat → Shape) := (∑ i ∈ Finset.range k, (cells i).size) + 1

def column : Nat → Nat → Shape
  | 0 => fun _ => ⟨0,0⟩
  | k+1 => fun i =>
    if i = k then
      let m := scaleOf k (column k)
      ⟨5*m, 6*m+1⟩
    else if i < k then
      let d := ((column k) i).size
      ⟨d+1, 2*d+1⟩
    else ⟨0,0⟩

def m (k : Nat) := scaleOf k (column k)
abbrev cell (i k : Nat) := column k i
abbrev d (i k : Nat) := (cell i k).size

@[simp] theorem first (i : Nat) : cell i (i+1) = ⟨5*m i,6*m i+1⟩ := by simp [cell,column,m]
theorem next {i k} (h : i < k) : cell i (k+1) = ⟨d i k+1,2*d i k+1⟩ := by
  simp [cell,column,Nat.ne_of_lt h,h,d]
theorem scale_pos (k) : 0 < m k := Nat.zero_lt_succ _
theorem total_voters (k) : (∑ i ∈ Finset.range k, d i k) + 1 = m k := rfl

/-- A star is split into its singleton centre and its own independent set of
leaves. Every edge rule below is consequently an ordinary complete join. -/
inductive Bank
  | terminal (k : Nat)
  | ref (k : Nat) (prime : Bool)
  | test (k : Nat) (prime half : Bool)
  | voter (i k : Nat) (prime : Bool)
  | star (i k p : Nat) (leaf : Bool)
  deriving DecidableEq

def size : Bank → Nat
  | .terminal k => 8*m k
  | .ref k prime => (if prime then 6 else 4)*m k
  | .test k prime _ => (if prime then 3 else 2)*m k
  | .voter i k _ => if i < k then d i k else 0
  | .star i k p leaf =>
    if i < k ∧ p < (cell i k).outputs then (if leaf then (cell i k).leaves else 1) else 0

abbrev Vertex := Σ g : Bank, Fin (size g)

/-- Each edge is specified in just one direction. The star index p is used
on the output--reader join, and ignored on complete joins to whole cells. -/
def link : Bank → Bank → Prop
  | .terminal i, .test k false _ => i = k
  | .terminal i, .star j _ _ true => i = j
  | .ref i true, .ref k false => i = k
  | .ref i false, .test k false _ => i = k
  | .test i false a, .test k true b => i = k ∧ a = b
  | .voter _ k a, .ref j b => k = j ∧ a = b
  | .voter _ k a, .test j b _ => k = j ∧ a = b
  | .ref j true, .star i k _ false => i = j ∧ k = j+1
  | .voter i k _, .star j l _ leaf => i = j ∧ (k = l ∨ (l = k+1 ∧ leaf = false))
  | .star i k p false, .star j l q true => i = j ∧ k = l ∧ p = q
  | _, _ => False

def near (a b : Bank) := link a b ∨ link b a

theorem no_self (g : Bank) : ¬ link g g := by
  cases g with
  | ref k b => cases b <;> exact id
  | test k b j => cases b <;> exact id
  | star i k p b => cases b <;> exact id
  | terminal => exact id
  | voter => exact id

def graph : SimpleGraph Vertex where
  Adj v w := near v.1 w.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v h => h.elim (no_self v.1) (no_self v.1)⟩

instance : Countable Bank := by
  let f : Nat ⊕ (Nat × Bool) ⊕ (Nat × Bool × Bool) ⊕
      (Nat × Nat × Bool) ⊕ (Nat × Nat × Nat × Bool) → Bank
    | .inl k => .terminal k
    | .inr (.inl (k,b)) => .ref k b
    | .inr (.inr (.inl (k,b,j))) => .test k b j
    | .inr (.inr (.inr (.inl (i,k,b)))) => .voter i k b
    | .inr (.inr (.inr (.inr (i,k,p,b)))) => .star i k p b
  have onto : Function.Surjective f := by
    intro g
    cases g with
    | terminal k => exact ⟨.inl k,rfl⟩
    | ref k b => exact ⟨.inr (.inl (k,b)),rfl⟩
    | test k b j => exact ⟨.inr (.inr (.inl (k,b,j))),rfl⟩
    | voter i k b => exact ⟨.inr (.inr (.inr (.inl (i,k,b)))),rfl⟩
    | star i k p b => exact ⟨.inr (.inr (.inr (.inr (i,k,p,b)))),rfl⟩
  exact onto.countable

theorem countable_vertices : Countable Vertex := inferInstance

/-- The numerical labels in columns 0, 1, 2 of the three-column diagram. -/
example : m 0 = 1 ∧ m 1 = 41 ∧ m 2 = 54203 := by decide

end DirectTest
