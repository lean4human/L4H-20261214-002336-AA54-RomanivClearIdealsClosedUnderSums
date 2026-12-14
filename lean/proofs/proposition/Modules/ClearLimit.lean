import ClearStage
namespace Clear
noncomputable section
abbrev A (i : ℕ) := (st i).A

def jump (i : ℕ) : A i →+* A (i+1) := step (job (st i) i)

def tr (i j : ℕ) (h : i ≤ j) : A i →+* A j :=
  Nat.leRecOn h (fun {k} e => (jump k).comp e) (RingHom.id (A i))

theorem compose {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (x : A i) :
    tr j k g (tr i j h x) = tr i k (h.trans g) x := by
  induction g with
  | refl => simp [tr, Nat.leRecOn_self]
  | @step k g ih =>
    unfold tr at *
    rw [Nat.leRecOn_succ g, Nat.leRecOn_succ (h.trans g)]
    exact congrArg (jump k) ih

instance : DirectedSystem A (fun i j h => ⇑(tr i j h)) where
  map_self := by intro i x; simp [tr, Nat.leRecOn_self]
  map_map := by intro k j i; exact compose

theorem inject (i j : ℕ) (h : i ≤ j) : Function.Injective (tr i j h) := by
  induction h with
  | refl => simp [tr, Nat.leRecOn_self, Function.injective_id]
  | @step j h ih =>
    unfold tr
    rw [Nat.leRecOn_succ h]
    have hk : Function.Injective (jump j) :=
      (inj (job (st j) j)).comp Polynomial.C_injective
    exact hk.comp ih

abbrev L := DirectLimit A tr
abbrev inc (i : ℕ) : A i →+* L := DirectLimit.Ring.of A tr i
theorem inc_inj (i : ℕ) : Function.Injective (inc i) :=
  DirectLimit.mk_injective tr inject i
instance : Nontrivial L := (inc_inj 0).nontrivial

instance : NoZeroDivisors L where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y
    induction x,y using DirectLimit.induction₂ tr with
    | _ i u v =>
      change inc i u * inc i v = 0 → inc i u = 0 ∨ inc i v = 0
      intro h
      rw [← map_mul, ← map_zero (inc i)] at h
      rcases mul_eq_zero.mp (inc_inj i h) with rfl | rfl
      · exact Or.inl (map_zero (inc i))
      · exact Or.inr (map_zero (inc i))

instance : IsDomain L := NoZeroDivisors.to_isDomain _
end
end Clear
