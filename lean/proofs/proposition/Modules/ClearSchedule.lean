import ClearFive

namespace Clear
theorem commute (n : ℕ) (x : A n) : inc (n+1) (jump n x) = inc n x := by
  have h := DirectLimit.Ring.of_f (G := A) (f := tr) (Nat.le_succ n) x
  unfold tr at h
  rw [Nat.leRecOn_succ'] at h
  exact h

theorem rowValue (i j n : ℕ) (h : i ≤ n) :
    inc n (get (st n) n i j) = inc i (enum (A i) j) := by
  induction h with
  | refl => simp [get, A]
  | @step n h ih =>
    rw [get, ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le h))]
    exact (commute n (get (st n) n i j)).trans ih

theorem mapTwo {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {x : R} (h : Two x) : Two (f x) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_, _, hu.map f, hv.map f, (map_add _ _ _).symm⟩

theorem scheduled (x : L) (b : ℕ) : Two ((if b = 0 then 2 else 3) * x) := by
  induction x using DirectLimit.induction tr with
  | _ i p =>
    obtain ⟨j,hj⟩ := (exists_surjective_nat (A i)).choose_spec p
    let n := Nat.pair i (Nat.pair j b)
    have hh : Two (jump n (job (st n) n)) := splitStep _
    have hs := mapTwo (inc (n+1)) hh
    rw [commute] at hs
    have he : job (st n) n = (if b = 0 then 2 else 3) * get (st n) n i j := by
      simp [job,n]
    rw [he, map_mul, rowValue i j n (Nat.left_le_pair _ _)] at hs
    change enum (A i) j = p at hj
    rw [hj, apply_ite (inc n), map_ofNat, map_ofNat] at hs
    exact hs
end Clear
