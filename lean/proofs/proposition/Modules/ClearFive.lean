import ClearLimit
namespace Clear
theorem noFive : ¬ Two (5 : L) := by
  rintro ⟨x,y,hx,hy,he⟩
  obtain ⟨u,hu⟩ := hx.mul hy
  have eq : x*y*(↑u⁻¹ : L) = 1 := by rw [← hu, Units.mul_inv]
  suffices ∀ a b c : L, a+b = 5 → a*b*c = 1 → False from this x y _ he eq
  intro a b c
  induction a,b,c using DirectLimit.induction₃ tr with
  | _ i p q r =>
    change inc i p + inc i q = 5 → inc i p * inc i q * inc i r = 1 → False
    intro h k
    have es : p+q = 5 := inc_inj i (by rw [map_add,map_ofNat,h])
    have ep : p*q*r = 1 := inc_inj i (by rw [map_mul,map_mul,map_one,k])
    have hv := IsUnit.of_mul_eq_one r ep
    exact (st i).good.no ⟨p,q,isUnit_of_mul_isUnit_left hv,isUnit_of_mul_isUnit_right hv,es⟩

theorem notUnit : ¬ IsUnit (5 : L) := by
  rintro ⟨u,hu⟩
  have eq : (5 : L) * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
  suffices ∀ a : L, 5*a = 1 → False from this _ eq
  intro a
  induction a using DirectLimit.induction tr with
  | _ i p =>
    change 5 * inc i p = 1 → False
    intro h
    exact (st i).good.five (IsUnit.of_mul_eq_one p (inc_inj i (by rw [map_mul,map_ofNat,map_one,h])))
end Clear
