import ClearSchedule
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Algebra.Ring.ULift
namespace Clear
universe u
abbrev T := ULift.{u} L

def Cl {R : Type*} [CommRing R] (a : R) :=
  ∃ (r : R) (s v : Rˣ), a = r + (s : R) ∧ r = r * (v : R) * r

theorem cl {R : Type*} [CommRing R] {a : R} (h : Two a) : Cl a := by
  obtain ⟨x,y,⟨u,rfl⟩,⟨v,rfl⟩,rfl⟩ := h
  exact ⟨_,v,u⁻¹,rfl,by rw [Units.mul_inv,one_mul]⟩

noncomputable def P (d : T) := (Ideal.span {d}).toTwoSided

theorem allCl (d : T) (h : d = 2 ∨ d = 3) : ∀ a ∈ P d, Cl a := by
  intro a ha
  change a - 0 ∈ Ideal.span {d} at ha
  rw [sub_zero] at ha
  obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp ha
  apply cl
  let e : T ≃+* L := ULift.ringEquiv
  suffices Two (e (d*x)) by
    simpa using mapTwo e.symm.toRingHom this
  rw [map_mul]
  rcases h with rfl | rfl
  · rw [map_ofNat]
    exact scheduled (e x) 0
  · rw [map_ofNat]
    exact scheduled (e x) 1

theorem bad : ¬ Cl (5 : T.{u}) := by
  rintro ⟨r,s,v,h,hr⟩
  let e : T.{u} ≃+* L := ULift.ringEquiv
  have he := congrArg e h
  rw [map_ofNat,map_add] at he
  have hv := congrArg e hr
  rw [map_mul,map_mul] at hv
  have hs : IsUnit (e s) := s.isUnit.map e
  by_cases hz : e r = 0
  · rw [hz,zero_add] at he
    exact notUnit (he.symm ▸ hs)
  · have h1 : e r * e v = 1 := mul_right_cancel₀ hz (hv.symm.trans (one_mul _).symm)
    exact noFive ⟨_,_,IsUnit.of_mul_eq_one _ h1,hs,he.symm⟩

theorem member : (5 : T.{u}) ∈ P 2 ⊔ P 3 := by
  have h (d : T.{u}) : d ∈ P d := Ideal.subset_span (by simp)
  rw [show (5 : T.{u}) = 2+3 by norm_num]
  exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mem_sup_left (h 2))
    (TwoSidedIdeal.mem_sup_right (h 3))

end Clear
