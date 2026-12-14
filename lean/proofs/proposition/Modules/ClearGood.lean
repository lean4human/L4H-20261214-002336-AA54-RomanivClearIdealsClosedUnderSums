import ClearAway
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.NormNum

namespace Clear
variable (R : Type*) [CommRing R]

structure Good : Prop where
  two : ¬ IsUnit (2 : R)
  three : ¬ IsUnit (3 : R)
  five : ¬ IsUnit (5 : R)
  no : ¬ Two (5 : R)

theorem initial : Good ℤ := by
  refine ⟨by norm_num [Int.isUnit_iff], by norm_num [Int.isUnit_iff],
    by norm_num [Int.isUnit_iff], ?_⟩
  rintro ⟨x,y,hx,hy,h⟩
  rw [Int.isUnit_iff] at hx hy
  omega

variable {R} [IsDomain R]

theorem keep (h : Good R) {a : R} (ha : (2 : R) ∣ a ∨ (3 : R) ∣ a) : Good (Ext a) := by
  refine ⟨fun e => h.two (reflect (a := a) (by rw [map_ofNat]; exact e)),
    fun e => h.three (reflect (a := a) (by rw [map_ofNat]; exact e)),
    fun e => h.five (reflect (a := a) (by rw [map_ofNat]; exact e)), ?_⟩
  rintro ⟨x,y,hx,hy,he⟩
  obtain ⟨p,hp,hpa,hp5⟩ : ∃ p : R, ¬ IsUnit p ∧ p ∣ a ∧
      ∃ u v : R, u*p + v*5 = 1 := by
    rcases ha with e | e
    · exact ⟨2,h.two,e,-2,1,by ring⟩
    · exact ⟨3,h.three,e,2,-1,by ring⟩
  obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal (Ideal.span {p})
    (mt Ideal.span_singleton_eq_top.mp hp)
  let φ := Ideal.Quotient.mk I
  have hz : φ p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hac : φ a = 0 := by
    obtain ⟨b,rfl⟩ := hpa
    rw [map_mul,hz,zero_mul]
  have hc : φ 5 ≠ 0 := by
    intro e
    obtain ⟨u,v,hv⟩ := hp5
    have := congrArg φ hv
    rw [map_add,map_mul,map_mul,hz,e,mul_zero,mul_zero,zero_add,map_one] at this
    exact zero_ne_one this
  obtain ⟨s,t,hs,ht,e⟩ := recover φ hac hc hx hy (by rw [map_ofNat, map_ofNat]; exact he)
  rcases hs with rfl | hs <;> rcases ht with rfl | ht
  · exact hc (by rw [e, zero_add, map_zero])
  · exact h.five (by rwa [e,zero_add])
  · exact h.five (by rwa [e,add_zero])
  · exact h.no ⟨s,t,hs,ht,e.symm⟩

end Clear
