import ClearDegree
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Monic
open Polynomial
namespace Clear
variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K] [IsDomain K]

noncomputable def den (a : R) : R[X] := X * (X - C a)
omit [IsDomain R] in
theorem mon (a : R) : (den a).Monic := monic_X.mul (monic_X_sub_C a)

abbrev Ext (a : R) := Localization.Away (den a)
noncomputable abbrev emb (a : R) := algebraMap R[X] (Ext a)

theorem inj (a : R) : Function.Injective (emb a) := by
  intro f g e
  obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (den a)) (Ext a)).mp e
  exact mul_left_cancel₀ (pow_ne_zero n (mon a).ne_zero) h

theorem divides {a : R} {f : R[X]} (h : IsUnit (emb a f)) :
    ∃ g n, f*g = den a ^ (n : ℕ) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨n,g,hg⟩ := IsLocalization.Away.surj (den a) (↑u⁻¹ : Ext a)
  refine ⟨g,n,inj a ?_⟩
  rw [map_mul, map_pow, ← hg, ← hu, ← mul_assoc, Units.mul_inv, one_mul]

theorem recover {a c : R} (φ : R →+* K) (ha : φ a = 0) (hc : φ c ≠ 0)
    {x y : Ext a} (hx : IsUnit x) (hy : IsUnit y) (he : x+y = emb a (C c)) :
    ∃ p q, Small p ∧ Small q ∧ c = p+q := by
  obtain ⟨f,g,d,hf,hg⟩ := IsLocalization.surj₂ (Submonoid.powers (den a)) (Ext a) x y
  have hu := IsLocalization.map_units (Ext a) d
  obtain ⟨u,n,en⟩ := divides (a := a) (f := f) (hf ▸ hx.mul hu)
  obtain ⟨v,m,em⟩ := divides (a := a) (f := g) (hg ▸ hy.mul hu)
  have hd : (d.val).Monic := by
    obtain ⟨i,hi⟩ := d.property
    rw [← hi]
    exact (mon a).pow i
  apply descend φ hc hd (f := f) (g := g) (u := u) (v := v) (a := 2*n) (b := 2*m)
  · rw [en]
    exact (mon a).pow n
  · simp [en, den, ha, pow_mul, sq]
  · rw [em]
    exact (mon a).pow m
  · simp [em, den, ha, pow_mul, sq]
  · apply inj a
    rw [map_add, map_mul, ← hf, ← hg, ← add_mul, he]

noncomputable def step (a : R) : R →+* Ext a := (emb a).comp C

theorem reflect {a c : R} (h : IsUnit (step a c)) : IsUnit c := by
  obtain ⟨g,n,he⟩ := divides (a := a) (f := C c) h
  have hu := lc_unit (he.symm ▸ (mon a).pow n : (C c * g).Monic)
  simpa using hu

def Two (c : R) := ∃ x y : R, IsUnit x ∧ IsUnit y ∧ x+y = c

theorem splitStep (a : R) : Two (step a a) := by
  have hu : IsUnit (emb a (den a)) :=
    IsLocalization.map_units (Ext a) (⟨den a, 1, pow_one _⟩ : Submonoid.powers (den a))
  change IsUnit (emb a (X * (X - C a))) at hu
  rw [map_mul] at hu
  refine ⟨emb a X, -emb a (X - C a), isUnit_of_mul_isUnit_left hu,
    (isUnit_of_mul_isUnit_right hu).neg, ?_⟩
  simp [step, sub_eq_add_neg]

end Clear
