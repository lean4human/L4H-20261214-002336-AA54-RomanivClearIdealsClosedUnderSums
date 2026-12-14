import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas

namespace Clear
open Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K] [IsDomain K]

theorem single {f g : K[X]} {n : ℕ} (h : f*g = X^n) :
    f.natDegree = f.natTrailingDegree := by
  have hn : f*g ≠ 0 := h.symm ▸ pow_ne_zero _ X_ne_zero
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hn
  have h1 := natDegree_mul hf hg
  have h2 := natTrailingDegree_mul hf hg
  rw [h, natDegree_X_pow] at h1
  rw [h, natTrailingDegree_X_pow] at h2
  have := natTrailingDegree_le_natDegree (p := f)
  have := natTrailingDegree_le_natDegree (p := g)
  omega

theorem lc_unit {f g : R[X]} (h : (f*g).Monic) : IsUnit f.leadingCoeff := by
  have he : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul]
    exact h
  exact ⟨⟨_, _, he, (mul_comm _ _).trans he⟩, rfl⟩

theorem vanish (φ : R →+* K) {f g : R[X]} {n i : ℕ} (h : (f*g).Monic)
    (e : (f*g).map φ = X^n) (hi : i < f.natDegree) : φ (f.coeff i) = 0 := by
  rw [Polynomial.map_mul] at e
  have hs := single e
  rw [natDegree_map_eq_of_isUnit_leadingCoeff φ (lc_unit h)] at hs
  rw [← coeff_map]
  exact coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_eq hs)

def Small (x : R) : Prop := x = 0 ∨ IsUnit x

theorem small_coeff {f g : R[X]} {i : ℕ} (h : (f*g).Monic)
    (hi : f.natDegree ≤ i) : Small (f.coeff i) := by
  rcases hi.eq_or_lt with e | e
  · subst i
    exact Or.inr (lc_unit h)
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt e)

theorem descend (φ : R →+* K) {f g u v D : R[X]} {a b : ℕ} {c : R}
    (hc : φ c ≠ 0) (hd : D.Monic)
    (hf : (f*u).Monic) (ef : (f*u).map φ = X^a)
    (hg : (g*v).Monic) (eg : (g*v).map φ = X^b)
    (eq : f+g = C c * D) :
    ∃ x y, Small x ∧ Small y ∧ c = x+y := by
  have he : f.coeff D.natDegree + g.coeff D.natDegree = c := by
    rw [← coeff_add, eq, coeff_C_mul, hd.coeff_natDegree, mul_one]
  have hle : f.natDegree ≤ D.natDegree ∨ g.natDegree ≤ D.natDegree := by
    by_contra! hh
    apply hc
    rw [← he, map_add, vanish φ hf ef hh.1, vanish φ hg eg hh.2, add_zero]
  have hh : (f+g).natDegree ≤ D.natDegree := by
    rw [eq]
    exact natDegree_C_mul_le _ _
  have hf' : f.natDegree ≤ D.natDegree := by
    rcases hle with h | h
    · exact h
    · simpa using (natDegree_sub_le (f+g) g).trans (max_le hh h)
  have hg' : g.natDegree ≤ D.natDegree := by
    simpa using (natDegree_sub_le (f+g) f).trans (max_le hh hf')
  exact ⟨_, _, small_coeff hf hf', small_coeff hg hg', he.symm⟩

end Clear
