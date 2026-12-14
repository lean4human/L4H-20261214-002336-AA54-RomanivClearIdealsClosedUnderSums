import ClearGood
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Polynomial.Cardinal
open Polynomial
namespace Clear
open Cardinal
theorem countExt {R : Type} [CommRing R] [Countable R] (a : R) :
    Countable (Ext a) := by
  have : Countable R[X] := by
    rw [← mk_le_aleph0_iff]
    exact cardinalMk_le_max.trans (max_le (mk_le_aleph0_iff.mpr inferInstance) le_rfl)
  let M := Submonoid.powers (den a)
  let f : R[X] × M → Ext a := fun x => IsLocalization.mk' (Ext a) x.1 x.2
  have h : Function.Surjective f := by
    intro z
    exact ⟨IsLocalization.sec M z, IsLocalization.mk'_sec (M := M) (Ext a) z⟩
  exact h.countable

structure Stage where
  A : Type
  [ring : CommRing A]
  [dom : IsDomain A]
  [cnt : Countable A]
  good : Good A
  row : ℕ → ℕ → A

instance (s : Stage) : CommRing s.A := s.ring
instance (s : Stage) : IsDomain s.A := s.dom
instance (s : Stage) : Countable s.A := s.cnt

noncomputable def enum (A : Type) [CommRing A] [Countable A] : ℕ → A :=
  (exists_surjective_nat A).choose

noncomputable def get (s : Stage) (n i j : ℕ) : s.A :=
  if i = n then enum s.A j else s.row i j

noncomputable def job (s : Stage) (n : ℕ) : s.A :=
  let p := n.unpair
  let q := p.2.unpair
  (if q.2 = 0 then 2 else 3) * get s n p.1 q.1

theorem job_dvd (s : Stage) (n : ℕ) : 2 ∣ job s n ∨ 3 ∣ job s n := by
  simp only [job]
  split
  · exact Or.inl (dvd_mul_right _ _)
  · exact Or.inr (dvd_mul_right _ _)

noncomputable def nextStage (s : Stage) (n : ℕ) : Stage where
  A := Ext (job s n)
  ring := inferInstance
  dom := IsLocalization.Away.isDomain _ (mon (job s n)).ne_zero
  cnt := countExt _
  good := keep s.good (job_dvd s n)
  row i j := step (job s n) (get s n i j)

noncomputable def st : ℕ → Stage
  | 0 => { A := ℤ, good := initial, row := fun _ _ => 0 }
  | n+1 => nextStage (st n) n

end Clear
