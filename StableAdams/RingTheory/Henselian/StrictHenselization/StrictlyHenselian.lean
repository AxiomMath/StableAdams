module

public import StableAdams.RingTheory.Henselian.StrictHenselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The strict henselization is strictly henselian

* `exists_root_stage`: given a stage `N`, a monic `f` over `N.P.Ring` and a simple root `x ∈ Ω` of
  `f` at the point, the standard étale `N.P.Ring`-algebra `N.P.Ring[X]_{f'}/(f)` with the point
  `X ↦ x` refines to a later stage containing a root of `f` lifting `x`.
* **`henselianLocalRing`**: `Sh A Ω` is a henselian local ring.
* **`isSepClosed_residueField`**: for `Ω` separably closed, its residue field is separably closed.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [Algebra A Ω]

/-- The standard étale pair `(f, f')` of a monic polynomial. -/
def rootPair {R : Type u} [CommRing R] (f : R[X]) (hm : f.Monic) : StandardEtalePair R where
  f := f
  monic_f := hm
  g := derivative f
  cond := ⟨1, 0, 1, by ring⟩

/-- **Adjoining a simple root at a later stage.** -/
theorem exists_root_stage (N : PtNbhd A Ω) (f : N.P.Ring[X]) (hm : f.Monic) (x : Ω)
    (h₀ : f.eval₂ N.φ.toRingHom x = 0) (h₁ : (derivative f).eval₂ N.φ.toRingHom x ≠ 0) :
    ∃ (L : PtNbhd A Ω) (g : N ⟶ L) (r : L.P.Ring),
      (f.map g.u.toRingHom).eval r = 0 ∧ L.φ r = x := by
  let R := N.P.Ring
  let Pf := rootPair f hm
  letI : Algebra A Pf.Ring := ((algebraMap R Pf.Ring).comp (algebraMap A R)).toAlgebra
  haveI : IsScalarTower A R Pf.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale A Pf.Ring := Algebra.Etale.comp A R Pf.Ring
  letI : Algebra R Ω := N.φ.toRingHom.toAlgebra
  have hx : Pf.HasMap x :=
    ⟨by rw [aeval_def]; exact h₀, by rw [aeval_def]; exact isUnit_iff_ne_zero.mpr h₁⟩
  let ψR := Pf.lift x hx
  let ψ : Pf.Ring →ₐ[A] Ω :=
    { ψR.toRingHom with
      commutes' := fun a => by
        change ψR (algebraMap R Pf.Ring (algebraMap A R a)) = _
        rw [ψR.commutes]
        exact N.φ.commutes a }
  obtain ⟨L, w, hw⟩ := exists_refine A Ω Pf.Ring ψ
  let g : N ⟶ L := ⟨w.comp (IsScalarTower.toAlgHom A R Pf.Ring), fun s => by
    change L.φ (w (algebraMap R Pf.Ring s)) = N.φ s
    rw [hw]
    exact ψR.commutes s⟩
  refine ⟨L, g, w Pf.X, ?_, ?_⟩
  · have hX := (StandardEtalePair.hasMap_X (P := Pf)).1
    rw [aeval_def, eval₂_eq_eval_map] at hX
    have : f.map g.u.toRingHom = (f.map (algebraMap R Pf.Ring)).map w.toRingHom := by
      rw [Polynomial.map_map]; rfl
    rw [this, eval_map]
    exact (eval₂_hom w.toRingHom Pf.X).trans (by erw [hX]; exact map_zero _)
  · rw [hw]
    exact StandardEtalePair.lift_X Pf x hx
lemma toSh_comp {M N : PtNbhd A Ω} (g : M ⟶ N) :
    (toSh N).comp g.u.toRingHom = toSh M :=
  RingHom.ext fun x => toSh_map g x

lemma Φ_comp_toSh (N : PtNbhd A Ω) : (Φ (A := A) (Ω := Ω)).comp (toSh N) = N.φ.toRingHom :=
  RingHom.ext fun x => Φ_toSh N x

/-- A monic polynomial over `Sh A Ω` of degree `d`, written from coefficients. -/
lemma monic_of_fin {R : Type*} [CommRing R] (d : ℕ) (c : Fin d → R) :
    (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

lemma eq_of_monic {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    f = X ^ f.natDegree + ∑ i : Fin f.natDegree, C (f.coeff i) * X ^ (i : ℕ) := by
  conv_lhs => rw [hf.as_sum]
  rw [Finset.sum_range (fun i => C (f.coeff i) * X ^ i)]

/-- Monic polynomials and an element over `Sh A Ω` come from a stage. -/
theorem exists_stage_monic (f : (Sh A Ω)[X]) (hf : f.Monic) (a : Sh A Ω) :
    ∃ (N : PtNbhd A Ω) (fN : N.P.Ring[X]) (b : N.P.Ring),
      fN.Monic ∧ fN.map (toSh N) = f ∧ toSh N b = a := by
  set d := f.natDegree
  obtain ⟨N, y, hy⟩ := exists_stage_fun
    (Fin.lastCases a (fun i : Fin d => f.coeff i) : Fin (d + 1) → Sh A Ω)
  refine ⟨N, X ^ d + ∑ i : Fin d, C (y i.castSucc) * X ^ (i : ℕ), y (Fin.last d),
    monic_of_fin d _, ?_, by rw [hy, Fin.lastCases_last]⟩
  rw [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum]
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, hy, Fin.lastCases_castSucc]
  try exact (eq_of_monic hf).symm

lemma eval_toSh_of_stage {M N : PtNbhd A Ω} (g : M ⟶ N) (q : M.P.Ring[X]) (r : N.P.Ring)
    (hr : (q.map g.u.toRingHom).eval r = 0) : (q.map (toSh M)).eval (toSh N r) = 0 := by
  rw [← toSh_comp g, ← Polynomial.map_map, eval_map, eval₂_at_apply, hr, map_zero]

lemma Φ_eval (N : PtNbhd A Ω) (q : N.P.Ring[X]) (b : N.P.Ring) :
    Φ ((q.map (toSh N)).eval (toSh N b)) = q.eval₂ N.φ.toRingHom (N.φ b) := by
  rw [eval_map, hom_eval₂, Φ_comp_toSh, Φ_toSh]

/-- **The strict henselization is henselian.** -/
instance henselianLocalRing : HenselianLocalRing (Sh A Ω) where
  is_henselian f hf a₀ h₀ h₁ := by
    obtain ⟨N, fN, b, hm, rfl, rfl⟩ := exists_stage_monic f hf a₀
    have h₀' : fN.eval₂ N.φ.toRingHom (N.φ b) = 0 := by
      rw [← Φ_eval]; exact (mem_maximalIdeal_iff _).mp h₀
    have h₁' : (derivative fN).eval₂ N.φ.toRingHom (N.φ b) ≠ 0 := by
      rw [← Φ_eval, ← derivative_map]
      exact (h₁.map (Φ (A := A) (Ω := Ω))).ne_zero
    obtain ⟨L, g, r, hr, hrx⟩ := exists_root_stage N fN hm _ h₀' h₁'
    refine ⟨toSh L r, ?_, ?_⟩
    · exact eval_toSh_of_stage g fN r hr
    · rw [mem_maximalIdeal_iff, map_sub, Φ_toSh, Φ_toSh, hrx, sub_self]

instance : IsLocalHom (Φ (A := A) (Ω := Ω)) :=
  ⟨fun _ h => isUnit_of_Φ_ne_zero h.ne_zero⟩

/-- **The residue field of the strict henselization is separably closed** (for `Ω` separably
closed). -/
theorem isSepClosed_residueField [IsSepClosed Ω] : IsSepClosed (ResidueField (Sh A Ω)) := by
  refine IsSepClosed.of_exists_root _ fun p hpm hirr hsep => ?_
  let Φb := ResidueField.lift (Φ (A := A) (Ω := Ω))
  have hΦb : ∀ x, Φb (residue _ x) = Φ x := fun x => ResidueField.lift_residue_apply _ x
  choose lift hlift using fun c : ResidueField (Sh A Ω) => residue_surjective c
  set d := p.natDegree
  let f : (Sh A Ω)[X] := X ^ d + ∑ i : Fin d, C (lift (p.coeff i)) * X ^ (i : ℕ)
  have hfm : f.Monic := monic_of_fin d _
  have hfp : f.map (residue _) = p := by
    simp only [f, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C, hlift]
    exact (eq_of_monic hpm).symm
  have hdeg : (p.map Φb).degree ≠ 0 := by
    rw [degree_map]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨ω, hω⟩ := IsSepClosed.exists_root (p.map Φb) hdeg (hsep.map)
  obtain ⟨N, fN, -, hm, hmap, -⟩ := exists_stage_monic f hfm 0
  have hcomp : ∀ q : (Sh A Ω)[X], q.eval₂ (Φ (A := A) (Ω := Ω)) ω =
      (q.map (residue _)).eval₂ Φb ω := fun q => by
    rw [eval₂_map]; congr 1; try exact RingHom.ext fun x => (hΦb x).symm
  have hN : ∀ q : N.P.Ring[X], q.eval₂ N.φ.toRingHom ω = ((q.map (toSh N)).map (residue _)).eval₂ Φb ω :=
    fun q => by rw [← hcomp, eval₂_map, Φ_comp_toSh]
  letI : Algebra (ResidueField (Sh A Ω)) Ω := Φb.toAlgebra
  have hpω : aeval ω p = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hω
  have h₀ : fN.eval₂ N.φ.toRingHom ω = 0 := by
    rw [hN, hmap, hfp]; rw [aeval_def] at hpω; exact hpω
  have h₁ : (derivative fN).eval₂ N.φ.toRingHom ω ≠ 0 := by
    rw [hN, ← derivative_map, ← derivative_map, hmap, hfp]
    have := hsep.aeval_derivative_ne_zero hpω
    rwa [aeval_def] at this
  obtain ⟨L, g, r, hr, -⟩ := exists_root_stage N fN hm ω h₀ h₁
  refine ⟨residue _ (toSh L r), ?_⟩
  have hroot : eval (toSh L r) f = 0 := hmap ▸ eval_toSh_of_stage g fN r hr
  change eval (residue _ (toSh L r)) p = 0
  rw [← hfp, eval_map, eval₂_at_apply, hroot, map_zero]

end StrictHenselization

end StableAdams.EtaleHomotopyType
