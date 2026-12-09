/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.DegreeRecursion
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.IdealStratum.SerreLocus
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.ConstantCoefficients
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.StalkBijective
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.ComparisonAdjoint
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeZero.CoveringLocusBasis
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.HypersurfaceGerm
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.FiniteEtaleFrame
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.Killing
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.Killing
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.LocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.GermBijective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degree-zero row on every ideal stratum is a `FrameLocSys` generically

For an ideal stratum `V(I)` of a finite curve family with a projection `ν` that is a covering over `O`, and
`ν ∘ ρ` Serre over `O`:
* `idealRho_stalk_nsmul_eq_zero`, **`idealPull_stalk_nsmul_eq_zero`**: the stalks of `ρ_* 𝔽_p` and of
  `i_I^*(σ_* 𝔽_p)` are `p`-torsion;
* `idealRho_stalk_finite`, **`idealPull_stalk_finite`**: for a finite field `k`, these stalks are finite. Germs over a
  contractible sheet are attained (`push_germ_bijective'`), and their sections inject into `H⁰` of a fibre
  (`serreOn_fibre_bijective'`). That `H⁰` is finite through `gFib_H0_bijective` and
  `finite_H0_curveSigma_fibre_all`.
* **`idealStratum0_frameLocSys`**: for `ν` finite-closed and a covering over `{δ₀ ≠ 0}`, with `ν ∘ ρ` Serre there,
  `ν_*(i_I^*(σ_* 𝔽_p))` is a `FrameLocSys p δ₀`. It uses `idealPull_germ_bijective_on`,
  `sheet_contractible`, `push_bijective_basis`, `finite_push_stalk` and `push_stalk_nsmul_eq_zero`.

This generalises the `FrameLocSys` property from the hypersurface stratum to every ideal stratum. It is the `FrameLocSys` half of
`ConsLoc` at every level of the recursion for the degree-zero row.
-/
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {m : ℕ}
  (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (I : Ideal (MvPolynomial (Fin m) ℂ)) {d : ℕ}
  (ν : idealW I → (Fin d → ℂ)) (hνc : Continuous ν) {O : Set (Fin d → ℂ)} (p : ℕ) [Fact p.Prime]

/-- The stalks of `ρ_* 𝔽_p` are `p`-torsion. -/
lemma idealRho_stalk_nsmul_eq_zero (z : idealW I)
    (t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPush (idealRho G' I)).obj (kX (ZMod p) (A ⧸ idealJ G' I)))) z) : p • t = 0 := by
  obtain ⟨V, hzV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  exact (map_nsmul _ p s).symm.trans ((congrArg _ (kX_section_nsmul_eq_zero ((Opens.map (idealRho G' I)).obj V) s)).trans
    (map_zero _))

/-- The stalks of `i_I^*(σ_* 𝔽_p)` over the covering locus are `p`-torsion. -/
theorem idealPull_stalk_nsmul_eq_zero (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hO : IsOpen O) (hcovO : IsCoveringMapOn ν O) (hS : IsSerreFibration (idealProjComp G' I ν hνc (O := O)))
    (z : idealW I) (hz : ν z ∈ O)
    (y : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I))).obj ((oPush (curveSigma G')).obj
        (kX (ZMod p) A)))) z) : p • y = 0 := by
  have hb := (gStratPullStalk_bijective_iff (ZMod p) (curveSigma G') (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I))
    (idealRho G' I) (idealRho_sq G' I) z).2
    (idealStratPushStalk_bijective_of_proj G' I ν hνc (ZMod p) hG' hH hcov hO hcovO hS z hz)
  apply hb.1
  exact (map_nsmul _ p y).trans ((idealRho_stalk_nsmul_eq_zero G' I p z _).trans (map_zero _).symm)

omit [Fact p.Prime] in
/-- **Finite stalks of `ρ_* k`** over the covering locus, for a finite field `k`. -/
theorem idealRho_stalk_finite (k : Type) [Field k] [Finite k]
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hO : IsOpen O) (hcovO : IsCoveringMapOn ν O) (hS : IsSerreFibration (idealProjComp G' I ν hνc (O := O)))
    (z : idealW I) (hz : ν z ∈ O) :
    Finite (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPush (idealRho G' I)).obj (kX k (A ⧸ idealJ G' I)))) z) := by
  have hSπ := idealRho_serre_of_proj G' I ν hνc hcovO hS
  have hbasis : ∀ W' : Opens (TopCat.of (idealW I)), z ∈ W' →
      ∃ V' : Opens (TopCat.of (idealW I)), z ∈ V' ∧ V' ≤ W' ∧ (V' : Set (idealW I)) ⊆ ν ⁻¹' O ∧
        ContractibleSpace (V' : Set (idealW I)) := fun W' hzW' => by
    obtain ⟨V₁, hV₁, hzV₁, hV₁W, hV₁O, hc⟩ := exists_contractible_nbhd hνc hcovO hO hz W'.isOpen hzW'
    exact ⟨⟨V₁, hV₁⟩, hzV₁, hV₁W, hV₁O, hc⟩
  obtain ⟨V, hzV, -, hVO, hc⟩ := hbasis ⊤ trivial
  have hb := push_germ_bijective' k (idealRho G' I) hSπ (kX k (A ⧸ idealJ G' I)) (Iso.refl _) V hVO z hzV hbasis
  have hf := serreOn_fibre_bijective' (idealRho G' I) k 0 hSπ (V : Set (idealW I)) hVO hzV
  have hfib := finite_H0_curveSigma_fibre_all k G' hG' ((zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I)) z)
  have hgf := gFib_H0_bijective k (curveSigma G') (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) (idealRho G' I)
    (idealRho_sq G' I) (idealE G' I) (idealE_val G' I) z
  have h1 : Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (idealRho G' I ⁻¹' ({z} : Set (idealW I))))) 0) :=
    Finite.of_surjective _ hgf.2
  have h2 : Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (idealRho G' I ⁻¹' (V : Set (idealW I))))) 0) :=
    Finite.of_injective _ hf.1
  have h3 : Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of ((Opens.map (idealRho G' I)).obj V))) 0) := h2
  have h4 : Finite ((kX k (A ⧸ idealJ G' I)).obj.obj (op ((Opens.map (idealRho G' I)).obj V))) :=
    Finite.of_injective _ (sing0 k (A ⧸ idealJ G' I) ((Opens.map (idealRho G' I)).obj V)).injective
  have h5 : Finite (((oPush (idealRho G' I)).obj (kX k (A ⧸ idealJ G' I))).obj.obj (op V)) := h4
  exact Finite.of_surjective _ hb.2

omit [Fact p.Prime] in
include hνc in
/-- Finite stalks of `i_I^*(σ_* k)` over the covering locus, for a finite field `k`. -/
theorem idealPull_stalk_finite (k : Type) [Field k] [Finite k]
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hO : IsOpen O) (hcovO : IsCoveringMapOn ν O) (hS : IsSerreFibration (idealProjComp G' I ν hνc (O := O)))
    (z : idealW I) (hz : ν z ∈ O) :
    Finite (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I))).obj ((oPush (curveSigma G')).obj (kX k A)))) z) := by
  have hb := (gStratPullStalk_bijective_iff k (curveSigma G') (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I))
    (idealRho G' I) (idealRho_sq G' I) z).2
    (idealStratPushStalk_bijective_of_proj G' I ν hνc k hG' hH hcov hO hcovO hS z hz)
  have := idealRho_stalk_finite G' I ν hνc k hG' hO hcovO hS z hz
  exact @Finite.of_injective _ _ this _ hb.1

/-- **The degree-zero row restricted to an ideal stratum and pushed down a finite projection is a `FrameLocSys`.**
For an ideal stratum `V(I)` of a finite curve family `G'` (covering data `H`), a finite-closed `ν : V(I) → ℂ^d`
that is a covering over `{δ₀ ≠ 0}`, and `ν ∘ ρ` Serre over `{δ₀ ≠ 0}`, the sheaf `ν_*(i_I^*(σ_* 𝔽_p))` is a
`FrameLocSys` on `{δ₀ ≠ 0}`. -/
theorem idealStratum0_frameLocSys (νT : TopCat.of (idealW I) ⟶ TopCat.of (Fin d → ℂ)) (hf : IsFiniteClosed νT)
    (δ₀ : MvPolynomial (Fin d) ℂ) (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hcovO : IsCoveringMapOn νT (complOpen δ₀ : Set (Fin d → ℂ)))
    (hS : IsSerreFibration (idealProjComp G' I νT νT.hom.continuous (O := (complOpen δ₀ : Set (Fin d → ℂ))))) :
    FrameLocSys p δ₀ ((oPush νT).obj ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I))).obj
      ((oPush (curveSigma G')).obj (kX (ZMod p) A)))) := by
  let O' := complOpen δ₀
  have hνc : Continuous νT := νT.hom.continuous
  let F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (idealW I)) :=
    (oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I))).obj ((oPush (curveSigma G')).obj (kX (ZMod p) A))
  have hF : ∀ U ∈ contrOpens O', ∀ V : Opens (TopCat.of (idealW I)), (V : Set (idealW I)) ⊆ νT ⁻¹' U →
      Set.InjOn νT V → νT '' V = U →
      ∀ x (hx : x ∈ V), Function.Bijective (F.presheaf.germ V x hx) := by
    intro U hU V hVU hinj himg x hx
    have : ContractibleSpace (U : Set (Fin d → ℂ)) := hU.2.2
    have hVO : (V : Set (idealW I)) ⊆ νT ⁻¹' (O' : Set (Fin d → ℂ)) := fun y hy => hU.1 (hVU hy)
    have : ContractibleSpace (V : Set (idealW I)) := sheet_contractible hνc hcovO V.isOpen hVO hinj himg
    exact idealPull_germ_bijective_on (ZMod p) G' I νT hνc hG' hH hcov O'.isOpen hcovO hS V hVO x hx
  have hB := push_bijective_basis νT F hf O'.isOpen hcovO (contrOpens O') (contrOpens_basis O') hF
  refine ⟨{U | U ∈ contrOpens O' ∧ ∀ y' (hy' : y' ∈ U),
      Function.Bijective (TopCat.Presheaf.germ ((oPush νT).obj F).obj U y' hy')}, fun U hU => hU.1, ?_, ?_, ?_, ?_⟩
  · intro y hy W hyW
    obtain ⟨U, hU, hyU, hUW, hbij⟩ := hB y hy W hyW
    exact ⟨U, ⟨hU, hbij⟩, hyU, hUW⟩
  · intro U hU y hy
    exact hU.2 y hy
  · intro y hy
    exact finite_push_stalk νT F hf y fun x hx =>
      idealPull_stalk_finite G' I νT hνc (ZMod p) hG' hH hcov O'.isOpen hcovO hS x (by rw [hx]; exact hy)
  · intro y hy t
    exact push_stalk_nsmul_eq_zero (p := p) νT F hf y
      (fun x hx s => idealPull_stalk_nsmul_eq_zero G' I νT hνc p hG' hH hcov O'.isOpen hcovO hS x
        (by rw [hx]; exact hy) s) t

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
