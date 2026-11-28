module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.SingularCovering
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticPowerMap
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticComposition
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower

section Transfer

open StableAdams.ConnectiveComplexKTheory

theorem original_power_quotient_projection_ratHomology
    {E X G : Type} [TopologicalSpace E] [TopologicalSpace X] [Group G] [Fintype G]
    [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G) (r : ℕ)
    (hdeck : ∀ (g : G) (x : ratH (singCovering hp).Sset r),
      cov_homologyRep (singCovering hp) r g x = x) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (projTop hp)) ratCoeff r) := by
  let c := singCovering hp
  let f := SSet.homologyMap c.q ratCoeff r
  change IsIso f
  apply (ConcreteCategory.isIso_iff_bijective f).2
  refine ⟨?_, cov_proj_surjective c r⟩
  intro x y hxy
  have hτ (z : ratH c.Sset r) : (cov_τ c r).hom (f.hom z) =
      (Fintype.card G : ℚ) • z := by
    dsimp only [f]
    rw [cov_τ_proj_apply]
    have hg (g : G) : cov_homologyRep c r g z = z := hdeck g z
    simp only [hg, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have he := congrArg (fun z ↦ (cov_τ c r).hom z) hxy
  change (cov_τ c r).hom (f.hom x) = (cov_τ c r).hom (f.hom y) at he
  have hcard : (Fintype.card G : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he' := congrArg (fun z : ratH c.Sset r ↦ (Fintype.card G : ℚ)⁻¹ • z)
    ((hτ x).symm.trans (he.trans (hτ y)))
  simpa only [smul_smul, inv_mul_cancel₀ hcard, one_smul] using he'

end Transfer

abbrev OriginalAnalyticPowerColumnwise (k : ℕ) (hk : 0 < k) : Prop :=
  ∀ n (J : Fin n → ℕ) (S : Finset (Fin n)) (a r : ℕ),
    IsIso (SSet.homologyMap (TopCat.toSSet.map ((psiAnTop k hk J S).app (op ⦋a⦌)))
      (ModuleCat.of ℚ ℚ) r)

/-- Homology isomorphism transported along a strict conjugation by an isomorphism. -/
theorem isIso_homologyMap_of_conj {A B : SSet.{u}} {M : ModuleCat.{u} ℚ} {r : ℕ}
    (f : A ⟶ A) (g : B ⟶ B) (e : A ≅ B) (he : f ≫ e.hom = e.hom ≫ g)
    [IsIso (SSet.homologyMap g M r)] : IsIso (SSet.homologyMap f M r) := by
  have h : f = e.hom ≫ g ≫ e.inv := by
    rw [← Category.assoc, ← he, Category.assoc, e.hom_inv_id, Category.comp_id]
  haveI : IsIso (SSet.homologyMap e.hom M r) :=
    (inferInstance : IsIso ((SSet.homologyFunctor M r).map e.hom))
  haveI : IsIso (SSet.homologyMap e.inv M r) :=
    (inferInstance : IsIso ((SSet.homologyFunctor M r).map e.inv))
  rw [h, SSet.homologyMap_comp, SSet.homologyMap_comp]
  infer_instance

theorem original_analytic_power_diag_ratHomology (k : ℕ) (hk : 0 < k)
    (hcolumns : OriginalAnalyticPowerColumnwise k hk)
    {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (r : ℕ) :
    IsIso (SSet.homologyMap (diagSingMap (psiAnTop k hk J S)) (ModuleCat.of ℚ ℚ) r) :=
  StableAdams.ArithmeticFractureSquare.SimplicialFiltration.isIso_homologyMap_diag_of_columnwise
    (Functor.whiskerRight (psiAnTop k hk J S) TopCat.toSSet) (hcolumns n J S) r

theorem isIso_homologyMap_of_comm {A B : SSet.{u}} {M : ModuleCat.{u} ℚ} {r : ℕ}
    (f : A ⟶ A) (g : B ⟶ B) (h : A ⟶ B) (he : f ≫ h = h ≫ g) (hh : IsIso h)
    [IsIso (SSet.homologyMap g M r)] : IsIso (SSet.homologyMap f M r) :=
  isIso_homologyMap_of_conj f g (asIso h) he

set_option maxHeartbeats 2000000 in
theorem original_analytic_power_rat_section_of_columns (k : ℕ) (hk : 0 < k)
    (hcolumns : OriginalAnalyticPowerColumnwise k hk)
    {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) (r : ℕ) :
    IsIso (SSet.homologyMap (E0an.map (homRCC CT hRT hRT (psiSNHom k hk) J S))
      (ModuleCat.of ℚ ℚ) r) := by
  haveI := original_analytic_power_diag_ratHomology k hk hcolumns J S r
  exact isIso_homologyMap_of_comm _ _ _ (psiAnTop_sec k hk J S) (anSecIso J S).isIso_hom

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.AnalyticPower
