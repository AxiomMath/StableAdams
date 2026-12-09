module

public import StableAdams.Algebra.Homology.ChainComplex.HomologyCoproduct
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WithRankZeroSpecial
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.ArithmeticLocalization
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.Unit
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyLowDegree
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The level-one units are integral `ℤ_(p)`-homology localizations

* `sigmaH_isColimit`: homology of the explicit coproduct `SigmaSS` is the coproduct of the homologies
  (`sigmaCoconeSS_isColimit`, `homology_cofan_isColimit`);
* **`isIso_homology_sigmaMap`**: a coproduct of homology isomorphisms is a homology isomorphism;
* **`locUnitV_sigma`**: at level one, the corrected unit `A(𝟏) ⟶ locV(𝟏)` is the coproduct over the ranks of
  `η ≫ facV` (`fibSigmaIso`);
* **`isIso_homology_RP_unitV`**: if every rank fibre of `A(𝟏)` is in `HasGoodFib`, the `𝒫_p` unit at level one is a
  `ℤ_(p)`-homology isomorphism in every degree (`isIso_homology_RP_vartheta`, `facV_weak`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

section Sigma

variable {ι : Type} [DecidableEq ι] (R : Type) [Ring R]

/-- **Homology of the explicit coproduct.** -/
def sigmaH_isColimit (X : ι → SSet.{0}) (q : ℕ) :
    IsColimit (Cofan.mk ((SigmaSS X).homology (ModuleCat.of R R) q)
      fun i => SSet.homologyMap (sigmaι X i) (ModuleCat.of R R) q) :=
  homology_cofan_isColimit ((isColimitMapCoconeCofanMkEquiv
    ((SSet.chainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)) _ _)
      (isColimitOfPreserves _ (sigmaCoconeSS_isColimit X : IsColimit (Cofan.mk (SigmaSS X) (sigmaι X))))) q

/-- **A coproduct of homology isomorphisms is a homology isomorphism.** -/
theorem isIso_homology_sigmaMap {X Y : ι → SSet.{0}} (f : ∀ i, X i ⟶ Y i) (q : ℕ)
    (hf : ∀ i, IsIso (SSet.homologyMap (f i) (ModuleCat.of R R) q)) :
    IsIso (SSet.homologyMap (sigmaMapSS f) (ModuleCat.of R R) q) := by
  have hX := sigmaH_isColimit R X q
  have hY := sigmaH_isColimit R Y q
  have hι : ∀ i, sigmaι X i ≫ sigmaMapSS f = f i ≫ sigmaι Y i := fun i => rfl
  let g := Cofan.IsColimit.desc hY fun i => inv (SSet.homologyMap (f i) (ModuleCat.of R R) q) ≫
    SSet.homologyMap (sigmaι X i) (ModuleCat.of R R) q
  have hg : ∀ i, SSet.homologyMap (sigmaι Y i) (ModuleCat.of R R) q ≫ g =
      inv (SSet.homologyMap (f i) (ModuleCat.of R R) q) ≫ SSet.homologyMap (sigmaι X i) (ModuleCat.of R R) q :=
    fun i => Cofan.IsColimit.fac hY _ i
  refine ⟨g, Cofan.IsColimit.hom_ext hX _ _ fun i => ?_, Cofan.IsColimit.hom_ext hY _ _ fun i => ?_⟩
  · change SSet.homologyMap (sigmaι X i) _ q ≫ SSet.homologyMap (sigmaMapSS f) _ q ≫ g =
      SSet.homologyMap (sigmaι X i) _ q ≫ 𝟙 _
    rw [← Category.assoc, ← SSet.homologyMap_comp, hι, SSet.homologyMap_comp, Category.assoc, hg,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · change SSet.homologyMap (sigmaι Y i) _ q ≫ g ≫ SSet.homologyMap (sigmaMapSS f) _ q =
      SSet.homologyMap (sigmaι Y i) _ q ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.assoc, ← SSet.homologyMap_comp, hι, SSet.homologyMap_comp,
      IsIso.inv_hom_id_assoc, Category.comp_id]

end Sigma

section Unit

variable {M : Type} [AddCommMonoid M] {A : GammaSpace.{0}} (r : A ⟶ gammaSpace M) {L : SSet.{0} ⥤ SSet.{0}}
  (η : 𝟭 SSet.{0} ⟶ L)

/-- **At level one the corrected unit is the coproduct of `η ≫ facV` over the ranks.** -/
theorem locUnitV_sigma (X : FinPt) :
    PtSSet.toSSet.map ((locUnitV r η).hom.app X) ≫ (fibSigmaIso (locRankV r L) X).hom =
      (fibSigmaIso r X).hom ≫ sigmaMapSS (fun w => η.app (fib r X w) ≫ facV r L X w) := by
  ext K σ
  change (⟨rk (locRankV r L) (unitW r η σ _ rfl), ⟨unitW r η σ _ rfl, rfl⟩⟩ : Σ w, (fib (locRankV r L) X w).obj K) =
    ⟨rk r σ, ⟨nrm r L X (rk r σ) ((η.app (fib r X (rk r σ))).app K ⟨σ, rfl⟩), eltRankV_nrm r L _ _⟩⟩
  exact sigma_fib_eq (locRankV r L) X _ _ _ rfl _

end Unit

section Pp

variable (p : ℕ) [Fact p.Prime] {M : Type} [AddCommMonoid M] {A : GammaSpace.{0}} (r : A ⟶ gammaSpace M)

/-- **The corrected `𝒫_p` unit at level one is a `ℤ_(p)`-homology isomorphism** when every rank fibre is good. -/
theorem isIso_homology_RP_unitV (hG : ∀ w, HasGoodFib (fib r (FinPt.of 1) w)) (q : ℕ) :
    IsIso (SSet.homologyMap (PtSSet.toSSet.map ((locUnitV r (varthetaNat p)).hom.app (FinPt.of 1)))
      (ModuleCat.of (RP.{0} p) (RP.{0} p)) q) := by
  classical
  have hs : IsIso (SSet.homologyMap (sigmaMapSS (fun w => (varthetaNat p).app (fib r (FinPt.of 1) w) ≫
      facV r (pUFunctor p) (FinPt.of 1) w)) (ModuleCat.of (RP.{0} p) (RP.{0} p)) q) := by
    refine isIso_homology_sigmaMap (RP.{0} p) _ q fun w => ?_
    rw [SSet.homologyMap_comp]
    have h1 := isIso_homology_RP_vartheta p _ (hG w) q
    have h2 := (quasiIsoAt_iff_isIso_homologyMap _ q).1
      ((quasiIso_chainComplexMap_of_weakEquivalence _
        (facV_weak r (pUFunctor p) (FinPt.of 1) (contractible_pU_ptS p) w) (RP.{0} p)).quasiIsoAt q)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have e := locUnitV_sigma r (varthetaNat p) (FinPt.of 1)
  have e2 : PtSSet.toSSet.map ((locUnitV r (varthetaNat p)).hom.app (FinPt.of 1)) =
      (fibSigmaIso r (FinPt.of 1)).hom ≫ sigmaMapSS (fun w => (varthetaNat p).app (fib r (FinPt.of 1) w) ≫
        facV r (pUFunctor p) (FinPt.of 1) w) ≫ (fibSigmaIso (locRankV r (pUFunctor p)) (FinPt.of 1)).inv := by
    rw [← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e2, SSet.homologyMap_comp, SSet.homologyMap_comp]
  infer_instance

end Pp

end StableAdams.AlgebraicPermutativeCategories.RankLocal
