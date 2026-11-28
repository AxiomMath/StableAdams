module

public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.ActionBarSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.ConeProduct
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.NormalizerLevelHomotopyEquiv
import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IsoTransfer
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Endpoint 1: the rational homology equivalence of `ulift (Sing tauΦ)`

* `sulChainXIso`, `ι_sulChainXIso_hom`, `sulChainIso`, `sulChainIso_naturality`, **`isIso_homologyMap_sulift`**
  (generic): the chains of `SSet.uliftFunctor.{1,0}.obj X` are those of `X`, naturally, so universe lift of simplicial
  sets preserves homology isomorphisms (any coefficients);
* **`mayLeg_natural`**: the comparison `mayLeg Z : diag Sing Z ⟶ Sing (Q Z)` is natural in `Z`;
* `quasiIso_sing_mapTau`: `Sing (Q (tauFun I S).nerveMap)` is a rational quasi-isomorphism — `quasiIso_tauFun`
  transported along the actual weak equivalences `weq_mayLeg` of `enNerve` / `glNerve` and
  `mayLeg_natural` (2-out-of-3);
* **`ratTauΦ`**: `IsRatHomologyEquiv (SSet.uliftFunctor.{1,0}.map (TopCat.toSSet.map (TopCat.ofHom (tauΦ I S))))`
  for every `n`, `I : Vec n` and `S : RS n` (coefficient change `ℚ ↦ ULift ℚ` by
  `isIso_homologyMap_uliftCoeff`, then `isIso_homologyMap_sulift`).
-/

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

/-! ### Universe lift of simplicial sets on chains (generic) -/

section SUlift

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{0} C] [HasCoproducts.{1} C] (M : C)

/-- The chain groups of `ulift X` and of `X` agree. -/
def sulChainXIso (X : SSet.{0}) (n : ℕ) :
    ((SSet.uliftFunctor.{1, 0}.obj X).chainComplex M).X n ≅ (X.chainComplex M).X n where
  hom := Sigma.desc fun x => X.ιChainComplex (Equiv.ulift x)
  inv := Sigma.desc fun x => (SSet.uliftFunctor.{1, 0}.obj X).ιChainComplex (Equiv.ulift.symm x)
  hom_inv_id := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    change Sigma.ι _ x ≫ _ ≫ _ = Sigma.ι _ x ≫ 𝟙 _
    rw [Sigma.ι_desc_assoc]
    change Sigma.ι _ _ ≫ Sigma.desc _ = _
    refine (Sigma.ι_desc _ _).trans ?_
    rw [Category.comp_id]
    rfl
  inv_hom_id := by
    refine SSet.chainComplex_hom_ext fun x => ?_
    change Sigma.ι _ x ≫ _ ≫ _ = Sigma.ι _ x ≫ 𝟙 _
    rw [Sigma.ι_desc_assoc]
    change Sigma.ι _ _ ≫ Sigma.desc _ = _
    refine (Sigma.ι_desc _ _).trans ?_
    rw [Category.comp_id]
    rfl

theorem ι_sulChainXIso_hom (X : SSet.{0}) {n : ℕ} (x : (SSet.uliftFunctor.{1, 0}.obj X) _⦋n⦌) :
    (SSet.uliftFunctor.{1, 0}.obj X).ιChainComplex x ≫ (sulChainXIso M X n).hom =
      X.ιChainComplex (Equiv.ulift x) :=
  Sigma.ι_desc _ _

/-- **The chains of `ulift X` are those of `X`** (any coefficients). -/
def sulChainIso (X : SSet.{0}) :
    (SSet.uliftFunctor.{1, 0}.obj X).chainComplex M ≅ X.chainComplex M :=
  HomologicalComplex.Hom.isoOfComponents (sulChainXIso M X) (by
    rintro i j (rfl : j + 1 = i)
    refine SSet.chainComplex_hom_ext fun x => ?_
    rw [reassoc_of% ι_sulChainXIso_hom, SSet.ιChainComplex_d, SSet.ιChainComplex_d_assoc,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.smul_comp, ι_sulChainXIso_hom]
    rfl)

theorem sulChainIso_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    SSet.chainComplexMap (SSet.uliftFunctor.{1, 0}.map f) M ≫ (sulChainIso M Y).hom =
      (sulChainIso M X).hom ≫ SSet.chainComplexMap f M := by
  ext n x
  change _ ≫ _ ≫ (sulChainXIso M Y n).hom = _ ≫ (sulChainXIso M X n).hom ≫ _
  rw [SSet.ι_chainComplexMap_f_assoc, ι_sulChainXIso_hom, reassoc_of% ι_sulChainXIso_hom,
    SSet.ι_chainComplexMap_f]
  rfl

variable [CategoryWithHomology C]

/-- **Universe lift of simplicial sets preserves homology isomorphisms** (any coefficients). -/
theorem isIso_homologyMap_sulift {X Y : SSet.{0}} (f : X ⟶ Y) (q : ℕ)
    (h : IsIso (SSet.homologyMap f M q)) :
    IsIso (SSet.homologyMap (SSet.uliftFunctor.{1, 0}.map f) M q) :=
  StableAdams.ArithmeticFractureSquare.StrictLocalization.isIso_homologyMap_of_iso_square (SSet.chainComplexMap f M) _
    (sulChainIso M X).symm (sulChainIso M Y).symm (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc,
        ← sulChainIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]) q h

end SUlift

/-! ### Naturality of `mayLeg` and the exact endpoint -/

open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-- **`mayLeg` is natural** in maps of simplicial spaces. -/
theorem mayLeg_natural {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (φ : Z ⟶ Z') :
    mayLeg Z ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map φ)) =
      diag.map (StableAdams.SimplicialSpaceRealization.singMap φ) ≫ mayLeg Z' := by
  have hq : TopCat.ofHom (StableAdams.SimplicialSpaceRealization.qZ Z) ≫ TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map φ) =
      SSet.toTop.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap φ)) ≫ TopCat.ofHom (StableAdams.SimplicialSpaceRealization.qZ Z') := by
    ext x
    exact (StableAdams.SimplicialSpaceRealization.qZ_natural φ x).symm
  simp only [mayLeg, Category.assoc, ← Functor.map_comp, hq]
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (sSetTopAdj.unit.naturality _).symm

open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

set_option maxHeartbeats 4000000 in
/-- `Sing` of `Q` of the nerve map of the literal `τ̃` functor is a rational quasi-isomorphism (diagonal form). -/
theorem quasiIso_sing_mapTau :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (tauFun I S).nerveMap)))
      ratCoeff) := by
  have hT : QuasiIso (SSet.chainComplexMap (diag.map (StableAdams.SimplicialSpaceRealization.singMap (tauFun I S).nerveMap)) ratCoeff) :=
    quasiIso_tauFun I S
  have hE : QuasiIso (SSet.chainComplexMap (mayLeg (enNerve n I S)) ratCoeff) :=
    StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _
      (weq_mayLeg _ (realizedEN_r16_zigzag (vecI I) (nz S.carrier)).2.1) ℚ
  have hG : QuasiIso (SSet.chainComplexMap (mayLeg (glNerve n I S)) ratCoeff) :=
    StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _
      (weq_mayLeg _ (realizedDGL_r16_zigzag (vecI I) (nz S.carrier)).2.1) ℚ
  have e : ∀ {A B C' : SSet.{0}} (f : A ⟶ B) (g : B ⟶ C'),
      SSet.chainComplexMap (f ≫ g) ratCoeff = SSet.chainComplexMap f ratCoeff ≫ SSet.chainComplexMap g ratCoeff :=
    fun f g => Functor.map_comp _ f g
  have sq : SSet.chainComplexMap (mayLeg (enNerve n I S)) ratCoeff ≫
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map (tauFun I S).nerveMap))) ratCoeff =
      SSet.chainComplexMap (diag.map (StableAdams.SimplicialSpaceRealization.singMap (tauFun I S).nerveMap)) ratCoeff ≫
        SSet.chainComplexMap (mayLeg (glNerve n I S)) ratCoeff := by
    rw [← e, ← e]
    exact congrArg (fun f => SSet.chainComplexMap f ratCoeff) (mayLeg_natural (tauFun I S).nerveMap)
  have h3 : QuasiIso (SSet.chainComplexMap (diag.map (StableAdams.SimplicialSpaceRealization.singMap (tauFun I S).nerveMap)) ratCoeff ≫
      SSet.chainComplexMap (mayLeg (glNerve n I S)) ratCoeff) := inferInstance
  rw [← sq] at h3
  exact quasiIso_of_comp_left (SSet.chainComplexMap (mayLeg (enNerve n I S)) ratCoeff) _

/-- **Endpoint 1**: for every `n`, `I : Vec n` and `S : RS n`, `ulift (Sing tauΦ)` is a rational homology
equivalence (`tauΦ I S` is `Q` of the nerve map of the literal `τ̃` functor, by definition). -/
theorem ratTauΦ :
    StableAdams.ArithmeticFractureSquare.BKRational.IsRatHomologyEquiv
      (SSet.uliftFunctor.{1, 0}.map (TopCat.toSSet.map (TopCat.ofHom (tauΦ I S)))) := fun q => by
  have h0 : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
      (StableAdams.SimplicialSpaceRealization.map (tauFun I S).nerveMap))) ratCoeff q) :=
    (quasiIsoAt_iff_isIso_homologyMap _ q).1 ((quasiIso_sing_mapTau I S).quasiIsoAt q)
  exact isIso_homologyMap_sulift _ _ q (StableAdams.ArithmeticFractureSquare.StrictLocalization.isIso_homologyMap_uliftCoeff.{1} ℚ _ q h0)

end StableAdams.ArithmeticFractureSquare.DiskSphere
