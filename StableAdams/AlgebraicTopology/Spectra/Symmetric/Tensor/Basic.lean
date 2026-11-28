module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.DayProduct
public import StableAdams.CategoryTheory.Monoidal.Mod.RightTensor
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed

@[expose] public section

/-!
# The simplicial tensor of symmetric spectra with pointed simplicial sets

Also: `seqFree 0 S⁰ ≅ 𝟙` (both corepresent level-zero evaluation), and
`seqFree a B ⊗ seqFree b K ≅ seqFree (a + b) (B ∧ K)`.
-/

open CategoryTheory MonoidalCategory Limits Opposite

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open scoped DayFunctor MonoidalCategory.ExternalProduct

/-- The free sequence on `S⁰` in degree zero corepresents level-zero evaluation. -/
noncomputable def seqFreeCorep (n : ℕ) (B : PointedSSet.{0}) :
    (evSeq n ⋙ coyoneda.obj (op B)).CorepresentableBy ((seqFree n).obj B) where
  homEquiv := (seqFreeAdj n).homEquiv _ _
  homEquiv_comp g f := (seqFreeAdj n).homEquiv_naturality_right f g

/-- The Day unit corepresents level-zero evaluation at `S⁰`. -/
noncomputable def unitCorep :
    (evSeq 0 ⋙ coyoneda.obj (op (𝟙_ PointedSSet.{0}))).CorepresentableBy
      (𝟙_ SymmetricSequence.{0}) where
  homEquiv {H} :=
    { toFun f := DayFunctor.ν FiniteBijection PointedSSet.{0} ≫ f.natTrans.app (𝟙_ _)
      invFun φ := DayFunctor.unitDesc φ
      left_inv f := DayFunctor.unit_hom_ext (DayFunctor.ν_comp_unitDesc _)
      right_inv φ := DayFunctor.ν_comp_unitDesc φ }
  homEquiv_comp g f := by
    change _ ≫ (f.natTrans ≫ g.natTrans).app _ = (_ ≫ f.natTrans.app _) ≫ g.natTrans.app _
    simp

/-- `F₀^{seq} S⁰ ≅ 𝟙`. -/
noncomputable def unitSeqIso : (seqFree 0).obj (𝟙_ PointedSSet.{0}) ≅ 𝟙_ SymmetricSequence.{0} :=
  (seqFreeCorep 0 _).uniqueUpToIso unitCorep

/-- The Day product of two free sequences corepresents level `a + b` evaluation at `B ∧ K`. -/
noncomputable def freeTensorCorep (a b : ℕ) (B K : PointedSSet.{0}) :
    (evSeq (a + b) ⋙ coyoneda.obj (op (B ⊗ K))).CorepresentableBy (fX a B ⊗ fY b K) where
  homEquiv {H} := freeTensorHomEquiv a b B K H
  homEquiv_comp g f := freeTensorHomEquiv_comp a b B K f g

/-- `seqFree a B ⊗ seqFree b K ≅ seqFree (a + b) (B ∧ K)`. -/
noncomputable def freeTensorIso (a b : ℕ) (B K : PointedSSet.{0}) :
    fX a B ⊗ fY b K ≅ (seqFree (a + b)).obj (B ⊗ K) :=
  (freeTensorCorep a b B K).uniqueUpToIso (seqFreeCorep (a + b) (B ⊗ K))

/-- The simplicial tensor `(E, K) ↦ E ⊗ F₀^{seq} K` of spectra with pointed simplicial sets. -/
noncomputable def spTensor : SymmetricSpectrum ⥤ PointedSSet.{0} ⥤ SymmetricSpectrum :=
  ModLim.rtModFunctor SymmetricSequence.sphere ⋙ (Functor.whiskeringLeft _ _ _).obj (seqFree 0)

lemma spTensor_obj_obj (E : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (spTensor.obj E).obj K = ModLim.rtMod SymmetricSequence.sphere E ((seqFree 0).obj K) := rfl

lemma spTensor_obj_obj_X (E : SymmetricSpectrum) (K : PointedSSet.{0}) :
    ((spTensor.obj E).obj K).X = E.X ⊗ (seqFree 0).obj K := rfl

/-- On free spectra: `F_a B ⊗ K ≅ F_a (B ∧ K)` as modules. -/
noncomputable def freeSpTensorIso (a : ℕ) (B K : PointedSSet.{0}) :
    (spTensor.obj ((freeSpectrum a).obj B)).obj K ≅ (freeSpectrum a).obj (B ⊗ K) :=
  ModLim.freeRtModIso SymmetricSequence.sphere _ _ ≪≫
    (freeModuleFunctor SymmetricSequence.sphere).mapIso (freeTensorIso a 0 B K)

lemma spTensor_flip_map_hom (K : PointedSSet.{0}) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    ((spTensor.flip.obj K).map f).hom = f.hom ▷ (seqFree 0).obj K :=
  ModLim.rtModFunctor_map_app_hom _ f _

/-- Underlying the module tensor in the first variable is `- ⊗ F₀^{seq} K`. -/
noncomputable def spTensorFlipForgetIso (K : PointedSSet.{0}) :
    Mod.forget SymmetricSequence.sphere ⋙ tensorRight ((seqFree 0).obj K) ≅
      spTensor.flip.obj K ⋙ Mod.forget SymmetricSequence.sphere :=
  NatIso.ofComponents (fun E => Iso.refl (E.X ⊗ (seqFree 0).obj K)) (fun {E E'} f =>
    (Category.comp_id _).trans ((spTensor_flip_map_hom K f).symm.trans (Category.id_comp _).symm))

instance spTensor_flip_preservesColimits (K : PointedSSet.{0}) :
    PreservesColimits (spTensor.flip.obj K) := by
  have : PreservesColimits (spTensor.flip.obj K ⋙ Mod.forget SymmetricSequence.sphere) :=
    preservesColimits_of_natIso (spTensorFlipForgetIso K)
  exact preservesColimits_of_reflects_of_preserves _ (Mod.forget SymmetricSequence.sphere)

end StableAdams.SectionedFibrationClassification.SymSp
