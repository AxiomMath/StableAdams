module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CommaFiberCylinder
public import StableAdams.AlgebraicTopology.Picard.GammaSpace.FiberDiagram
public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev norm {E : SSet.{1}} (q : E ⟶ CoCart.NFin.{1}) (n : ℕ) :
    CommaRect.LB q (CoCart.pt n) ⟶
      PtSSet.toSSet.obj ((PicardGamma.gamma q).obj.obj (FinPt.of n)) :=
  (GammaNormalize.quotientMap (PicardGamma.diagram q)).app (FinPt.of n)

def gammaFibreInclude {E : SSet.{1}} (q : E ⟶ CoCart.NFin.{1}) (n : ℕ) :
    (CommaRect.Eb q (CoCart.pt n) : SSet.{1}) ⟶
      PtSSet.toSSet.obj ((PicardGamma.gamma q).obj.obj (FinPt.of n)) :=
  CommaRect.incl q (CoCart.pt n) ≫ norm q n

variable {E K : SSet.{1}} (q : E ⟶ CoCart.NFin.{1}) {m n : ℕ}
  (f : FinPt.of m ⟶ FinPt.of n)
  (H : K ⊗ Δ[1] ⟶ E)
  (hH : H ≫ q = snd _ _ ≫ SSet.yonedaEquiv.symm
    (show CoCart.NFin.{1} _⦋1⦌ from ComposableArrows.mk₁ (InvertibleComponents.baseMap f)))

def gammaCylinder :
    K ⊗ (Δ[1] : SSet.{1}) ⟶ PtSSet.toSSet.obj ((PicardGamma.gamma q).obj.obj (FinPt.of n)) :=
  commaCylinder q (InvertibleComponents.baseMap f) H hH ≫ norm q n

include hH in
theorem gammaCylinder_zero_over :
    CoCart.vI K 0 ≫ H ≫ q = SSet.const (CommaRect.bv (CoCart.pt m)) := by
  rw [hH, ← Category.assoc]
  simp only [CoCart.vI, lift_snd, SSet.const_comp]
  erw [SSet.yonedaEquiv.apply_symm_apply]
  apply congrArg (fun v : CoCart.NFin.{1} _⦋0⦌ ↦ SSet.const (X := K) v)
  let edge : CoCart.NFin.{1} _⦋1⦌ := ComposableArrows.mk₁ (InvertibleComponents.baseMap f)
  have hv : (SSet.stdSimplex.const 1 0 (op ⦋0⦌) : (Δ[1] : SSet.{1}) _⦋0⦌) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (n := 0) 1) := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  exact (congrArg (fun v ↦ (SSet.yonedaEquiv.symm edge).app (op ⦋0⦌) v) hv).trans
    ((SSet.yonedaEquiv_symm_app_objEquiv_symm edge
      (m := op ⦋0⦌) (SimplexCategory.δ (n := 0) 1)).trans
        (LeftFibTot.n1_δ1 (InvertibleComponents.baseMap f)))

include hH in
theorem gammaCylinder_one_over :
    CoCart.vI K 1 ≫ H ≫ q = SSet.const (CommaRect.bv (CoCart.pt n)) := by
  rw [hH, ← Category.assoc]
  simp only [CoCart.vI, lift_snd, SSet.const_comp]
  erw [SSet.yonedaEquiv.apply_symm_apply]
  apply congrArg (fun v : CoCart.NFin.{1} _⦋0⦌ ↦ SSet.const (X := K) v)
  let edge : CoCart.NFin.{1} _⦋1⦌ := ComposableArrows.mk₁ (InvertibleComponents.baseMap f)
  have hv : (SSet.stdSimplex.const 1 1 (op ⦋0⦌) : (Δ[1] : SSet.{1}) _⦋0⦌) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (n := 0) 0) := by
    apply SSet.stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  exact (congrArg (fun v ↦ (SSet.yonedaEquiv.symm edge).app (op ⦋0⦌) v) hv).trans
    ((SSet.yonedaEquiv_symm_app_objEquiv_symm edge
      (m := op ⦋0⦌) (SimplexCategory.δ (n := 0) 0)).trans
        (LeftFibTot.n1_δ0 (InvertibleComponents.baseMap f)))

def gammaCylinder_source : K ⟶ (CommaRect.Eb q (CoCart.pt m) : SSet.{1}) :=
  ContrFiber.fibLift q (CommaRect.bv (CoCart.pt m)) (CoCart.vI K 0 ≫ H)
    (by rw [Category.assoc, gammaCylinder_zero_over q f H hH])

def gammaCylinder_target : K ⟶ (CommaRect.Eb q (CoCart.pt n) : SSet.{1}) :=
  ContrFiber.fibLift q (CommaRect.bv (CoCart.pt n)) (CoCart.vI K 1 ≫ H)
    (by rw [Category.assoc, gammaCylinder_one_over q f H hH])

theorem gammaCylinder_zero (s : K ⟶ (CommaRect.Eb q (CoCart.pt m) : SSet.{1}))
    (hs : CoCart.vI K 0 ≫ H = s ≫ (CommaRect.Eb q (CoCart.pt m)).ι) :
    CoCart.vI K 0 ≫ gammaCylinder q f H hH =
      s ≫ gammaFibreInclude q m ≫ PtSSet.toSSet.map ((PicardGamma.gamma q).obj.map f) := by
  have hnorm :
      CommaRect.LBmap q (InvertibleComponents.baseMap f) ≫ norm q n =
        norm q m ≫ PtSSet.toSSet.map ((PicardGamma.gamma q).obj.map f) :=
    (GammaNormalize.quotientMap (PicardGamma.diagram q)).naturality f
  have hface := commaCylinder_zero q (InvertibleComponents.baseMap f) H hH s hs
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k : K ⟶ CommaRect.LB q (CoCart.pt n) ↦ k ≫ norm q n) hface).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k ↦ s ≫ CommaRect.incl q (CoCart.pt m) ≫ k) hnorm).trans
          (by simp only [gammaFibreInclude, Category.assoc]))))

theorem gammaCylinder_one (t : K ⟶ (CommaRect.Eb q (CoCart.pt n) : SSet.{1}))
    (ht : CoCart.vI K 1 ≫ H = t ≫ (CommaRect.Eb q (CoCart.pt n)).ι) :
    CoCart.vI K 1 ≫ gammaCylinder q f H hH = t ≫ gammaFibreInclude q n := by
  have hface := commaCylinder_one q (InvertibleComponents.baseMap f) H hH t ht
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k : K ⟶ CommaRect.LB q (CoCart.pt n) ↦ k ≫ norm q n) hface).trans
      (Category.assoc _ _ _))

end StableAdams.EvenPicardSpectrum.MayRectification
