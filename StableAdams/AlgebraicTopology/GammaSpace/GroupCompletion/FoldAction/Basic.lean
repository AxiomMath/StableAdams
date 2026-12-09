module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.McDuffSegalGroupCompletion

def inclV (X : SSet.{u}) (v : X _⦋0⦌) : X ⟶ SSetPow X 2 where
  app k := TypeCat.ofHom fun x => ![X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op v, x]
  naturality k l θ := by
    ext x
    funext i
    fin_cases i
    · change X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op v =
        X.map θ (X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op v)
      change _ = (X.map (SimplexCategory.const k.unop ⦋0⦌ 0).op ≫ X.map θ) v
      rw [← Functor.map_comp]
      congr 2
    · rfl

theorem inclV_natural {X Y : SSet.{u}} (f : X ⟶ Y) (v : X _⦋0⦌) :
    inclV X v ≫ powMap f 2 = f ≫ inclV Y (f.app _ v) := by
  ext k x
  funext i
  fin_cases i
  · exact ConcreteCategory.congr_hom (f.naturality
      (SimplexCategory.const k.unop ⦋0⦌ 0).op) v
  · rfl

abbrev foldB (B : GammaSpace.{u}) :
    PtSSet.toSSet.obj (B.obj.obj (FinPt.of 2)) ⟶
      PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1)) :=
  PtSSet.toSSet.map (B.obj.map (FinPt.fold 2))

theorem foldB_natural {A B : GammaSpace.{u}} (f : A ⟶ B) :
    foldB A ≫ PtSSet.toSSet.map (f.hom.app (FinPt.of 1)) =
      PtSSet.toSSet.map (f.hom.app (FinPt.of 2)) ≫ foldB B := by
  exact congrArg (fun g => PtSSet.toSSet.map g) (f.hom.naturality (FinPt.fold 2))

variable (R : Type u) [CommRing R]

theorem isIso_homologyMap_of_weak {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : SSetW.IsWeakEquivalence f) (q : ℕ) :
    IsIso (SSet.homologyMap f (ModuleCat.of R R) q) :=
  (quasiIsoAt_iff_isIso_homologyMap _ q).1 ((quasiIso_iff _).1
    (StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence f hf R) q)

def actH (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (v : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ) :
    (SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1)))
      (ModuleCat.of R R) q : ModuleCat R) ⟶
    SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) (ModuleCat.of R R) q :=
  have := isIso_homologyMap_of_weak R (B.segalMap 2) (hB 2) q
  SSet.homologyMap (inclV _ v) (ModuleCat.of R R) q ≫
    inv (SSet.homologyMap (B.segalMap 2) (ModuleCat.of R R) q) ≫
    SSet.homologyMap (foldB B) (ModuleCat.of R R) q

theorem actH_natural {A B : GammaSpace.{u}} (hA : A.IsSpecial) (hB : B.IsSpecial)
    (f : A ⟶ B) (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌) (q : ℕ) :
    actH R A hA v q ≫ SSet.homologyMap (PtSSet.toSSet.map (f.hom.app (FinPt.of 1)))
      (ModuleCat.of R R) q =
    SSet.homologyMap (PtSSet.toSSet.map (f.hom.app (FinPt.of 1))) (ModuleCat.of R R) q ≫
      actH R B hB ((PtSSet.toSSet.map (f.hom.app (FinPt.of 1))).app _ v) q := by
  have := isIso_homologyMap_of_weak R (A.segalMap 2) (hA 2) q
  have := isIso_homologyMap_of_weak R (B.segalMap 2) (hB 2) q
  have hs := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q)
    (GammaSpace.segalMap_naturality f.hom 2)
  have hi := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q)
    (inclV_natural (PtSSet.toSSet.map (f.hom.app (FinPt.of 1))) v)
  have hf := congrArg (fun g => SSet.homologyMap g (ModuleCat.of R R) q) (foldB_natural f)
  simp only [SSet.homologyMap_comp] at hs hi hf
  have hinv :
      inv (SSet.homologyMap (A.segalMap 2) (ModuleCat.of R R) q) ≫
        SSet.homologyMap (PtSSet.toSSet.map (f.hom.app (FinPt.of 2))) (ModuleCat.of R R) q =
      SSet.homologyMap (powMap (PtSSet.toSSet.map (f.hom.app (FinPt.of 1))) 2)
        (ModuleCat.of R R) q ≫
        inv (SSet.homologyMap (B.segalMap 2) (ModuleCat.of R R) q) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, hs, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  simp only [actH, Category.assoc]
  rw [hf, ← Category.assoc _ _ (SSet.homologyMap (foldB B) (ModuleCat.of R R) q),
    hinv, Category.assoc, ← Category.assoc, hi, Category.assoc]

abbrev liftedIntegerCoefficient : ModuleCat.{1} (ULift.{1} ℤ) :=
  ModuleCat.of (ULift.{1} ℤ) (ULift.{1} ℤ)

def liftedIntegerRingEquiv : ULift.{1} ℤ ≃+* ℤ := ULift.ringEquiv

@[simp] theorem liftedIntegerRingEquiv_apply (z : ULift.{1} ℤ) :
    liftedIntegerRingEquiv z = z.down := rfl

@[simp] theorem liftedIntegerRingEquiv_symm_apply (z : ℤ) :
    liftedIntegerRingEquiv.symm z = ULift.up z := rfl

end StableAdams.McDuffSegalGroupCompletion
