module

public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.Pi2LevelOne
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.TelescopeLeg
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.WeakEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of `sGamma(𝟏)` and of the singular telescope `Sing T`, at explicit basepoints

Along the level-one zigzag `sGamma(𝟏) ≅ B_sing S⁻¹𝒰 ← B_sing 𝒯fr → Sing T`
(`oneSingIso`, `frZigzag_weak`), with the basepoints kept explicit:

* `V0`, `frBase = (0, ⟨0, V0⟩)`: the framed object of rank `0` (the unique frame in `Finf 0`); `frBase_unit`: it maps
  to the unit `(0, 0)` of `S⁻¹𝒰`;
* `real_base`: a continuous internal functor carries the realized basepoint of `ptSing A a₀` to that of
  `ptSing B (Φ a₀)` (`realBase_naturality`, `ptSingMap`);
* **`sGammaSUEquiv`**, **`frSUEquiv`**, **`frTelEquiv`**, **`levelOneTelEquiv`**:
  `π_{n+1}(|sGamma(𝟏)|, ∗) ≃* π_{n+1}(|Sing T|, telBase)`, where `telBase = |frTelMap|(∗_{frBase})`.
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
open StableAdams.SectionedFibrationClassification

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- The frame of rank `0`. -/
def V0 : Finf 0 := Union.stg (padF 0) 0 ⟨0, Subsingleton.elim _ _⟩

/-- The framed object of rank `0`. -/
def frBase : frCat.Ob := ((0, ⟨0, V0⟩) : FrOb)

theorem frBase_unit : (frForget.comp telValF).obMap frBase = sContPermCat.unit := rfl

/-- Continuous internal functors carry realized basepoints of pointed singular nerves. -/
theorem real_base {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (a₀ : A.Ob) :
    (SSet.toTop.map Φ.singNerveMap).hom (PtSSet.realBase (GammaSpaceRigidSections.ptSing A a₀)) =
      PtSSet.realBase (GammaSpaceRigidSections.ptSing B (Φ.obMap a₀)) :=
  Spectrum.realBase_naturality (GammaSpaceRigidSections.ptSingMap Φ rfl)

/-- Transport of homotopy groups along an equality of basepoints. -/
def castMulEquiv {X : Type*} [TopologicalSpace X] {x y : X} (h : x = y) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) X x ≃* HomotopyGroup (Fin (n + 1)) X y :=
  homotopyMulEquiv (ContinuousMap.id X) (ContinuousMap.id X) (fun _ => rfl) (fun _ => rfl) h

/-- `π_{n+1}(|sGamma(𝟏)|, ∗) ≃* π_{n+1}(|B_sing S⁻¹𝒰|, ∗_{(0,0)})` through `oneSingIso`. -/
def sGammaSUEquiv (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (sGamma.obj.obj (FinPt.of 1))))
        (PtSSet.realBase (sGamma.obj.obj (FinPt.of 1))) ≃*
      HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (GammaSpaceRigidSections.ptSing sContPermCat.toContArrowCat sContPermCat.unit)))
        (PtSSet.realBase (GammaSpaceRigidSections.ptSing sContPermCat.toContArrowCat sContPermCat.unit)) :=
  homotopyMulEquiv (SSet.toTop.map (GammaSpaceRigidSections.oneSingIso sContPermCat).hom).hom
    (SSet.toTop.map (GammaSpaceRigidSections.oneSingIso sContPermCat).inv).hom
    (fun t => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]; rfl)
    (fun t => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]; rfl)
    (real_base (GammaSpaceRigidSections.epsOne sContPermCat) _)

/-- `π_{n+1}(|B_sing 𝒯fr|, ∗_{frBase}) ≃* π_{n+1}(|B_sing S⁻¹𝒰|, ∗_{(0,0)})` (`frZigzag_weak`). -/
def frSUEquiv (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (GammaSpaceRigidSections.ptSing frCat frBase))) (PtSSet.realBase (GammaSpaceRigidSections.ptSing frCat frBase)) ≃*
      HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (GammaSpaceRigidSections.ptSing sContPermCat.toContArrowCat sContPermCat.unit)))
        (PtSSet.realBase (GammaSpaceRigidSections.ptSing sContPermCat.toContArrowCat sContPermCat.unit)) :=
  (weakMulEquiv _ frZigzag_weak.2 n _).trans (castMulEquiv (X := SSet.toTop.obj (PtSSet.toSSet.obj (GammaSpaceRigidSections.ptSing sContPermCat.toContArrowCat sContPermCat.unit)))
    (real_base (frForget.comp telValF) frBase) n)

/-- The telescope basepoint. -/
def telBase : SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of Tel)) :=
  (SSet.toTop.map frTelMap).hom (PtSSet.realBase (GammaSpaceRigidSections.ptSing frCat frBase))

/-- `π_{n+1}(|B_sing 𝒯fr|, ∗_{frBase}) ≃* π_{n+1}(|Sing T|, telBase)` (`frZigzag_weak`). -/
def frTelEquiv (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (GammaSpaceRigidSections.ptSing frCat frBase))) (PtSSet.realBase (GammaSpaceRigidSections.ptSing frCat frBase)) ≃*
      HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of Tel))) telBase :=
  weakMulEquiv frTelMap frZigzag_weak.1 n _

/-- **`π_{n+1}(|sGamma(𝟏)|, ∗) ≃* π_{n+1}(|Sing T|, telBase)`** along the level-one zigzag. -/
def levelOneTelEquiv (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (sGamma.obj.obj (FinPt.of 1))))
        (PtSSet.realBase (sGamma.obj.obj (FinPt.of 1))) ≃*
      HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of Tel))) telBase :=
  (sGammaSUEquiv n).trans ((frSUEquiv n).symm.trans (frTelEquiv n))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
