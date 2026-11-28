module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.ConstantDiagram
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.TrivialIndex
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyInvariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The target of `β` and the completed diagonal singular object

`betaRaw` lands in the homotopy limit over the actual skeleton `PS Ω X` of the constant diagram with
value `C(diag Sing P(Xo))`. This file compares it with the lifted completed diagonal singular object:

* `liftTarget C Xo := ulift (C(diag Sing P(Xo)))` in `SSet.{1}`;
* `constTarget : liftTarget C Xo ⟶ holim_{PS} (const ⋙ C)`: the inverse of
  `holimTrivialIso` over the one-object index followed by restriction along `starPS`;
* `constTarget_weq`: it is a weak equivalence (terminal canonical cover, cofinality);
* `constTarget_natural`: it is natural for the actual maps of simplicial complex schemes,
  `constTarget ≫ singTargetMap φ C = ulift (C (diag Sing P(φ))) ≫ constTarget` — no inverse is used;

Thus `β` is the zigzag `setC ⟶ holim(const) ⟵ ulift C(diag Sing P(Xo))` whose right leg is a proved weak
equivalence, natural in the actual maps.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomotopicalAlgebra Opposite

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open StableAdams.EtaleHomotopyType HoLim StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover

instance : Unique OnePt := inferInstanceAs (Unique PUnit.{2})

variable {Ω : Type} [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-- The constant diagram over the one-object index. -/
noncomputable abbrev oneDiag (Xo : SimplicialObject (Over SpecC)) : OnePt ⥤ SSet.{0} :=
  (Functor.const OnePt).obj ((singBisimp ⋙ bisimplicialDiag).obj Xo) ⋙ C

/-- The lifted completed diagonal singular object `C(diag Sing P(Xo))`. -/
noncomputable abbrev liftTarget (Xo : SimplicialObject (Over SpecC)) : SSet.{1} :=
  SSet.uliftFunctor.{1, 0}.obj (C.obj ((singBisimp ⋙ bisimplicialDiag).obj Xo))

variable (Xo : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))]

/-- **The comparison of the lifted completed singular object with the target of `β`.** -/
noncomputable def constTarget :
    liftTarget C Xo ⟶ (holim (PS Ω (Xo ⋙ Over.forget SpecC))).obj
      ((fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj Xo)) ⋙ C) :=
  (holimTrivialIso (oneDiag C Xo)).inv ≫ holimRestrict (starPS (Ω := Ω) (X := Xo ⋙ Over.forget SpecC)) (oneDiag C Xo)

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **The comparison is a weak equivalence.** -/
theorem constTarget_weq : WeakEquivalence (constTarget (Ω := Ω) C Xo) := by
  have h : WeakEquivalence (holimRestrict (starPS (Ω := Ω) (X := Xo ⋙ Over.forget SpecC)) (oneDiag C Xo)) :=
    (kq_weakEquivalence_iff _).2 (holimRestrict_starPS_weq _)
  rw [constTarget]
  infer_instance

variable {Yo : SimplicialObject (Over SpecC)} [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (op n))]

/-- The map of one-object diagrams induced by `φ`. -/
noncomputable def oneNat (φ : Yo ⟶ Xo) : oneDiag C Yo ⟶ oneDiag C Xo where
  app _ := C.map ((singBisimp ⋙ bisimplicialDiag).map φ)
  naturality _ _ _ := by simp

/-- **Naturality of the comparison** for the actual maps of simplicial complex schemes. -/
theorem constTarget_natural (φ : Yo ⟶ Xo) :
    constTarget (Ω := Ω) C Yo ≫ singTargetMap (Ω := Ω) φ C =
      SSet.uliftFunctor.map (C.map ((singBisimp ⋙ bisimplicialDiag).map φ)) ≫ constTarget (Ω := Ω) C Xo := by
  have hc : holimRestrict (starPS (Ω := Ω) (X := Xo ⋙ Over.forget SpecC)) (oneDiag C Yo) =
      holimRestrict (starPS (Ω := Ω) (X := Yo ⋙ Over.forget SpecC)) (oneDiag C Yo) ≫
        holimRestrict (pullS (Ω := Ω) (fgt φ)) (starPS ⋙ oneDiag C Yo) :=
    holimRestrict_comp (starPS (Ω := Ω) (X := Yo ⋙ Over.forget SpecC)) (pullS (Ω := Ω) (fgt φ)) (oneDiag C Yo)
  have hn := holimRestrict_naturality (starPS (Ω := Ω) (X := Xo ⋙ Over.forget SpecC)) (oneNat C Xo φ)
  have he := evalH_map (oneNat C Xo φ)
  have step : holimRestrict (starPS (Ω := Ω) (X := Yo ⋙ Over.forget SpecC)) (oneDiag C Yo) ≫
      holimRestrict (pullS (Ω := Ω) (fgt φ)) (starPS ⋙ oneDiag C Yo) ≫
        (holim (PS Ω (Xo ⋙ Over.forget SpecC))).map (starPS.whiskerLeft (oneNat C Xo φ)) =
      (holim OnePt).map (oneNat C Xo φ) ≫ holimRestrict (starPS (Ω := Ω) (X := Xo ⋙ Over.forget SpecC)) (oneDiag C Xo) := by
    rw [← Category.assoc, ← hc]; exact hn
  have hsq : (holim OnePt).map (oneNat C Xo φ) ≫ (holimTrivialIso (oneDiag C Xo)).hom =
      (holimTrivialIso (oneDiag C Yo)).hom ≫ SSet.uliftFunctor.map (C.map ((singBisimp ⋙ bisimplicialDiag).map φ)) := he
  have hsq' : (holimTrivialIso (oneDiag C Yo)).inv ≫ (holim OnePt).map (oneNat C Xo φ) =
      SSet.uliftFunctor.map (C.map ((singBisimp ⋙ bisimplicialDiag).map φ)) ≫ (holimTrivialIso (oneDiag C Xo)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc constTarget (Ω := Ω) C Yo ≫ singTargetMap (Ω := Ω) φ C
      = (holimTrivialIso (oneDiag C Yo)).inv ≫ ((holim OnePt).map (oneNat C Xo φ) ≫
          holimRestrict (starPS (Ω := Ω) (X := Xo ⋙ Over.forget SpecC)) (oneDiag C Xo)) :=
        congrArg ((holimTrivialIso (oneDiag C Yo)).inv ≫ ·) step
    _ = ((holimTrivialIso (oneDiag C Yo)).inv ≫ (holim OnePt).map (oneNat C Xo φ)) ≫
          holimRestrict (starPS (Ω := Ω) (X := Xo ⋙ Over.forget SpecC)) (oneDiag C Xo) := (Category.assoc _ _ _).symm
    _ = _ := by rw [hsq', Category.assoc]; rfl

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
