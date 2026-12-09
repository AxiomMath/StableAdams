module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyLimit
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.SingularCechDiagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.SimplicialZigzag
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.ConstantDiagram
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.CechRow
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.KanQuillen
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed analytic comparison through the singular Čech model

Let `X` be a simplicial scheme over `Spec ℂ` with locally noetherian terms, and let
`C : SSet ⥤ SSet` be a coefficient functor. The singular Čech middle object is
`setC ℂ C X = holim_{P(X)} (singCech ⋙ C)` over the poset model `PS` (through `fromSkeleton`). The
hypercover side is `shC X C = holim_{HRRₚ(X)} (S_h ⋙ C)`.

**Strict comparison into the poset index.**

* `μS : S_h ⟶ G₀ ⋙ singRetS`: `μ` into `S_c ∘ cover₀`, then `singCech` of the representative
  isomorphism `cover₀ V ≅ rep (G₀ V)`.
* `μS_aug`: `μS` commutes with the augmentations.
* `μS_comp`: `μS` commutes with the component maps, against `SimplicialZigzag.τ`.

**Completed.**

* `setToMid : setC ⟶ singMidC`: restriction of the homotopy limit along `G₀`. It is a weak
  equivalence (`setToMid_isWeak`), because `G₀` has the right adjoint `R₀`.
* `alphaMid : singMidC ⟶ midEtC`: the component map of the singular middle object, with the square
  `setToMid_alpha` (against `alphaC` and `cechToMid`).
* `rhoShC : shC ⟶ hypEtC`: the completed component map.

**Weak equivalences under explicit coefficient premises.** Suppose `C` takes values in Kan
complexes and preserves weak equivalences; these are kept as hypotheses and not proved for the Bousfield–Kan
completion here. Then:

* `betaC_isWeak`: the completed `β : setC ⟶ singTargetC` is a weak equivalence (objectwise
  Čech descent `isWeak_singCechAug`).

Homotopy invariance of `holim` is used only for objectwise Kan diagrams (`holim_isWeakEquivalence'`),
never in the unrestricted form.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver HoLim SimplicialZigzag SimplicialRigidHypercover

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-! ### The strict comparison into the poset index -/

/-- The inverse representative isomorphisms `cover₀ V ⟶ rep (G₀ V)`, as a natural map. -/
def repInv : (cover₀ : SimplicialRigidHypercover ℂ (Xs X) ⥤ _) ⟶ G₀ ℂ (Xs X) ⋙ fromSkeleton _ where
  app S := (rep S).inv
  naturality _ _ _ := Subsingleton.elim _ _

/-- **The comparison into the poset model**, `S_h ⟶ G₀ ⋙ singRetS`. -/
def μS : analyticSh ℂ X ⟶ G₀ ℂ (Xs X) ⋙ SimplicialRigidCover.singRetS ℂ X :=
  (scAdapter X).μ' ≫ Functor.whiskerRight (repInv X) (SimplicialRigidCover.singCech ℂ X)

/-- **`μS` commutes with the augmentations.** -/
theorem μS_aug : μS X ≫ Functor.whiskerLeft (G₀ ℂ (Xs X))
    (Functor.whiskerLeft (fromSkeleton _) SimplicialRigidCover.singCechAug) = analyticτh ℂ X := by
  rw [← (scAdapter X).μ'_τ, μS, Category.assoc]
  congr 1
  ext S : 2
  exact (SimplicialRigidCover.singCechAug.naturality ((repInv X).app S)).trans (Category.comp_id _)

/-- **`μS` commutes with the component maps**: against `ρ` and the comparison `τ` of
`HRRₚ(X)` with the rigid Čech type. -/
theorem μS_comp : μS X ≫ Functor.whiskerLeft (G₀ ℂ (Xs X))
    (Functor.whiskerLeft (fromSkeleton _) SimplicialRigidCover.singCechComp) =
      analyticρh ℂ X ≫ SimplicialZigzag.τ ℂ (Xs X) := by
  have hx := Functor.whiskerLeft_comp_whiskerRight (repInv X)
    (SimplicialRigidCover.singCechComp (Ω := ℂ) (Xo := X))
  have hτ : SimplicialZigzag.τ ℂ (Xs X) = SimplicialRigidHypercover.toCech ℂ (Xs X) ≫
      Functor.whiskerRight (repInv X) (SimplicialRigidCover.rigidCechType ℂ (Xs X)) :=
    NatTrans.ext (funext fun _ => rfl)
  exact ((Category.assoc _ _ _).trans (congrArg ((scAdapter X).μ' ≫ ·) hx.symm)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Functor.whiskerRight (repInv X) (SimplicialRigidCover.rigidCechType ℂ (Xs X)))
        (scAdapter X).μ'_ρ).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hτ.symm))))

/-! ### The completed comparison -/

variable (C : SSet.{0} ⥤ SSet.{0})

/-- **The completed analytic hypercover type** `holim_{HRRₚ(X)} (S_h ⋙ C)`. -/
abbrev shC : SSet.{1} := (holim (SimplicialRigidHypercover ℂ (Xs X))).obj (analyticSh ℂ X ⋙ C)

/-- The target of the completed hypercover augmentation. -/
abbrev shTargetC : SSet.{1} :=
  (holim (SimplicialRigidHypercover ℂ (Xs X))).obj
    ((Functor.const _).obj (C.obj (singX ptFunctor X)))

/-- The singular middle object on `HRRₚ(X)`, `holim (G₀ ⋙ singRetS ⋙ C)`. -/
abbrev singMidC : SSet.{1} :=
  (holim (SimplicialRigidHypercover ℂ (Xs X))).obj
    (G₀ ℂ (Xs X) ⋙ SimplicialRigidCover.singRetS ℂ X ⋙ C)

/-- The completed component map `shC ⟶ hypEtC`. -/
def rhoShC : shC X C ⟶ SimplicialZigzag.hypEtC ℂ C (Xs X) :=
  (holim _).map (Functor.whiskerRight (analyticρh ℂ X) C)

/-- Restriction of the singular Čech middle object along `G₀`. -/
def setToMid : SimplicialRigidCover.setC ℂ C X ⟶ singMidC X C :=
  holimRestrict (G₀ ℂ (Xs X)) (SimplicialRigidCover.singRetS ℂ X ⋙ C)

/-- The component map of the singular middle object on `HRRₚ(X)`. -/
def alphaMid : singMidC X C ⟶ SimplicialZigzag.midEtC ℂ C (Xs X) :=
  (holim _).map (Functor.whiskerRight (Functor.whiskerLeft (G₀ ℂ (Xs X))
    (Functor.whiskerLeft (fromSkeleton _) SimplicialRigidCover.singCechComp)) C)

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- **The `α` square on the Čech side**: restriction along `G₀` intertwines `alphaC`
with the Čech leg `cechToMid`. -/
theorem setToMid_alpha :
    setToMid X C ≫ alphaMid X C = SimplicialRigidCover.alphaC ℂ C X ≫ SimplicialZigzag.cechToMid ℂ C (Xs X) := by
  exact holimRestrict_naturality (G₀ ℂ (Xs X))
    (Functor.whiskerRight (Functor.whiskerLeft (fromSkeleton _) SimplicialRigidCover.singCechComp) C)

/-- **Restriction along `G₀` is a weak equivalence** (any `C`). -/
theorem setToMid_isWeak : SSetW.IsWeakEquivalence (setToMid X C) :=
  holimRestrict_isWeakEquivalence' (G₀ ℂ (Xs X)) (R₀ ℂ (Xs X)) (G₀_unit ℂ (Xs X))
    (G₀_counit ℂ (Xs X)) _

/-! ### Weak equivalences under explicit coefficient premises -/

variable {C}

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
/-- **The completed `β` is a weak equivalence**, for a coefficient functor with Kan values
that preserves weak equivalences. -/
theorem betaC_isWeak (hK : ∀ K, SSet.KanComplex (C.obj K))
    (hW : ∀ {K L : SSet.{0}} (f : K ⟶ L), SSetW.IsWeakEquivalence f →
      SSetW.IsWeakEquivalence (C.map f)) :
    SSetW.IsWeakEquivalence (SimplicialRigidCover.betaC ℂ C X) :=
  (@holim_isWeakEquivalence' _ _ _ _ (Functor.whiskerRight (Functor.whiskerLeft (fromSkeleton _)
      (SimplicialRigidCover.singCechAug (Ω := ℂ) (Xo := X))) C)
      (fun _ => hK _) (fun _ => hK _) fun _ => hW _ (isWeak_singCechAug X _)).comp
    (@SSetW.isWeakEquivalence_of_isIso _ _ ((holim _).map (Functor.constComp _ _ C).hom)
      (Functor.map_isIso _ _))

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
