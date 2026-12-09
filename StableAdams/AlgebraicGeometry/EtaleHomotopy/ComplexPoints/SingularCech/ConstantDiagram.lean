module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.CanonicalTerminal
public import Aesop.BuiltinRules
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.SpecContractible
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.CechZigzagEquivalence
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.SingularRealizationEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.SingularDiagonalEquivalence
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.ModelWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Change of index for constant diagrams on the actual rigid-cover skeleton

* `canonical` (the connected-component simplicial rigid cover) is **terminal** in
  `SimplicialRigidCover Ω X`: `toCanonical`, via `homOverCanonical`;
* on the actual skeleton `PS Ω X` this gives a terminal object `tPS`, thinness, and the right adjoint
  `cPS : OnePt ⥤ PS Ω X` of `starPS : PS Ω X ⥤ OnePt` (`OnePt` the one-object index with homs in `Type`);
* `holimRestrict_starPS_weq`: restriction along `starPS` is a weak equivalence
  (`holimRestrict_isWeakEquivalence_unconditional`);
* `holimRestrict_pullS_const_weq`: **restriction of a constant diagram along the actual `pullS φ` is a
  weak equivalence**, by `holimRestrict_comp` and two-out-of-three — no general coinitiality of `pullS`;
* `hRes_zNerve`: the case of `pullS (fgt (zNerve J S))` and the constant diagram on the diagonal
  singular object of `nEN J S`, with coefficients `C`;
* `etZ_weq_of_inputs'`: the rigid `z`-equivalence for every `n`, `J`, `S` from the coefficient
  properties of `C`, a geometric point, and the holim-level comparisons `α`, `β` for the two actual
  nerves at nonzero grades.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomotopicalAlgebra Opposite

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open StableAdams.EtaleHomotopyType HoLim

/-- The one-object index category, objects in `Type 1`, morphisms in `Type`. -/
def OnePt : Type 1 := PUnit.{2}

instance : Category.{0} OnePt where
  Hom _ _ := PUnit.{1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

instance : Quiver.IsThin OnePt := fun _ _ => inferInstanceAs (Subsingleton PUnit.{1})

/-- The object of `OnePt`. -/
def onePt : OnePt := PUnit.unit

variable {Ω : Type} [Field Ω]

section terminal

variable {X : SimplicialObject Scheme.{0}} [∀ n, IsLocallyNoetherian (X.obj (op n))]

/-- **Every simplicial rigid cover maps to the canonical one.** -/
noncomputable def toCanonical (S : StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω X) :
    S ⟶ StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.canonical :=
  ⟨fun n => StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.toHom (homOverCanonical (𝟙 _) (S.cover n))⟩

instance : Quiver.IsThin (PS Ω X) := fun _ _ =>
  ⟨fun _ _ => (fromSkeleton _).map_injective (Subsingleton.elim _ _)⟩

/-- The terminal object of the actual skeleton. -/
noncomputable def tPS : PS Ω X := toSkeleton StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover.canonical

/-- The map to the terminal object. -/
noncomputable def toTPS (a : PS Ω X) : a ⟶ tPS :=
  (fromSkeleton _).preimage (toCanonical _ ≫ (fromSkeletonToSkeletonIso _).inv)

/-- The unique functor to the one-object index. -/
noncomputable abbrev starPS : PS Ω X ⥤ OnePt := (Functor.const _).obj onePt

/-- Its right adjoint, the terminal object. -/
noncomputable abbrev cPS : OnePt ⥤ PS Ω X := (Functor.const _).obj tPS

/-- **Restriction along `starPS` is a weak equivalence.** -/
theorem holimRestrict_starPS_weq (H : OnePt ⥤ SSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (holimRestrict (starPS (Ω := Ω) (X := X)) H) :=
  holimRestrict_isWeakEquivalence_unconditional starPS cPS
    { app := fun a => toTPS a, naturality := fun _ _ _ => Subsingleton.elim _ _ }
    { app := fun _ => (PUnit.unit : PUnit.{1}), naturality := fun _ _ _ => Subsingleton.elim (α := PUnit.{1}) _ _ } H

end terminal

/-- **Restriction of a constant diagram along the actual `pullS φ` is a weak equivalence.** -/
theorem holimRestrict_pullS_const_weq {Y X : SimplicialObject Scheme.{0}} [∀ n, IsLocallyNoetherian (Y.obj (op n))]
    [∀ n, IsLocallyNoetherian (X.obj (op n))] (φ : Y ⟶ X) (H : OnePt ⥤ SSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (holimRestrict (pullS (Ω := Ω) φ) (starPS (Ω := Ω) (X := Y) ⋙ H)) := by
  have e : pullS (Ω := Ω) φ ⋙ starPS (Ω := Ω) (X := Y) = starPS (Ω := Ω) (X := X) :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)
  have hc := holimRestrict_comp (starPS (Ω := Ω) (X := Y)) (pullS (Ω := Ω) φ) H
  have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (holimRestrict (pullS (Ω := Ω) φ ⋙ starPS (Ω := Ω) (X := Y)) H) := by
    rw [e]; exact holimRestrict_starPS_weq H
  rw [hc] at h1
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (holimRestrict_starPS_weq H) h1

open StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover GradedPermCat

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

instance noethSN_op (m : SimplexCategory) :
    IsLocallyNoetherian ((nSN J S ⋙ Over.forget SpecC).obj (Opposite.op m)) :=
  EtDom.isLocallyNoetherian (toDom.obj (rigL fixedSN goodFactors_SN J S)) (Opposite.op m)

variable (Ω) (C : SSet.{0} ⥤ SSet.{0})

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **Restriction along `pullS (fgt (zNerve J S))` is a weak equivalence** on the constant diagram
of the diagonal singular object of `nEN J S`, with coefficients `C`. -/
theorem hRes_zNerve :
    WeakEquivalence (holimRestrict (pullS (Ω := Ω) (fgt (zNerve J S)))
      ((fromSkeleton _ ⋙ (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj (nEN J S))) ⋙ C)) :=
  (kq_weakEquivalence_iff _).2
    (holimRestrict_pullS_const_weq (Ω := Ω) (fgt (zNerve J S))
      ((Functor.const OnePt).obj ((singBisimp ⋙ bisimplicialDiag).obj (nEN J S)) ⋙ C))

/-- **The rigid `z`-equivalence for every `n, J, S`** from the external inputs only: the coefficient
properties of `C`, a geometric point, and the holim-level analytic–étale comparisons `α`, `β` for the
two actual nerves at nonzero grades. The properness and change-of-index inputs are `singZ_weq'`
and `hRes_zNerve`. -/
theorem etZ_weq_of_inputs' (hC : CoefficientProps C) (hpt : Nonempty (ℂ →+* Ω))
    (hFα : ∀ (n : ℕ) (J : Fin n → ℕ) (S : Finset (Fin n)), isZ J = false →
      WeakEquivalence (alphaC Ω C (nEN J S)) ∧ WeakEquivalence (alphaC Ω C (nSN J S)))
    (hFβ : ∀ (n : ℕ) (J : Fin n → ℕ) (S : Finset (Fin n)), isZ J = false →
      WeakEquivalence (betaRaw (Ω := Ω) C (nEN J S)) ∧ WeakEquivalence (betaRaw (Ω := Ω) C (nSN J S))) :
    ∀ (n : ℕ) (J : Fin n → ℕ) (S : Finset (Fin n)),
      WeakEquivalence ((etE0L Ω C).map (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S)) := by
  have := hC.kan
  refine etZ_weq_all_of_comparison Ω C fun n J hJ S => ?_
  have hsing := singZ_weq' J S
  have hT : WeakEquivalence (singTargetMap (Ω := Ω) (zNerve J S) C) := by
    have h1 : ∀ a, SSet.KanComplex ((pullS (Ω := Ω) (fgt (zNerve J S)) ⋙ (fromSkeleton _ ⋙
        (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj (nEN J S))) ⋙ C).obj a) := fun _ => hC.kan _
    have h2 : ∀ a, SSet.KanComplex (((fromSkeleton (StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover Ω (nSN J S ⋙ Over.forget SpecC)) ⋙
        (Functor.const _).obj ((singBisimp ⋙ bisimplicialDiag).obj (nSN J S))) ⋙ C).obj a) := fun _ => hC.kan _
    have hmap : WeakEquivalence ((holim _).map (singTargetNat (Ω := Ω) (zNerve J S) C)) :=
      holim_weakEquivalence _ fun _ => (kq_weakEquivalence_iff _).2 (hC.weq _ hsing)
    have := hRes_zNerve (Ω := Ω) (C := C) J S
    rw [singTargetMap]
    infer_instance
  exact ⟨(hFα n J S hJ).1, (hFα n J S hJ).2, (hFβ n J S hJ).1, (hFβ n J S hJ).2, hT, mapK_weq Ω C hC hpt _⟩

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
