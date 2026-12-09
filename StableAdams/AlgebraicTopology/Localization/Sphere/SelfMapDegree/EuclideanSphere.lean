module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SelfMapDegree.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.IdentityGenerator
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import all Mathlib.Algebra.RingQuot
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.RingTheory.OreLocalization.Basic
import all TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.Topology.CWComplex.HomotopyType.WhiskerVertexModel
public import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.BasepointReflection
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.Topology.CWComplex.HomotopyExtension.Point
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.Homotopy.HomotopyGroup.Sphere.SimplyConnected
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Euclidean sphere `S^d` as a pointed simply connected CW space in universe `u`

Facts about the source sphere, used for the degree of homotopy classes of self-maps of its
localization:

* the model `USphere d`, the unit sphere of `EuclideanSpace ℝ (ULift (Fin (d + 1)))` (so that it
  lives in an arbitrary universe `u`), pointed at the image `uBase d` of the north pole
  under the isometric homeomorphism `uHomeo d : Sphere d ≃ₜ USphere d`; `spherePt d : PtSp.{u}`;
* the CW structure (Tau Ceti `sphereCWComplex`) on the
  whole carrier, hence well-pointedness and pointed Hausdorff CW type;
* simple connectivity (`d ≥ 2`), from path-connectedness and the vanishing of `π₁`
  (`sphere_homotopyGroup_subsingleton_below`);
* the tautological class `uClass k ∈ π_d(S^d)` (`d = k + 2`),
  the transported identity class, with an additive `θ : π_d(S^d) ≃+ ℤ`, `θ(uClass) = 1`;
* for every pointed `Z` (any universe), `[S^d, Z]_* → π_d(Z)`,
  `[a] ↦ a_*(uClass)`, is a bijection (`evalClass`, `bijective_evalClass`).
-/

open StableAdams.SphereKTheory.EuclideanUnitSphere StableAdams.NorthPoleCubeCollapse StableAdams.SphereGenLoopComparison
open StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree

/-! ### The model -/

/-- The index type `Fin (d + 1)` lifted to universe `u`. -/
abbrev UIdx (d : ℕ) : Type u := ULift.{u} (Fin (d + 1))

/-- The Euclidean unit sphere `S^d ⊂ ℝ^{d+1}`, with coordinates indexed in universe `u`. -/
abbrev USphere (d : ℕ) : Type u := Metric.sphere (0 : EuclideanSpace ℝ (UIdx.{u} d)) 1

/-- The coordinate relabelling isometry `ℝ^{Fin (d+1)} ≅ ℝ^{ULift (Fin (d+1))}`. -/
def uIso (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (UIdx.{u} d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm

/-- The induced homeomorphism of unit spheres. -/
def uHomeo (d : ℕ) : Sphere d ≃ₜ USphere.{u} d :=
  StableAdams.ArithmeticFractureSquare.PontryaginThomDegree.SpherePi.unitSphereHomeomorphOfLinearIsometryEquiv (uIso.{u} d)

/-- The basepoint: the image of the north pole. -/
def uBase (d : ℕ) : USphere.{u} d := uHomeo.{u} d (sphereNorthPole d)

/-- `S^d` as a pointed space of universe `u`. -/
abbrev spherePt (d : ℕ) : SphereDegree.PtSp.{u} := ⟨USphere.{u} d, uBase.{u} d⟩

/-! ### CW structure -/

theorem card_uIdx (d : ℕ) : Fintype.card (UIdx.{u} d) = d + 1 := by
  simp [UIdx]

/-- The CW structure of `S^d` on the subset `sphere 0 1` (Tau Ceti). -/
instance cwSphere (d : ℕ) :
    Topology.CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (UIdx.{u} d)) 1) :=
  TauCeti.sphereCWComplex (card_uIdx.{u} d)

/-- The CW structure on the whole carrier of `USphere d`. -/
instance cwUSphere (d : ℕ) : Topology.CWComplex (Set.univ : Set (USphere.{u} d)) :=
  StableAdams.ArithmeticFractureSquare.CWHEP.Whisker.subtypeCW _

/-- **Well-pointedness** of `S^d`. -/
theorem isClosedHEP_base (d : ℕ) :
    NDR.IsClosedHEP.{w} ({(spherePt.{u} d).base} : Set (spherePt.{u} d).carrier) :=
  StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_singleton_cw (uBase.{u} d)

/-- **Pointed Hausdorff CW type** of `S^d`. -/
theorem hasPointedCWType_base (d : ℕ) :
    Telescope.HasPointedCWType (spherePt.{u} d).carrier (spherePt.{u} d).base :=
  StableAdams.ArithmeticFractureSquare.CWCat.hasPointedCWType_of_cw (cwUSphere.{u} d) (uBase.{u} d)

/-! ### Simple connectivity -/

instance simplyConnectedSpace_uSphere (k : ℕ) : SimplyConnectedSpace (USphere.{u} (k + 2)) := by
  have := simplyConnectedSpace_sphere k
  exact (uHomeo.{u} (k + 2)).symm.toHomotopyEquiv.simplyConnectedSpace

instance simplyConnectedSpace_spherePt (k : ℕ) :
    SimplyConnectedSpace (spherePt.{u} (k + 2)).carrier :=
  simplyConnectedSpace_uSphere.{u} k

/-! ### The tautological class and the integral coordinate -/

/-- The tautological class `u ∈ π_d(S^d)`, `d = k + 2`: the identity class of the sphere,
transported along `uHomeo`. -/
def uClass (k : ℕ) : π_ (k + 2) (USphere.{u} (k + 2)) (uBase.{u} (k + 2)) :=
  HomotopyGroup.map (uHomeo.{u} (k + 2) : C(Sphere (k + 2), USphere.{u} (k + 2))) rfl
    (Serre.identityClass (k + 1))

/-- The homeomorphism-induced isomorphism `π_d(S^d_{acc}) ≃* π_d(USphere)`. -/
@[no_expose] def uPiEquiv (k : ℕ) :
    π_ (k + 2) (Sphere (k + 2)) (sphereNorthPole (k + 2)) ≃*
      π_ (k + 2) (USphere.{u} (k + 2)) (uBase.{u} (k + 2)) where
  toFun := HomotopyGroup.map (uHomeo.{u} (k + 2) : C(Sphere (k + 2), USphere.{u} (k + 2))) rfl
  invFun := HomotopyGroup.map ((uHomeo.{u} (k + 2)).symm : C(USphere.{u} (k + 2), Sphere (k + 2)))
    ((uHomeo.{u} (k + 2)).symm_apply_apply _)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h p =>
      exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => (uHomeo.{u} (k + 2)).symm_apply_apply _)
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h p =>
      exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => (uHomeo.{u} (k + 2)).apply_symm_apply _)
  map_mul' a b := HomotopyGroup.map_mul _ _ a b

theorem uPiEquiv_identityClass (k : ℕ) :
    uPiEquiv.{u} k (Serre.identityClass (k + 1)) = uClass.{u} k := (rfl)

/-- An additive isomorphism
`θ : π_d(S^d) ≃+ ℤ` with `θ(u) = 1`. -/
theorem exists_addEquiv_int_uClass (k : ℕ) :
    ∃ θ : Additive (π_ (k + 2) (USphere.{u} (k + 2)) (uBase.{u} (k + 2))) ≃+ ℤ,
      θ (Additive.ofMul (uClass.{u} k)) = 1 := by
  obtain ⟨θ, hθ⟩ := Serre.exists_addEquiv_int_identityClass_two_le k
  refine ⟨(MulEquiv.toAdditive (uPiEquiv.{u} k)).symm.trans θ, ?_⟩
  rw [AddEquiv.trans_apply, ← uPiEquiv_identityClass]
  change θ ((MulEquiv.toAdditive (uPiEquiv.{u} k)).symm
    (MulEquiv.toAdditive (uPiEquiv.{u} k) (Additive.ofMul (Serre.identityClass (k + 1))))) = 1
  rw [AddEquiv.symm_apply_apply, hθ]

/-! ### Spherical–cubical representability -/


variable {Z : Type w} [TopologicalSpace Z]

/-- `[S^d, Z]_* → π_d(Z)`, `[a] ↦ a_*(u)` (`d = k + 2`). -/
def evalClass (k : ℕ) (z₀ : Z) :
    PtHomotopyClasses (uBase.{u} (k + 2)) z₀ → π_ (k + 2) Z z₀ :=
  evalAt (uClass.{u} k) z₀

theorem evalClass_mk (k : ℕ) (z₀ : Z) (a : PtMapSet (uBase.{u} (k + 2)) z₀) :
    evalClass.{u} k z₀ ⟦a⟧ = HomotopyGroup.map a.1 a.2 (uClass.{u} k) := rfl

/-- `a_*(u)` is the class of the cubical loop of `a ∘ uHomeo` under the comparison. -/
theorem evalClass_mk_eq (k : ℕ) (z₀ : Z) (a : PtMapSet (uBase.{u} (k + 2)) z₀) :
    evalClass.{u} k z₀ ⟦a⟧ = (comparison (k + 1) z₀).classEquiv
      ⟦(⟨a.1.comp (uHomeo.{u} (k + 2) : C(Sphere (k + 2), USphere.{u} (k + 2))), a.2⟩ :
        BasedSphereMap (k + 2) Z z₀)⟧ := (rfl)

/-- For the tautological class `u`, `[S^d, Z]_* → π_d(Z)`,
`[a] ↦ a_*(u)`, is a bijection. -/
theorem bijective_evalClass (k : ℕ) (z₀ : Z) : Function.Bijective (evalClass.{u} k z₀) := by
  set h := uHomeo.{u} (k + 2)
  set c := (comparison (k + 1) z₀).classEquiv
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    rw [evalClass_mk_eq, evalClass_mk_eq] at hab
    have h1 := Quotient.exact (c.injective hab)
    change (a.1.comp (h : C(Sphere (k + 2), USphere.{u} (k + 2)))).HomotopicRel
      (b.1.comp (h : C(Sphere (k + 2), USphere.{u} (k + 2)))) {sphereNorthPole (k + 2)} at h1
    have h2 := homotopicRel_precomp h1 (h.symm : C(USphere.{u} (k + 2), Sphere (k + 2)))
      (x₀ := uBase.{u} (k + 2)) (h.symm_apply_apply _)
    have e1 : ∀ f : C(USphere.{u} (k + 2), Z),
        (f.comp (h : C(Sphere (k + 2), USphere.{u} (k + 2)))).comp
          (h.symm : C(USphere.{u} (k + 2), Sphere (k + 2))) = f := fun f =>
      ContinuousMap.ext fun x => congrArg f (h.apply_symm_apply x)
    rw [e1, e1] at h2
    exact Quotient.sound h2
  · intro z
    obtain ⟨q, rfl⟩ := c.surjective z
    induction q using Quotient.inductionOn with | h b => ?_
    refine ⟨⟦⟨b.1.comp (h.symm : C(USphere.{u} (k + 2), Sphere (k + 2))), ?_⟩⟧, ?_⟩
    · change b.1 (h.symm (h (sphereNorthPole (k + 2)))) = z₀
      rw [h.symm_apply_apply, b.2]
    · rw [evalClass_mk_eq]
      exact congrArg (fun q => c ⟦q⟧)
        (Subtype.ext (ContinuousMap.ext fun x => congrArg b.1 (h.symm_apply_apply x)))

end StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree
