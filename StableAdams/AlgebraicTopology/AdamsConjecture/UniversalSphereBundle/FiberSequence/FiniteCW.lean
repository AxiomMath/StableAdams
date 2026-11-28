module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.HomotopyGroup
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.CWComplex.Classical.ProductOfFinite
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.HomotopyFiber
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.Topology.CWComplex.HomotopyType.WhiskerVertexModel
import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradeZero
import Std.Internal.Order.Automation
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual sphere fibre as a finite CW complex; the localized product-sphere identification

* `FinCWModel`: a space homeomorphic to a finite classical CW complex
  `C ⊆ Y` with `Y` Hausdorff (model in a chosen universe); closed under homeomorphism, one-point spaces, binary
  products (`StableAdams.FiniteCWComplexProduct.TauCetiFiniteProduct.cwComplexProd`, finiteness
  kept) and finite products `∀ i : Fin k` (`FinCWModel.pi`, the empty product included);
* `finCWModel_CS`: the compact sphere `CS (Fin (m + 1)) = (ℂ^{m+1})⁺` (stereographic `csHomeo` onto the round
  sphere and the finite `sphereCWComplex`);
* `finCWModel_sphSet`: every factor `V_t = sphSet i b` (a point if `b = false` or `i = 0`, the sphere otherwise);
* `finCWModel_FibX`: the actual fibre `∏_t V_t`, lifted to universe one;
* `isClosedHEP_of_finCWModel`, `hasPointedCWType_of_finCWModel`: the closed-point HEP and pointed CW type at every
  point;
* `Vpt`, `fibCounitPt`: the pointed product of spheres `(∏_t V_t, ∞)` and the pointed actual singular counit
  `F = |ULift Sing ∏_t V_t| → ∏_t V_t`;
* **`weq_lsHom_of_pi`** (generic): `L_S f` is a weak equivalence for any `π_*`-isomorphism `f` of simply
  connected well-pointed CW-type spaces, for every submonoid `S`;
* **`weq_localizedCounit`**: `L_S F → L_S ∏_t V_t` is a cubical weak equivalence (the space-level localized
  product-sphere identification), for every `S`.

The finite product of CW complexes (`CWFiniteProduct`, commit 4c6a21cd) and the sphere CW structure
`sphereCWComplex` are adapted from Tau Ceti.
-/

open CategoryTheory Topology Set Metric StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope
open scoped TensorProduct

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-- A space homeomorphic to a finite classical CW complex `C` in a Hausdorff space `Y : Type v`. -/
def FinCWModel (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Y : Type v) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y) (_ : Topology.CWComplex C)
    (_ : Topology.RelCWComplex.Finite C), Nonempty (X ≃ₜ C)

namespace FinCWModel

theorem of_homeomorph {X : Type u} {X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] (e : X ≃ₜ X')
    (h : FinCWModel.{_, v} X') : FinCWModel.{u, v} X := by
  obtain ⟨Y, tY, hY, C, cC, fC, ⟨f⟩⟩ := h
  exact ⟨Y, tY, hY, C, cC, fC, ⟨e.trans f⟩⟩

theorem of_unique (X : Type u) [TopologicalSpace X] [Unique X] : FinCWModel.{u, v} X :=
  ⟨PUnit.{v + 1}, inferInstance, inferInstance, univ, inferInstance, inferInstance,
    ⟨(Homeomorph.homeomorphOfUnique X PUnit.{v + 1}).trans (Homeomorph.Set.univ PUnit.{v + 1}).symm⟩⟩

theorem prod {X : Type u} {X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] (h : FinCWModel.{u, v} X)
    (h' : FinCWModel.{_, v} X') : FinCWModel.{_, v} (X × X') := by
  obtain ⟨Y, tY, hY, C, cC, fC, ⟨f⟩⟩ := h
  obtain ⟨Y', tY', hY', C', cC', fC', ⟨f'⟩⟩ := h'
  exact ⟨Y × Y', inferInstance, inferInstance, C ×ˢ C', StableAdams.FiniteCWComplexProduct.TauCetiFiniteProduct.cwComplexProd,
    StableAdams.FiniteCWComplexProduct.TauCetiFiniteProduct.finite_cwComplexProd,
    ⟨(f.prodCongr f').trans (Homeomorph.Set.prod C C').symm⟩⟩

/-- `∀ i : Fin (k + 1), Z i ≃ₜ Z 0 × ∀ i, Z i.succ`. -/
def piFinSuccHomeo {k : ℕ} (Z : Fin (k + 1) → Type*) [∀ i, TopologicalSpace (Z i)] :
    (∀ i, Z i) ≃ₜ Z 0 × ∀ i : Fin k, Z i.succ where
  toFun x := (x 0, fun i : Fin k => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by simp
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i : Fin k => continuous_apply i.succ)
  continuous_invFun := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j : Fin k => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd

/-- **Finite products** of finite CW models (the empty product included). -/
theorem pi (k : ℕ) : ∀ (Z : Fin k → Type u) [∀ i, TopologicalSpace (Z i)], (∀ i, FinCWModel.{u, v} (Z i)) →
    FinCWModel.{u, v} (∀ i, Z i) := by
  induction k with
  | zero => intro Z _ _; exact of_unique _
  | succ k ih =>
    intro Z _ h
    exact of_homeomorph (piFinSuccHomeo Z) (prod (h 0) (ih _ fun i => h i.succ))

end FinCWModel

/-- **The compact sphere `(ℂ^{m+1})⁺` is a finite CW complex** up to homeomorphism. -/
theorem finCWModel_CS (m : ℕ) : FinCWModel.{0, v} (CS (Fin (m + 1))) := by
  have h : Fintype.card (ULift.{v} (Fin (2 * (m + 1) + 1))) = 2 * (m + 1) + 1 := by simp
  have hT : T2Space (EuclideanSpace ℝ (ULift.{v} (Fin (2 * (m + 1) + 1)))) := inferInstance
  exact ⟨EuclideanSpace ℝ (ULift.{v} (Fin (2 * (m + 1) + 1))), inferInstance, hT, sphere 0 1,
    TauCeti.sphereCWComplex h, TauCeti.finite_sphereCWComplex h,
    ⟨(csHomeo (Fin (m + 1))).trans (TauCeti.sphereHomeomorphOfFinrankEq (by simp))⟩⟩

/-- Every factor `V = sphSet i b` (a point, or the sphere `𝕊^i` for `b` and `i > 0`). -/
theorem finCWModel_sphSet (i : ℕ) (b : Bool) : FinCWModel.{0, v} (sphSet i b) := by
  cases b with
  | false =>
    have : Unique (sphSet i false) := by
      change Unique ({sphBase i} : Set (SphT i)); infer_instance
    exact FinCWModel.of_unique _
  | true =>
    refine FinCWModel.of_homeomorph (Homeomorph.Set.univ (SphT i)) ?_
    cases i with
    | zero => exact FinCWModel.of_unique (SphT 0)
    | succ m => exact finCWModel_CS m

variable (n : ℕ) (I : Fin n → ℕ) (S : Finset (Fin n))

/-- **The actual fibre `∏_t V_t` (universe one) is a finite CW complex** up to homeomorphism. -/
theorem finCWModel_FibX : FinCWModel.{1, 1} (ULift.{1} (FibX n I S)) :=
  FinCWModel.of_homeomorph Homeomorph.ulift
    (FinCWModel.pi n (fun t => (rigidFam n I S).X t) fun _ => finCWModel_sphSet _ _)

section Pointed

variable {X : Type u} [TopologicalSpace X]

theorem isClosedHEP_of_finCWModel (h : FinCWModel.{u, u} X) (x₀ : X) : IsClosedHEP.{u} ({x₀} : Set X) := by
  obtain ⟨Y, tY, hY, C, cC, fC, ⟨e⟩⟩ := h
  let _ : Topology.CWComplex (univ : Set C) := StableAdams.ArithmeticFractureSquare.CWHEP.Whisker.subtypeCW C
  refine StableAdams.ArithmeticFractureSquare.CWHEP.isClosedHEP_of_homeomorph e.symm (T := {e x₀}) ?_
    (StableAdams.ArithmeticFractureSquare.CWCat.isClosedHEP_singleton_univ (e x₀))
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem hasPointedCWType_of_finCWModel (h : FinCWModel.{u, u} X) (x₀ : X) : HasPointedCWType X x₀ := by
  obtain ⟨Y, tY, hY, C, cC, fC, ⟨e⟩⟩ := h
  exact StableAdams.ArithmeticFractureSquare.CWCat.hasPointedCWType_of_homeomorph
    (StableAdams.ArithmeticFractureSquare.CWCat.hasPointedCWType_of_cw (StableAdams.ArithmeticFractureSquare.CWHEP.Whisker.subtypeCW C) (e x₀)) e.symm
    (e.symm_apply_apply x₀)

end Pointed

/-- The pointed product of spheres `(∏_t V_t, ∞)` (universe one). -/
abbrev Vpt : PtSp.{1} := ⟨ULift.{1} (FibX n I S), ULift.up (bpt n I S)⟩

/-- **The pointed actual singular counit** `F = |ULift Sing ∏_t V_t| → ∏_t V_t`. -/
def fibCounitPt : PtHom (Fpt n I S) (Vpt n I S) :=
  ⟨((Homeomorph.ulift.{1, 0} (X := FibX n I S)).symm : C(FibX n I S, ULift.{1} (FibX n I S))).comp
      (fibCounit n I S),
    congrArg ULift.up (fibCounit_base n I S)⟩

theorem weq_fibCounitPt : IsCubicalWeakEquivalence (fibCounitPt n I S).toFun :=
  (isCubicalWeakEquivalence_homeomorph (Homeomorph.ulift.{1, 0} (X := FibX n I S)).symm).comp (isCubicalWeakEquivalence_fibCounit n I S)

instance sc_Vpt : SimplyConnectedSpace (Vpt n I S).carrier := by
  have := sc_FibX n I S
  exact (Homeomorph.ulift.{1, 0} (X := FibX n I S)).toHomotopyEquiv.simplyConnectedSpace

theorem isClosedHEP_Vpt : IsClosedHEP.{1} ({(Vpt n I S).base} : Set (Vpt n I S).carrier) :=
  isClosedHEP_of_finCWModel (finCWModel_FibX n I S) _

theorem hasPointedCWType_Vpt : HasPointedCWType (Vpt n I S).carrier (Vpt n I S).base :=
  hasPointedCWType_of_finCWModel (finCWModel_FibX n I S) _

theorem isClosedHEP_Fpt : IsClosedHEP.{1} ({(Fpt n I S).base} : Set (Fpt n I S).carrier) :=
  StableAdams.ArithmeticFractureSquare.ModP.isClosedHEP_real _ _

theorem hasPointedCWType_Fpt : HasPointedCWType (Fpt n I S).carrier (Fpt n I S).base :=
  StableAdams.ArithmeticFractureSquare.ModP.hasPointedCWType_real _ _

/-- **`L_S` of a `π_*`-isomorphism** of simply connected well-pointed CW-type spaces is a weak equivalence, for
every submonoid `S`. -/
theorem weq_lsHom_of_pi (L : Submonoid ℤ) {A B : PtSp.{u}} [SimplyConnectedSpace A.carrier]
    [SimplyConnectedSpace B.carrier]
    (hA : IsClosedHEP.{u} ({A.base} : Set A.carrier)) (hAc : HasPointedCWType A.carrier A.base)
    (hB : IsClosedHEP.{u} ({B.base} : Set B.carrier)) (hBc : HasPointedCWType B.carrier B.base)
    (f : PtHom A B) (h : ∀ k, Function.Bijective (piMap f k)) :
    IsCubicalWeakEquivalence (lsHom.{u} L f).toFun := by
  have : SimplyConnectedSpace (lsPt.{u} L A).carrier :=
    (StableAdams.ArithmeticFractureSquare.NilpotentLocalization.localization_values L A hA hAc).1
  have : SimplyConnectedSpace (lsPt.{u} L B).carrier :=
    (StableAdams.ArithmeticFractureSquare.NilpotentLocalization.localization_values L B hB hBc).1
  refine StableAdams.ArithmeticFractureSquare.ModP.weq_of_piMap (lsHom.{u} L f) fun k => ?_
  change Function.Bijective (lsPi (S := L) f k)
  have hA' := bijective_theta.{u} (S := L) A hA hAc k
  have hB' := bijective_theta.{u} (S := L) B hB hBc k
  have hT : Function.Bijective (tensorPi (S := L) f k) := by
    let e := LinearEquiv.ofBijective (piMap f k) (h k)
    exact (e.lTensor (StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R L)).bijective
  have hc := congrArg DFunLike.coe (theta_natural (S := L) f k)
  have hcomp : Function.Bijective ((lsPi (S := L) f k) ∘ (theta.{u} L A k)) := by
    change Function.Bijective ((lsPi (S := L) f k).comp (theta.{u} L A k))
    rw [hc]
    exact hB'.comp hT
  exact (Function.Bijective.of_comp_iff _ hA').1 hcomp

/-- **The space-level localized product-sphere identification**: `L_S F → L_S ∏_t V_t`, `L_S` of the actual
singular counit, is a cubical weak equivalence, for every submonoid `S` (all zero-rank factors and the empty
product included). -/
theorem weq_localizedCounit (L : Submonoid ℤ) :
    IsCubicalWeakEquivalence (lsHom.{1} L (fibCounitPt n I S)).toFun := by
  have := sc_Fpt n I S
  exact weq_lsHom_of_pi L (isClosedHEP_Fpt n I S) (hasPointedCWType_Fpt n I S) (isClosedHEP_Vpt n I S)
    (hasPointedCWType_Vpt n I S) _ (StableAdams.ArithmeticFractureSquare.ModP.piMap_bijective_of_weq _ (weq_fibCounitPt n I S))

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
