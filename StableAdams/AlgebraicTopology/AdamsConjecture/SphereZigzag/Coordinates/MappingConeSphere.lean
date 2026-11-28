module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.Topology.Sphere.PuncturedMappingCone
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Sphere.HomologySimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized `(𝒟, GL)` coordinate spaces are Euclidean mapping cones

* `mconeCongr`: mapping cones of homeomorphic maps are homeomorphic;
* `smashOneHomeo`: the one-factor smash `⋀_{Fin 1} M` of a compactly generated pointed space is `M`;
* `punctMCHomeo`: `M(ℂ^k ∖ 0 ↪ ℂ^k)` (sup-normed `Fin k → ℂ`, the actual `punctIncl k`) is homeomorphic to
  `MC (EuclideanSpace ℂ (Fin k))`;
* **`xrDGLHomeo`**: the actual realized coordinate `dglBlock.Xr (m + 1) = Q_k(anSO 𝒟^{m+1})` is
  homeomorphic to `MC (EuclideanSpace ℂ (Fin (m + 1)))`, where the Euclidean space has real
  dimension `2(m + 1)` (`finrank_euc`);
* **`simplyConnected_xrDGL`**: for every `k`, `dglBlock.Xr k` is simply connected (rank zero: the
  point, `unique_xr0`).
-/

noncomputable section

open scoped unitInterval
open CategoryTheory Simplicial Topology StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

section Congr

universe u

variable {U A U' A' : Type u} [TopologicalSpace U] [TopologicalSpace A] [TopologicalSpace U']
  [TopologicalSpace A'] {f : C(U, A)} {f' : C(U', A')}

/-- The representative map of a pair of maps. -/
def repMap (gU : U → U') (gA : A → A') : Unit ⊕ A ⊕ (U × I) → Unit ⊕ A' ⊕ (U' × I) :=
  Sum.map id (Sum.map gA (Prod.map gU (id : I → I)))

theorem continuous_repMap {gU : U → U'} {gA : A → A'} (hU : Continuous gU) (hA : Continuous gA) :
    Continuous (repMap gU gA) :=
  Continuous.sumMap (continuous_id (X := Unit)) (Continuous.sumMap hA (hU.prodMap (continuous_id (X := I))))

/-- The induced map of mapping cones. -/
def mcMap' (gU : C(U, U')) (gA : C(A, A')) (h : ∀ u, gA (f u) = f' (gU u)) : C(MCone f, MCone f') where
  toFun := Quot.lift (fun p => (mcMk (f := f') (repMap gU gA p))) fun a b r => by
    cases r with
    | zero x => exact mcU_zero (gU x)
    | one x =>
      change (mcU (gU x) 1 : MCone f') = mcA (gA (f x))
      rw [mcU_one, h]
  continuous_toFun := continuous_quot_lift _ ((mcMk (f := f')).continuous.comp
    (continuous_repMap gU.continuous gA.continuous))

/-- **Mapping cones of homeomorphic maps are homeomorphic.** -/
def mconeCongr (eU : U ≃ₜ U') (eA : A ≃ₜ A') (h : ∀ u, eA (f u) = f' (eU u)) : MCone f ≃ₜ MCone f' where
  toFun := mcMap' eU eA h
  invFun := mcMap' eU.symm eA.symm fun u' => by
    apply eA.injective
    show eA (eA.symm (f' u')) = eA (f (eU.symm u'))
    rw [eA.apply_symm_apply, h, eU.apply_symm_apply]
  left_inv x := by
    induction x using Quot.ind with
    | mk p =>
      rcases p with _ | a | ⟨u, t⟩
      · rfl
      · exact congrArg (fun z => (Quot.mk (MRel f) (Sum.inr (Sum.inl z)) : MCone f)) (eA.symm_apply_apply a)
      · exact congrArg (fun z => (Quot.mk (MRel f) (Sum.inr (Sum.inr (z, t))) : MCone f)) (eU.symm_apply_apply u)
  right_inv x := by
    induction x using Quot.ind with
    | mk p =>
      rcases p with _ | a | ⟨u, t⟩
      · rfl
      · exact congrArg (fun z => (Quot.mk (MRel f') (Sum.inr (Sum.inl z)) : MCone f')) (eA.apply_symm_apply a)
      · exact congrArg (fun z => (Quot.mk (MRel f') (Sum.inr (Sum.inr (z, t))) : MCone f')) (eU.apply_symm_apply u)
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

end Congr

section Smash

variable {M : Type} [TopologicalSpace M] [IsGeneratedBy tests.{0} M] (b : M)

instance isGeneratedBy_fin1 : IsGeneratedBy tests.{0} (Fin 1 → M) :=
  (Homeomorph.funUnique (Fin 1) M).symm.isQuotientMap.isGeneratedBy

/-- **The one-factor smash is the factor.** -/
def smashOneHomeo : StableAdams.SimplicialSpaceRealization.KSmash (fun _ : Fin 1 => M) (fun _ => b) ≃ₜ M where
  toFun := Quot.lift (fun p => WithGeneratedByTopology.equiv p 0) fun p q h => by
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
    rw [Subsingleton.elim i 0] at hi
    rw [Subsingleton.elim j 0] at hj
    rw [hi, hj]
  invFun x := smashOf fun _ => x
  left_inv s := by
    obtain ⟨y, rfl⟩ := smashOf_surjective s
    change smashOf (fun _ => y 0) = smashOf y
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
  right_inv x := rfl
  continuous_toFun := continuous_quot_lift _
    ((continuous_apply 0).comp WithGeneratedByTopology.continuous_equiv)
  continuous_invFun := smashMk.continuous.comp
    ((IsGeneratedBy.homeomorph (X := tests.{0}) (Y := Fin 1 → M)).symm.continuous.comp
      (continuous_pi fun _ => continuous_id))

end Smash

section Punct

variable (k : ℕ)

/-- `ℂ^k ∖ 0` (sup norm) `≃ₜ EuclideanSpace ℂ (Fin k) ∖ 0`. -/
def punctHomeo : Upunct k ≃ₜ PU (EuclideanSpace ℂ (Fin k)) :=
  (EuclideanSpace.equiv (Fin k) ℂ).toHomeomorph.symm.subtype fun x => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (EuclideanSpace.equiv (Fin k) ℂ).symm.toLinearEquiv.map_ne_zero_iff.symm

/-- `M(ℂ^k ∖ 0 ↪ ℂ^k) ≃ₜ MC (EuclideanSpace ℂ (Fin k))`. -/
def punctMCHomeo : MCone (punctIncl k) ≃ₜ MC (EuclideanSpace ℂ (Fin k)) :=
  mconeCongr (punctHomeo k) (EuclideanSpace.equiv (Fin k) ℂ).toHomeomorph.symm fun _ => rfl

end Punct

/-! ### The realized coordinates -/

/-- **The realized coordinate `𝒟^{m+1}` is the Euclidean mapping cone.** -/
def xrDGLHomeo (m : ℕ) : dglBlock.Xr (m + 1) ≃ₜ MC (EuclideanSpace ℂ (Fin (m + 1))) :=
  (dglBlock.toMSmash (m + 1)).trans ((smashOneHomeo (mcBase : MCone (punctIncl (m + 1)))).trans
    (punctMCHomeo (m + 1)))

theorem finrank_euc (m : ℕ) : Module.finrank ℝ (EuclideanSpace ℂ (Fin (m + 1))) = 2 * (m + 1) := by
  rw [finrank_real_of_complex, finrank_euclideanSpace, Fintype.card_fin]

theorem finite_sing_of_unique (X : Type) [TopologicalSpace X] [Unique X] (q : ℕ) :
    Finite ((TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌) := by
  have : Subsingleton ((TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌) :=
    ⟨fun a b => ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩
  exact Finite.of_subsingleton

instance unique_xr0 : Unique (dglBlock.Xr 0) :=
  @uniqueOfSubsingleton _ dglBlock.subsingleton_Xr_zero (dglBlock.ptR 0)

/-- **Every realized `𝒟`-coordinate is simply connected.** -/
theorem simplyConnected_xrDGL (k : ℕ) : SimplyConnectedSpace (dglBlock.Xr k) := by
  rcases k with _ | m
  · infer_instance
  · have : SimplyConnectedSpace (MC (EuclideanSpace ℂ (Fin (m + 1)))) :=
      simplyConnected_MC (by rw [finrank_euc]; omega)
    exact (xrDGLHomeo m).toHomotopyEquiv.simplyConnectedSpace

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
