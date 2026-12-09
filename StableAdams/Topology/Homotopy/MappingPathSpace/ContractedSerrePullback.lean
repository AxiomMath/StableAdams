module

public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison

@[expose] public section

/-!
# The contraction map to the homotopy fiber

Let `π : E → B` be a Serre fibration (cube tests, `IsSerreFibration`) and `c : E × I → E` a
contraction from the identity to `e₀` (`SerreContraction`). Put `b₀ = π e₀`. For every continuous
`f : X → B` the map
`κ_f : X ×_B E → F_f = P(f; b₀) = {(x, γ) : γ 0 = f x, γ 1 = b₀}`, `(x, u) ↦ (x, t ↦ π (c (u, t)))`
(`contractedPathFiberMap`), with `F_f` the subspace of `X × C(I, B)` (compact-open topology) used
throughout the library (`StableAdams.ArithmeticFractureSquare.PathModels.pathFiber`), is a cubical weak homotopy
equivalence (`isCubicalWeakEquivalence_contractedPathFiberMap`).

Proof (following `proof-contracted-serre-pullback-to-path-fiber`): the based path space
`P_{b₀}B = {γ : γ 1 = b₀}` with evaluation at `0` is a Serre fibration (reversal identifies it with
the endpoint fibration of the point `b₀`) with contractible total space (suffix contraction
`γ ↦ γ (s ⊔ ·)`). `j : E → P_{b₀}B`, `j u = π ∘ c(u, ·)`, is a map over `B` between contractible
spaces, hence a weak equivalence, hence a weak equivalence on every strict fiber
(`isCubicalWeakEquivalence_fiberMap`). Pulling back along `f`, the fiber maps of the induced map of
Serre fibrations over `X` are those of `j`, so it is a weak equivalence
(`isCubicalWeakEquivalence_of_fiberMap`); composed with the identification
`X ×_B P_{b₀}B ≅ F_f` it is exactly `κ_f`. No Serre fibration is treated as Hurewicz.
-/

open scoped unitInterval Topology
open Set Topology StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u₁ u₂ u₃ u₄ u₅ u₆ w

namespace StableAdams.ArithmeticFractureSquare.Serre

/-! ### Generic transport lemmas -/

section Transport

variable {A : Type*} {A' : Type*} {C : Type*} {C' : Type*} [TopologicalSpace A]
  [TopologicalSpace A'] [TopologicalSpace C] [TopologicalSpace C']

/-- A map conjugate by homeomorphisms to a cubical weak equivalence is one. -/
theorem isCubicalWeakEquivalence_of_homeomorph_conj {φ : C(A, C)} {ψ : C(A', C')}
    (h₁ : A ≃ₜ A') (h₂ : C ≃ₜ C') (hcomm : ∀ a, h₂ (φ a) = ψ (h₁ a))
    (hψ : IsCubicalWeakEquivalence ψ) : IsCubicalWeakEquivalence φ := by
  have hc : (h₂ : C(C, C')).comp φ = ψ.comp (h₁ : C(A, A')) := ContinuousMap.ext hcomm
  refine (isCubicalWeakEquivalence_homeomorph h₂).of_comp ?_
  rw [hc]
  exact hψ.comp (isCubicalWeakEquivalence_homeomorph h₁)

variable {B : Type*} [TopologicalSpace B]

/-- The Serre property transports along a homeomorphism of total spaces over the base. -/
theorem isSerreFibration_of_homeomorph {p : C(A, B)} (hp : IsSerreFibration p) (h : A ≃ₜ A')
    {p' : C(A', B)} (hpp : ∀ a, p' (h a) = p a) : IsSerreFibration p' := by
  intro m g H hH
  obtain ⟨L, hL0, hpL⟩ := hp m ((h.symm : C(A', A)).comp g) H fun x => by
    rw [hH x, ContinuousMap.comp_apply, ← hpp]
    simp
  refine ⟨(h : C(A, A')).comp L, fun x => by simp [hL0], ?_⟩
  ext q
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, hpp]
  exact DFunLike.congr_fun hpL q

end Transport

/-! ### Contractions -/

/-- A contraction `c : E × I → E` from the identity (`c (u, 0) = u`) to the constant map at `e₀`
(`c (u, 1) = e₀`). -/
structure SerreContraction (E : Type u₁) [TopologicalSpace E] where
  /-- the end point -/
  e₀ : E
  /-- the contraction -/
  c : C(E × I, E)
  c_zero : ∀ u, c (u, 0) = u
  c_one : ∀ u, c (u, 1) = e₀

namespace SerreContraction

variable {E : Type u₁} [TopologicalSpace E]

/-- The contraction as a homotopy `id ≃ const e₀`. -/
def homotopy (K : SerreContraction E) : ContinuousMap.Homotopy (ContinuousMap.id E) (ContinuousMap.const E K.e₀) where
  toFun q := K.c (q.2, q.1)
  continuous_toFun := K.c.continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left u := K.c_zero u
  map_one_left u := K.c_one u

theorem contractibleSpace (K : SerreContraction E) : ContractibleSpace E :=
  (contractible_iff_id_nullhomotopic E).2 ⟨K.e₀, ⟨K.homotopy⟩⟩

end SerreContraction

/-! ### The based path space `P_{b₀}B` -/

section PathsTo

variable {B : Type u₂} [TopologicalSpace B]

/-- `P_{b₀}B = {γ : I → B | γ 1 = b₀}` with the compact-open topology. -/
def pathsTo (b₀ : B) : Set C(I, B) := {γ | γ 1 = b₀}

/-- Evaluation at `0`, `P_{b₀}B → B`. -/
def pathsToEv0 (b₀ : B) : C(pathsTo b₀, B) :=
  ⟨fun γ => γ.1 0, (continuous_eval_const 0).comp continuous_subtype_val⟩

@[simp]
theorem pathsToEv0_apply (b₀ : B) (γ : pathsTo b₀) : pathsToEv0 b₀ γ = γ.1 0 := rfl

/-- Reversal identifies the endpoint fibration of the point `b₀` with `P_{b₀}B → B`. -/
def pathsToReverse (b₀ : B) :
    mappingPath (ContinuousMap.const Unit b₀) ≃ₜ pathsTo b₀ where
  toFun q := ⟨reverse q.1.2, ((congrArg (fun t => q.1.2 t) unitInterval.symm_one).trans q.2 : _)⟩
  invFun γ := ⟨((), reverse γ.1),
    ((congrArg (fun t => γ.1.1 t) unitInterval.symm_zero).trans γ.2 : _)⟩
  left_inv q := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
    (congrArg (fun s => q.1.2 s) (unitInterval.symm_symm t) : _)))
  right_inv γ := Subtype.ext (ContinuousMap.ext fun t =>
    (congrArg (fun s => γ.1 s) (unitInterval.symm_symm t) : _))
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp ⟨σ, unitInterval.continuous_symm⟩).comp
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (continuous_const.prodMk ((ContinuousMap.continuous_precomp ⟨σ, unitInterval.continuous_symm⟩).comp
      continuous_subtype_val)).subtype_mk _

/-- **`P_{b₀}B → B`, evaluation at `0`, is a Serre fibration.** -/
theorem isSerreFibration_pathsToEv0 (b₀ : B) : IsSerreFibration (pathsToEv0 b₀) :=
  isSerreFibration_of_homeomorph (isSerreFibration_endpointMap (ContinuousMap.const Unit b₀))
    (pathsToReverse b₀) fun q => (congrArg (fun t => q.1.2 t) unitInterval.symm_zero : _)

/-- The suffix contraction `γ ↦ γ (s ⊔ ·)` of `P_{b₀}B`. -/
def pathsToHomotopy (b₀ : B) :
    ContinuousMap.Homotopy (ContinuousMap.id (pathsTo b₀))
      (ContinuousMap.const (pathsTo b₀) ⟨ContinuousMap.const I b₀, rfl⟩) where
  toFun q := ⟨(⟨fun z : (I × pathsTo b₀) × I => z.1.2.1 (z.1.1 ⊔ z.2), by fun_prop⟩ :
      C((I × pathsTo b₀) × I, B)).curry q,
    ((congrArg (fun t => q.2.1 t) (sup_eq_right.2 unitInterval.le_one')).trans q.2.2 : _)⟩
  continuous_toFun := (ContinuousMap.curry (⟨fun z : (I × pathsTo b₀) × I => z.1.2.1 (z.1.1 ⊔ z.2),
    by fun_prop⟩ : C((I × pathsTo b₀) × I, B))).continuous.subtype_mk _
  map_zero_left γ := Subtype.ext (ContinuousMap.ext fun t => by
    show γ.1 (0 ⊔ t) = γ.1 t
    rw [sup_eq_right.2 unitInterval.nonneg'])
  map_one_left γ := Subtype.ext (ContinuousMap.ext fun t => by
    show γ.1 (1 ⊔ t) = b₀
    rw [sup_eq_left.2 unitInterval.le_one']; exact γ.2)

/-- **`P_{b₀}B` is contractible.** -/
theorem contractibleSpace_pathsTo (b₀ : B) : ContractibleSpace (pathsTo b₀) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨pathsToHomotopy b₀⟩⟩

end PathsTo

/-! ### The comparison `j : E → P_{b₀}B` -/

section Comparison

variable {E : Type u₁} {B : Type u₂} [TopologicalSpace E] [TopologicalSpace B]
  (π : C(E, B)) (K : SerreContraction E)

/-- `u ↦ (t ↦ π (c (u, t)))` as a map `E → C(I, B)`. -/
def contractedPath : C(E, C(I, B)) := (π.comp K.c).curry

@[simp]
theorem contractedPath_apply (u : E) (t : I) : contractedPath π K u t = π (K.c (u, t)) := rfl

/-- `j : E → P_{b₀}B`, `j u = π ∘ c(u, ·)`. -/
def contractedPathTo : C(E, pathsTo (π K.e₀)) :=
  ⟨fun u => ⟨contractedPath π K u, (congrArg π (K.c_one u) : _)⟩,
    (contractedPath π K).continuous.subtype_mk _⟩

theorem pathsToEv0_comp_contractedPathTo :
    (pathsToEv0 (π K.e₀)).comp (contractedPathTo π K) = π :=
  ContinuousMap.ext fun u => (congrArg π (K.c_zero u) : _)

/-- `j` is a weak equivalence: both spaces are contractible. -/
theorem isCubicalWeakEquivalence_contractedPathTo :
    IsCubicalWeakEquivalence (contractedPathTo π K) := by
  have := K.contractibleSpace
  have := contractibleSpace_pathsTo (π K.e₀)
  exact (isCubicalWeakEquivalence_toUnit_of_contractible (pathsTo (π K.e₀))).of_comp
    (isCubicalWeakEquivalence_toUnit_of_contractible E)

/-- Every strict fiber map of `j` over `B` is a weak equivalence. -/
theorem isCubicalWeakEquivalence_fiberMap_contractedPathTo (hπ : IsSerreFibration π) (b : B) :
    IsCubicalWeakEquivalence
      (fiberMap (contractedPathTo π K) (pathsToEv0_comp_contractedPathTo π K) b) :=
  isCubicalWeakEquivalence_fiberMap hπ (isSerreFibration_pathsToEv0 _) _ _
    (isCubicalWeakEquivalence_contractedPathTo π K) b

end Comparison

/-! ### Pulling back along `f` -/

section Pullback

variable {X : Type u₃} {E : Type u₁} {B : Type u₂} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace B] (π : C(E, B)) (K : SerreContraction E) (f : C(X, B))

/-- `X ×_B E → X ×_B P_{b₀}B`, `(x, u) ↦ (x, j u)`. -/
def pullbackContractedPathTo :
    C(pullback f π, pullback f (pathsToEv0 (π K.e₀))) :=
  ⟨fun q => ⟨(q.1.1, contractedPathTo π K q.1.2), q.2.trans
    (DFunLike.congr_fun (pathsToEv0_comp_contractedPathTo π K) q.1.2).symm⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((contractedPathTo π K).continuous.comp (continuous_snd.comp continuous_subtype_val))
      ).subtype_mk _⟩

theorem pullbackFst_comp_pullbackContractedPathTo :
    (pullbackFst f (pathsToEv0 (π K.e₀))).comp (pullbackContractedPathTo π K f) =
      pullbackFst f π := rfl

theorem isCubicalWeakEquivalence_pullbackContractedPathTo (hπ : IsSerreFibration π) :
    IsCubicalWeakEquivalence (pullbackContractedPathTo π K f) := by
  refine isCubicalWeakEquivalence_of_fiberMap (isSerreFibration_pullbackFst hπ f)
    (isSerreFibration_pullbackFst (isSerreFibration_pathsToEv0 _) f) _
    (pullbackFst_comp_pullbackContractedPathTo π K f) fun x => ?_
  exact isCubicalWeakEquivalence_of_homeomorph_conj (pullbackFiberHomeomorph f π x)
    (pullbackFiberHomeomorph f (pathsToEv0 (π K.e₀)) x) (fun _ => rfl)
    (isCubicalWeakEquivalence_fiberMap_contractedPathTo π K hπ (f x))

/-- `X ×_B P_{b₀}B ≅ F_f = P(f; b₀)`, `(x, γ) ↦ (x, γ)`. -/
def pullbackPathsToHomeomorph (b₀ : B) :
    pullback f (pathsToEv0 b₀) ≃ₜ pathFiber f b₀ where
  toFun q := ⟨(q.1.1, q.1.2.1), q.2.symm, q.1.2.2⟩
  invFun p := ⟨(p.1.1, ⟨p.1.2, p.2.2⟩), p.2.1.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).subtype_mk _

/-- **The contraction map** `κ_f : X ×_B E → F_f`, `(x, u) ↦ (x, t ↦ π (c (u, t)))`. -/
def contractedPathFiberMap : C(pullback f π, pathFiber f (π K.e₀)) :=
  ⟨fun q => ⟨(q.1.1, contractedPath π K q.1.2),
      ((congrArg π (K.c_zero q.1.2)).trans q.2.symm : _), (congrArg π (K.c_one q.1.2) : _)⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((contractedPath π K).continuous.comp (continuous_snd.comp continuous_subtype_val))
      ).subtype_mk _⟩

@[simp]
theorem contractedPathFiberMap_apply (q : pullback f π) :
    (contractedPathFiberMap π K f q : X × C(I, B)) = (q.1.1, contractedPath π K q.1.2) := rfl

theorem contractedPathFiberMap_eq :
    contractedPathFiberMap π K f =
      (pullbackPathsToHomeomorph f (π K.e₀) : C(_, _)).comp (pullbackContractedPathTo π K f) :=
  rfl

/-- **`κ_f` is a cubical weak homotopy equivalence** (weak-equivalence clause of
`contracted-serre-pullback-to-path-fiber`). -/
theorem isCubicalWeakEquivalence_contractedPathFiberMap (hπ : IsSerreFibration π) :
    IsCubicalWeakEquivalence (contractedPathFiberMap π K f) := by
  rw [contractedPathFiberMap_eq]
  exact (isCubicalWeakEquivalence_homeomorph _).comp
    (isCubicalWeakEquivalence_pullbackContractedPathTo π K f hπ)

end Pullback

end StableAdams.ArithmeticFractureSquare.Serre
