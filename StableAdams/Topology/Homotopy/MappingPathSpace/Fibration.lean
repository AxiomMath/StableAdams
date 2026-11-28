module

public import StableAdams.Topology.Homotopy.SerreFibration.ChangeOfBaseComparison
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.Homotopy.SerreFibration.FiberAction
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison

@[expose] public section

/-!
# The mapping-path fibration and its homotopy interface

For `f : X → Y` the mapping-path
space `M_f = {(x, γ) : γ 0 = f x}` (`mappingPath f`) carries the endpoint map
`endpointMap f : M_f → Y`, a Serre fibration (`isSerreFibration_endpointMap`), whose actual fiber
over `y₀` is the ordinary path fiber `F_f = pathFiber f y₀` (`endpointFiberHomeomorph`).

* Pullbacks of Serre fibrations are Serre fibrations (`isSerreFibration_pullbackFst`), with fibers
  the fibers of the original map (`pullbackFiberHomeomorph`); in particular every pullback of the
  endpoint map.
* The homotopy sequence of `F_f → M_f → Y` (`mappingPath_homotopy_sequence`) and its connecting
  homomorphisms (`endpointBoundaryHom`), instances of the general cube-lifting results.
* The projection `M_f → X` is a Serre fibration with contractible fibers, hence a cubical weak
  homotopy equivalence (`isCubicalWeakEquivalence_mappingPathPr`), and so is the constant section
  (`isCubicalWeakEquivalence_mappingPathConst`).
* If `X` and `Y` are path connected with trivial cubical `π₁` at every point, then so is `M_f`, and
  the fiber `F_f` of `M_f → Y` is path connected and simple (`mappingPathFiber_simple`).
* Naturality of `M_f` for strictly commuting squares (`mappingPathMap`, `pathFiberMap`) and
  homotopy invariance: weak equivalences on both ends induce weak equivalences of mapping-path
  spaces and of homotopy fibers (`isCubicalWeakEquivalence_pathFiberMap`).
-/

open scoped unitInterval Topology Topology.Homotopy
open Set Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u u₁ u₂ u₃ u₄ u₅ u₆

namespace StableAdams.ArithmeticFractureSquare.Serre

/-! ### Composition and cancellation of cubical weak equivalences -/

section WeakEq

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C]

theorem homotopyGroupMap_comp (g : C(B, C)) (h : C(A, B)) (n : ℕ) (a : A) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (g.comp h) (rfl : (g.comp h) a = (g.comp h) a) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g (rfl : g (h a) = g (h a)) ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map h (rfl : h a = h a) :=
  funext fun α => (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply g rfl h rfl α).symm

theorem IsCubicalWeakEquivalence.comp {g : C(B, C)} {h : C(A, B)}
    (hg : IsCubicalWeakEquivalence g) (hh : IsCubicalWeakEquivalence h) :
    IsCubicalWeakEquivalence (g.comp h) := by
  refine ⟨fun c => ?_, fun a a' j => hh.2.1 a a' (hg.2.1 _ _ j), fun n a => ?_⟩
  · obtain ⟨b, hb⟩ := hg.1 c
    obtain ⟨a, ha⟩ := hh.1 b
    exact ⟨a, (ha.map g.continuous).trans hb⟩
  · rw [homotopyGroupMap_comp]
    exact (hg.2.2 n (h a)).comp (hh.2.2 n a)

/-- Two-out-of-three: if `g` and `g ∘ h` are cubical weak equivalences, so is `h`. -/
theorem IsCubicalWeakEquivalence.of_comp {g : C(B, C)} {h : C(A, B)}
    (hg : IsCubicalWeakEquivalence g) (hgh : IsCubicalWeakEquivalence (g.comp h)) :
    IsCubicalWeakEquivalence h := by
  refine ⟨fun b => ?_, fun a a' j => hgh.2.1 a a' (j.map g.continuous), fun n a => ?_⟩
  · obtain ⟨a, ha⟩ := hgh.1 (g b)
    exact ⟨a, hg.2.1 _ _ ha⟩
  · have := hgh.2.2 n a
    rw [homotopyGroupMap_comp] at this
    exact (Function.Bijective.of_comp_iff' (hg.2.2 n (h a)) _).1 this

theorem isCubicalWeakEquivalence_id (A : Type u₁) [TopologicalSpace A] :
    IsCubicalWeakEquivalence (ContinuousMap.id A) :=
  ⟨fun a => ⟨a, Joined.refl a⟩, fun _ _ j => j, fun n a => by
    have : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (ContinuousMap.id A)
        (rfl : ContinuousMap.id A a = ContinuousMap.id A a) = id :=
      funext fun α => StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply α
    rw [this]; exact Function.bijective_id⟩

/-- A homeomorphism is a cubical weak homotopy equivalence. -/
theorem isCubicalWeakEquivalence_homeomorph (e : A ≃ₜ B) :
    IsCubicalWeakEquivalence (e : C(A, B)) := by
  refine ⟨fun b => ⟨e.symm b, by rw [ContinuousMap.coe_coe, e.apply_symm_apply]⟩,
    fun a a' j => ?_, fun n a => ?_⟩
  · have := j.map e.symm.continuous
    simpa only [ContinuousMap.coe_coe, e.symm_apply_apply] using this
  · refine Function.bijective_iff_has_inverse.2
      ⟨StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (e.symm : C(B, A))
        (show e.symm (e a) = a from e.symm_apply_apply a), fun α => ?_, fun β => ?_⟩
    · rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
      exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (by ext x; simp) _ rfl α).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply α)
    · rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply]
      exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (by ext x; simp) _ rfl β).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply β)

end WeakEq

/-! ### The projection of the mapping-path space -/

section Projection

variable {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]

@[simp]
theorem mappingPathPr_apply (f : C(X, Y)) (q : mappingPath f) : mappingPathPr f q = q.1.1 := rfl

@[simp]
theorem mappingPathConst_apply_fst (f : C(X, Y)) (x : X) : (mappingPathConst f x).1.1 = x := rfl

@[simp]
theorem mappingPathConst_apply_snd (f : C(X, Y)) (x : X) (s : I) :
    (mappingPathConst f x).1.2 s = f x := rfl

theorem mappingPathPr_comp_const (f : C(X, Y)) :
    (mappingPathPr f).comp (mappingPathConst f) = ContinuousMap.id X := rfl

theorem endpointMap_comp_const (f : C(X, Y)) : (endpointMap f).comp (mappingPathConst f) = f := rfl

/-- The projection `M_f → X` is a Serre fibration: a homotopy of the source points lifts by
prepending the image of its track, reversed, to the paths. -/
theorem isSerreFibration_mappingPathPr (f : C(X, Y)) : IsSerreFibration (mappingPathPr f) := by
  classical
  intro m g H hH
  let P : (Cube m × I) × I → Y := fun q =>
    if (q.2 : ℝ) * (1 + q.1.2) ≤ q.1.2 then
      f (H (q.1.1, projI ((q.1.2 : ℝ) - q.2 * (1 + q.1.2))))
    else (g q.1.1).1.2 (projI ((q.2 : ℝ) * (1 + q.1.2) - q.1.2))
  have hP : Continuous P := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) fun q hq => ?_
    · exact f.continuous.comp (H.continuous.comp (Continuous.prodMk (by fun_prop)
        (continuous_projI.comp (by fun_prop))))
    · have : Continuous fun q : (Cube m × I) × I =>
          ((g q.1.1).1.2, projI ((q.2 : ℝ) * (1 + q.1.2) - q.1.2)) := by
        refine Continuous.prodMk ?_ (continuous_projI.comp (by fun_prop))
        exact continuous_snd.comp (continuous_subtype_val.comp (g.continuous.comp (by fun_prop)))
      exact continuous_eval.comp this
    · rw [hq, sub_self, projI_zero_eq, hH]
      exact (g q.1.1).2.symm
  let Γ : C((Cube m × I) × I, Y) := ⟨P, hP⟩
  have hΓ0 : ∀ q : Cube m × I, Γ (q, 0) = f (H q) := fun q => by
    show P (q, 0) = _
    simp only [P, Set.Icc.coe_zero, zero_mul, sub_zero]
    split_ifs with h
    · rw [projI_eq rfl]
    · exact absurd q.2.2.1 h
  refine ⟨mappingPathMk f H Γ hΓ0, fun x => mappingPath_ext (hH x) fun s => ?_, ?_⟩
  · show P ((x, 0), s) = _
    simp only [P, Set.Icc.coe_zero, add_zero, mul_one, sub_zero, zero_sub]
    split_ifs with h
    · have hs : s = 0 := Subtype.ext (le_antisymm h s.2.1)
      subst hs
      rw [show -((0 : I) : ℝ) = 0 by simp, projI_zero_eq, hH]
      exact (g x).2.symm
    · rw [projI_eq rfl]
  · ext q; rfl

/-- The fiber of `M_f → X` over `x` is contractible: shrink the paths to their starting point. -/
theorem contractibleSpace_fiber_mappingPathPr (f : C(X, Y)) (x : X) :
    ContractibleSpace (fiber (mappingPathPr f) x) := by
  rw [contractible_iff_id_nullhomotopic]
  let c : fiber (mappingPathPr f) x := ⟨mappingPathConst f x, rfl⟩
  refine ⟨c, ⟨?_⟩⟩
  let Γ : C((I × fiber (mappingPathPr f) x) × I, Y) :=
    ⟨fun z => z.1.2.1.1.2 (projI ((1 - (z.1.1 : ℝ)) * z.2)), by fun_prop⟩
  let K := mappingPathMk f (ContinuousMap.const _ x) Γ fun z => by
    show z.2.1.1.2 (projI ((1 - (z.1 : ℝ)) * ((0 : I) : ℝ))) = f x
    rw [Set.Icc.coe_zero, mul_zero, projI_zero_eq, z.2.1.2]
    exact congrArg f z.2.2
  refine
    { toFun := fun z => ⟨K z, rfl⟩
      continuous_toFun := (K.continuous).subtype_mk _
      map_zero_left := fun q => Subtype.ext (mappingPath_ext q.2.symm fun s => ?_)
      map_one_left := fun q => Subtype.ext (mappingPath_ext rfl fun s => ?_) }
  · show q.1.1.2 (projI ((1 - ((0 : I) : ℝ)) * s)) = q.1.1.2 s
    rw [Set.Icc.coe_zero, sub_zero, one_mul, projI_eq rfl]
  · show q.1.1.2 (projI ((1 - ((1 : I) : ℝ)) * s)) = f x
    rw [Set.Icc.coe_one, sub_self, zero_mul, projI_zero_eq, q.1.2]
    exact congrArg f q.2

/-- **The projection `M_f → X` is a cubical weak homotopy equivalence.** -/
theorem isCubicalWeakEquivalence_mappingPathPr (f : C(X, Y)) :
    IsCubicalWeakEquivalence (mappingPathPr f) :=
  isCubicalWeakEquivalence_of_weaklyContractible_fibers (isSerreFibration_mappingPathPr f)
    (fun x => ⟨⟨mappingPathConst f x, rfl⟩⟩) fun x =>
      haveI := contractibleSpace_fiber_mappingPathPr f x
      isCubicalWeakEquivalence_toUnit_of_contractible _

/-- **The constant section `X → M_f` is a cubical weak homotopy equivalence.** -/
theorem isCubicalWeakEquivalence_mappingPathConst (f : C(X, Y)) :
    IsCubicalWeakEquivalence (mappingPathConst f) :=
  (isCubicalWeakEquivalence_mappingPathPr f).of_comp (by
    rw [mappingPathPr_comp_const]; exact isCubicalWeakEquivalence_id X)

end Projection

/-! ### Pullbacks of Serre fibrations -/

section Pullback

variable {Z : Type u₁} {E : Type u₂} {B : Type u₃} [TopologicalSpace Z] [TopologicalSpace E]
  [TopologicalSpace B]

/-- The pullback `Z ×_B E = {(z, e) : g z = p e}`. -/
def pullback (g : C(Z, B)) (p : C(E, B)) : Set (Z × E) := {q | g q.1 = p q.2}

/-- The projection `Z ×_B E → Z`. -/
def pullbackFst (g : C(Z, B)) (p : C(E, B)) : C(pullback g p, Z) :=
  ⟨fun q => q.1.1, by fun_prop⟩

/-- The projection `Z ×_B E → E`. -/
def pullbackSnd (g : C(Z, B)) (p : C(E, B)) : C(pullback g p, E) :=
  ⟨fun q => q.1.2, by fun_prop⟩

theorem pullback_square (g : C(Z, B)) (p : C(E, B)) :
    p.comp (pullbackSnd g p) = g.comp (pullbackFst g p) :=
  ContinuousMap.ext fun q => q.2.symm

/-- **Pullbacks of Serre fibrations are Serre fibrations**: lift the composite homotopy in `E` and
pair it with the given homotopy in `Z`. -/
theorem isSerreFibration_pullbackFst {p : C(E, B)} (hp : IsSerreFibration p) (g : C(Z, B)) :
    IsSerreFibration (pullbackFst g p) := by
  intro m G H hH
  obtain ⟨L, hL0, hpL⟩ := hp m ((pullbackSnd g p).comp G) (g.comp H) fun x => by
    show g (H (x, 0)) = p (G x).1.2
    rw [hH]; exact (G x).2
  refine ⟨⟨fun q => ⟨(H q, L q), (DFunLike.congr_fun hpL q).symm⟩,
    (H.continuous.prodMk L.continuous).subtype_mk _⟩,
    fun x => Subtype.ext (Prod.ext (hH x) (hL0 x)), ?_⟩
  ext q; rfl

/-- The fiber of the pulled-back map over `z` is the fiber of `p` over `g z`. -/
def pullbackFiberHomeomorph (g : C(Z, B)) (p : C(E, B)) (z : Z) :
    fiber (pullbackFst g p) z ≃ₜ fiber p (g z) where
  toFun w := ⟨w.1.1.2, w.1.2.symm.trans (congrArg g w.2)⟩
  invFun e := ⟨⟨(z, e.1), e.2.symm⟩, rfl⟩
  left_inv w := Subtype.ext (Subtype.ext (Prod.ext w.2.symm rfl))
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The fiber map of the pullback square is that homeomorphism. -/
theorem fiberMapOver_pullbackSnd (g : C(Z, B)) (p : C(E, B)) (z : Z) :
    fiberMapOver (pullbackSnd g p) g (pullback_square g p) z =
      (pullbackFiberHomeomorph g p z : C(fiber (pullbackFst g p) z, fiber p (g z))) := rfl

/-- On every fiber, the pullback square is a cubical weak homotopy equivalence. -/
theorem isCubicalWeakEquivalence_fiberMapOver_pullbackSnd (g : C(Z, B)) (p : C(E, B)) (z : Z) :
    IsCubicalWeakEquivalence (fiberMapOver (pullbackSnd g p) g (pullback_square g p) z) := by
  rw [fiberMapOver_pullbackSnd]; exact isCubicalWeakEquivalence_homeomorph _

end Pullback

/-- In particular every pullback of the mapping-path fibration is a Serre fibration. -/
theorem isSerreFibration_pullback_endpointMap {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Z, Y)) :
    IsSerreFibration (pullbackFst g (endpointMap f)) :=
  isSerreFibration_pullbackFst (isSerreFibration_endpointMap f) g

/-! ### The fiber of the mapping-path fibration and its homotopy sequence -/

section Sequence

variable {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The fiber of `M_f → Y` over `y₀` is the path fiber `F_f = P(f; y₀)`**, by the identity on
points. -/
def endpointFiberHomeomorph (f : C(X, Y)) (y₀ : Y) :
    pathFiber f y₀ ≃ₜ fiber (endpointMap f) y₀ where
  toFun q := ⟨⟨q.1, q.2.1⟩, q.2.2⟩
  invFun m := ⟨m.1.1, m.1.2, m.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem endpointFiberHomeomorph_apply_val (f : C(X, Y)) (y₀ : Y) (q : pathFiber f y₀) :
    ((endpointFiberHomeomorph f y₀ q).1 : X × C(I, Y)) = q.1 := rfl

/-- **The homotopy sequence of the mapping-path fibration** `F_f → M_f → Y` at `e ∈ F_f`, through
`π₁` and `π₀`: exactness at `π_n F_f`, `π_n M_f` and `π_{n+1} Y` for every `n`, as pointed sets
(`n = 0` is the pointed-set range), the connecting maps being homomorphisms in positive degrees,
and the low-degree orbit description of the components of `M_f`. -/
theorem mappingPath_homotopy_sequence (f : C(X, Y)) (y₀ : Y) (e : fiber (endpointMap f) y₀) :
    (∀ n, Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (fiberIncl (endpointMap f) y₀)
        (rfl : fiberIncl (endpointMap f) y₀ e = e.1)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (endpointMap f) (fiber_spec e) ⁻¹'
        {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) Y y₀)}) ∧
    (∀ n, Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) (endpointMap f) (fiber_spec e)) =
      fibBoundary (isSerreFibration_endpointMap f) e n ⁻¹'
        {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber (endpointMap f) y₀) e)}) ∧
    (∀ n, Set.range (fibBoundary (isSerreFibration_endpointMap f) e n) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (fiberIncl (endpointMap f) y₀)
          (rfl : fiberIncl (endpointMap f) y₀ e = e.1) ⁻¹'
        {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (mappingPath f) e.1)}) ∧
    (∀ (m : ℕ) (g h : HomotopyGroup (Fin (m + 2)) Y y₀),
      fibBoundary (isSerreFibration_endpointMap f) e (m + 1) (g * h) =
        fibBoundary (isSerreFibration_endpointMap f) e (m + 1) g *
          fibBoundary (isSerreFibration_endpointMap f) e (m + 1) h) ∧
    (∀ x x' : fiber (endpointMap f) y₀, Joined x.1 x'.1 ↔
      ∃ g : HomotopyGroup (Fin 1) Y y₀,
        liftAct (isSerreFibration_endpointMap f) e 0 g (pt0 e x) = pt0 e x') :=
  ⟨range_fiberIncl_eq (isSerreFibration_endpointMap f) e,
    range_map_eq_fibBoundary_preimage (isSerreFibration_endpointMap f) e,
    range_fibBoundary_eq (isSerreFibration_endpointMap f) e,
    fibBoundary_mul (isSerreFibration_endpointMap f) e,
    joined_iff_exists_liftAct (isSerreFibration_endpointMap f) e⟩

/-- The connecting homomorphism `π_{m+2}(Y, y₀) → π_{m+1}(F_f, e)`. -/
abbrev endpointBoundaryHom (f : C(X, Y)) (y₀ : Y) (e : fiber (endpointMap f) y₀) (m : ℕ) :
    HomotopyGroup (Fin (m + 2)) Y y₀ →* HomotopyGroup (Fin (m + 1)) (fiber (endpointMap f) y₀) e :=
  fibBoundaryHom (isSerreFibration_endpointMap f) e m

end Sequence

/-! ### Simply connected ends -/

section Simple

variable {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `π₁ X` is trivial at every point, so is `π₁ M_f`: the projection `M_f → X` is injective on
`π₁` at every basepoint. -/
theorem subsingleton_pi1_mappingPath (f : C(X, Y))
    (hX : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x)) (q : mappingPath f) :
    Subsingleton (HomotopyGroup (Fin 1) (mappingPath f) q) :=
  ⟨fun _ _ => ((isCubicalWeakEquivalence_mappingPathPr f).2.2 1 q).1
    (@Subsingleton.elim _ (hX q.1.1) _ _)⟩

/-- `M_f` is path connected when `X` is. -/
theorem pathConnectedSpace_mappingPath (f : C(X, Y)) [PathConnectedSpace X] :
    PathConnectedSpace (mappingPath f) where
  nonempty := ⟨mappingPathConst f (Classical.choice PathConnectedSpace.nonempty)⟩
  joined q q' := ((joined_mappingPathConst f q).trans
    ((PathConnectedSpace.joined q.1.1 q'.1.1).map (mappingPathConst f).continuous)).trans
      (joined_mappingPathConst f q').symm

/-- The fiber of `M_f → Y` is nonempty when `X` is nonempty and `Y` path connected. -/
theorem nonempty_fiber_endpointMap (f : C(X, Y)) [Nonempty X] [PathConnectedSpace Y] (y₀ : Y) :
    Nonempty (fiber (endpointMap f) y₀) :=
  ⟨(exists_fiber_joined (isSerreFibration_endpointMap f)
    (PathConnectedSpace.joined (endpointMap f (mappingPathConst f (Classical.arbitrary X))) y₀)
    ).choose⟩

/-- **Simply connected ends give a connected simple homotopy fiber.** If `X` and `Y` are path
connected with trivial cubical `π₁` at every point, then the fiber `F_f = p_f⁻¹(y₀)` of the
mapping-path fibration is path connected and simple: its fundamental group acts trivially on every
`π_n(F_f, x)` and is commutative, at every point `x`. -/
theorem mappingPathFiber_simple (f : C(X, Y)) [PathConnectedSpace X] [PathConnectedSpace Y]
    (hX : ∀ x : X, Subsingleton (HomotopyGroup (Fin 1) X x))
    (hY : ∀ y : Y, Subsingleton (HomotopyGroup (Fin 1) Y y)) (y₀ : Y) :
    PathConnectedSpace (fiber (endpointMap f) y₀) ∧
      (∀ (x : fiber (endpointMap f) y₀) (n : ℕ)
        (g : HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) x)
        (c : HomotopyGroup (Fin n) (fiber (endpointMap f) y₀) x),
          ordAct (fiber (endpointMap f) y₀) x n g c = c) ∧
      ∀ (x : fiber (endpointMap f) y₀) (g h : HomotopyGroup (Fin 1) (fiber (endpointMap f) y₀) x),
        g * h = h * g := by
  have := pathConnectedSpace_mappingPath f
  have : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨e⟩ := nonempty_fiber_endpointMap f y₀
  exact ⟨pathConnectedSpace_fiber (isSerreFibration_endpointMap f) e (hY y₀),
    fun x n g c => ordAct_fiber_eq_self (isSerreFibration_endpointMap f) x
      (subsingleton_pi1_mappingPath f hX x.1) n g c,
    fun x g h => fiber_pi1_comm (isSerreFibration_endpointMap f) x
      (subsingleton_pi1_mappingPath f hX x.1) g h⟩

end Simple

/-! ### Naturality of the mapping-path construction -/

section Natural

variable {X : Type u₁} {Y : Type u₂} {X' : Type u₃} {Y' : Type u₄} {X'' : Type u₅} {Y'' : Type u₆}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace X''] [TopologicalSpace Y'']
  {f : C(X, Y)} {f' : C(X', Y')} {f'' : C(X'', Y'')}

theorem mappingPathMap_mem (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f)
    (q : X × C(I, Y)) (hq : q.2 0 = f q.1) : (a q.1, b.comp q.2) ∈ mappingPath f' := by
  show b (q.2 0) = f' (a q.1)
  rw [hq]; exact (DFunLike.congr_fun hsq q.1).symm

/-- The map of mapping-path spaces induced by a strictly commuting square `f' a = b f`:
`(x, γ) ↦ (a x, b ∘ γ)`. -/
def mappingPathMap (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) :
    C(mappingPath f, mappingPath f') :=
  ⟨fun q => ⟨(a q.1.1, b.comp q.1.2), mappingPathMap_mem a b hsq q.1 q.2⟩,
    ((a.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((ContinuousMap.continuous_postcomp b).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

@[simp]
theorem mappingPathMap_apply_fst (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f)
    (q : mappingPath f) : (mappingPathMap a b hsq q).1.1 = a q.1.1 := rfl

@[simp]
theorem mappingPathMap_apply_snd (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f)
    (q : mappingPath f) (s : I) : (mappingPathMap a b hsq q).1.2 s = b (q.1.2 s) := rfl

theorem mappingPathMap_comp (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f)
    (a' : C(X', X'')) (b' : C(Y', Y'')) (hsq' : f''.comp a' = b'.comp f')
    (hsq'' : f''.comp (a'.comp a) = (b'.comp b).comp f) :
    (mappingPathMap a' b' hsq').comp (mappingPathMap a b hsq) =
      mappingPathMap (a'.comp a) (b'.comp b) hsq'' :=
  ContinuousMap.ext fun _ => mappingPath_ext rfl fun _ => rfl

/-- The square with the endpoint maps commutes. -/
theorem endpointMap_mappingPathMap (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) :
    (endpointMap f').comp (mappingPathMap a b hsq) = b.comp (endpointMap f) := rfl

/-- The square with the projections commutes. -/
theorem mappingPathPr_mappingPathMap (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) :
    (mappingPathPr f').comp (mappingPathMap a b hsq) = a.comp (mappingPathPr f) := rfl

/-- The square with the constant sections commutes. -/
theorem mappingPathMap_comp_const (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) :
    (mappingPathMap a b hsq).comp (mappingPathConst f) = (mappingPathConst f').comp a :=
  ContinuousMap.ext fun x => mappingPath_ext rfl fun _ => (DFunLike.congr_fun hsq x).symm

/-- The restriction to the fibers of the endpoint maps, `p_f⁻¹(y₀) → p_{f'}⁻¹(b y₀)`. -/
def mappingPathFiberMap (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) (y₀ : Y) :
    C(fiber (endpointMap f) y₀, fiber (endpointMap f') (b y₀)) :=
  fiberMapOver (mappingPathMap a b hsq) b (endpointMap_mappingPathMap a b hsq) y₀

/-- The map of path fibers `P(f; y₀) → P(f'; b y₀)`, `(x, γ) ↦ (a x, b ∘ γ)`. -/
def pathFiberMap (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) (y₀ : Y) :
    C(pathFiber f y₀, pathFiber f' (b y₀)) :=
  ⟨fun q => ⟨(a q.1.1, b.comp q.1.2), mappingPathMap_mem a b hsq q.1 q.2.1, congrArg b q.2.2⟩,
    ((a.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((ContinuousMap.continuous_postcomp b).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

theorem pathFiberMap_apply (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) (y₀ : Y)
    (q : pathFiber f y₀) : (pathFiberMap a b hsq y₀ q).1 = (a q.1.1, b.comp q.1.2) := rfl

/-- The path-fiber map is the fiber map of the endpoint maps under the identifications
`P(f; y₀) ≅ p_f⁻¹(y₀)`. -/
theorem pathFiberMap_eq (a : C(X, X')) (b : C(Y, Y')) (hsq : f'.comp a = b.comp f) (y₀ : Y) :
    pathFiberMap a b hsq y₀ =
      ((endpointFiberHomeomorph f' (b y₀)).symm : C(_, pathFiber f' (b y₀))).comp
        ((mappingPathFiberMap a b hsq y₀).comp
          (endpointFiberHomeomorph f y₀ : C(pathFiber f y₀, _))) :=
  ContinuousMap.ext fun _ => rfl

/-! ### Homotopy invariance -/

/-- A weak equivalence of sources induces a weak equivalence of mapping-path spaces (both
projections are weak equivalences). -/
theorem isCubicalWeakEquivalence_mappingPathMap (a : C(X, X')) (b : C(Y, Y'))
    (hsq : f'.comp a = b.comp f) (ha : IsCubicalWeakEquivalence a) :
    IsCubicalWeakEquivalence (mappingPathMap a b hsq) :=
  (isCubicalWeakEquivalence_mappingPathPr f').of_comp (by
    rw [mappingPathPr_mappingPathMap]
    exact ha.comp (isCubicalWeakEquivalence_mappingPathPr f))

/-- **Weak equivalences on both ends induce weak equivalences of the fibers of the mapping-path
fibrations.** -/
theorem isCubicalWeakEquivalence_mappingPathFiberMap (a : C(X, X')) (b : C(Y, Y'))
    (hsq : f'.comp a = b.comp f) (ha : IsCubicalWeakEquivalence a)
    (hb : IsCubicalWeakEquivalence b) (y₀ : Y) :
    IsCubicalWeakEquivalence (mappingPathFiberMap a b hsq y₀) :=
  isCubicalWeakEquivalence_fiberMapOver (isSerreFibration_endpointMap f)
    (isSerreFibration_endpointMap f') _ b _ (isCubicalWeakEquivalence_mappingPathMap a b hsq ha)
    hb y₀

/-- **Weak equivalences on both ends induce a weak equivalence of homotopy fibers**
`P(f; y₀) → P(f'; b y₀)`. -/
theorem isCubicalWeakEquivalence_pathFiberMap (a : C(X, X')) (b : C(Y, Y'))
    (hsq : f'.comp a = b.comp f) (ha : IsCubicalWeakEquivalence a)
    (hb : IsCubicalWeakEquivalence b) (y₀ : Y) :
    IsCubicalWeakEquivalence (pathFiberMap a b hsq y₀) := by
  rw [pathFiberMap_eq]
  exact (isCubicalWeakEquivalence_homeomorph _).comp
    ((isCubicalWeakEquivalence_mappingPathFiberMap a b hsq ha hb y₀).comp
      (isCubicalWeakEquivalence_homeomorph _))

end Natural

end StableAdams.ArithmeticFractureSquare.Serre
