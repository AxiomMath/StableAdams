module

public import StableAdams.AlgebraicTopology.Postnikov.FiniteTower
public import StableAdams.AlgebraicTopology.EilenbergMacLane.MooreSpaceTruncation
import all Mathlib.Basic.Real.Basic
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.CWComplex.HomotopyType.Pointed
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.HomotopyFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibers of the finite Postnikov stage maps

For the finite Postnikov tower and `m ≥ 2`, the pointed fiber `F_m` of `p_m` is
connected, is `(m-1)`-connected, and has only `π_m F_m ≅ π_m Z` nonzero. There is an actual
pointed homotopy equivalence `K(π_m Z, m) ≃ F_m`. Hence these are fibrations with the claimed
Eilenberg–Mac Lane fiber type, with specified mapping-path models and actual induced group
identifications.

The tower is `StableAdams.ArithmeticFractureSquare.PostnikovTower.{P, base, unit, proj}`.
Write `m = k + 2`; the stage map
`p_m : P_m → P_{m-1}` is `proj hZ hab (k + 1)`, literally the endpoint map of the mapping-path
space of `r hZ hab k : Q → P_{k+1}` (`PostnikovTower.proj_succ`).

* `Fib hZ hab k` is the actual fiber `p_m⁻¹(base_{m-1}) ⊆ P_m`, pointed at `fibBase` (the base point
  of `P_m`); `fibHomeomorph` is its specified mapping-path model, the path fiber
  `PathModels.pathFiber (r k) base_{m-1}` (by the identity on points), matching base points;
* `isSerreFibration_proj`: `p_m` is a Serre fibration;
* `pathConnectedSpace_Fib`, `subsingleton_homotopyGroup_Fib_lt`,
  `subsingleton_homotopyGroup_Fib_gt` (at every point of the fiber);
* `bijective_map_fibIncl`, `fibEquiv`: `π_m F_m → π_m P_m` is bijective, and
  `π_m F_m ≃* π_m Z` is the actual identification `(u_m)_*⁻¹ ∘ ι_*`;
* `hasPointedCWType_Fib`: `F_m` has pointed CW type;
* `exists_basedHomotopyEquiv_K`: the based map `K(π_m Z, m) → F_m` inducing `fibEquiv⁻¹ ∘ Θ`
  is a weak homotopy equivalence and the forward map of a based homotopy equivalence.

Conventions: Mathlib cubical `π_ i`, induced maps
`HomotopyGroup.map`; `K(A, m)` is
the model `StableAdams.ArithmeticFractureSquare.HigherEM.KA A (m - 2)` with `Θ = kTheta`; "weak homotopy equivalence"
is the Tau Ceti predicate `ContinuousMap.IsWeakHomotopyEquivalence`; "pointed homotopy
equivalence" is `StableAdams.ArithmeticFractureSquare.Telescope.BasedHomotopyEquiv`.

The exact homotopy sequence of the mapping-path fibration is
`StableAdams.ArithmeticFractureSquare.Serre`'s (`range_fiberIncl_eq`, `range_fibBoundary_eq`, `fibBoundary_map`), used
through two generic consequences (`subsingleton_fiber_of_injective_of_surjective`,
`bijective_map_fiberIncl_of`). Connectivity of the fiber is obtained from the same
vanishing argument in degree `0` (exactness through `π₀` as pointed sets);
vanishing at points other than the base point uses basepoint change along paths of the
path-connected fiber (`StableAdams.ArithmeticFractureSquare.Serre.basepointChange`); the CW interface used is
`MappingPathCW.hasPointedCWType_pathFiber` transported along the identity homeomorphism of
the path fiber with the actual fiber; the comparison map and the Whitehead step are the `HigherEM.exists_map_inducing`, `isWeakHomotopyEquivalence_of_inducing` and
`exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence`.
-/

open Set Topology TauCeti StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.HigherEM
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.PostnikovFibers

set_option linter.unusedSectionVars false

/-! ### Generic consequences of the exact homotopy sequence -/

section Generic

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The two induced-map constructions on homotopy groups (the `StableAdams.CubicalRelativeHomotopy` one used by the
fibration sequence and the Tau Ceti one used by the tower) agree definitionally. -/
theorem sffc01_map_eq {N : Type*} (f : C(X, Y)) {x : X} {y : Y} (hf : f x = y) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) f hf = HomotopyGroup.map f hf := (rfl)

/-- Pointed CW type is invariant under based homeomorphisms. -/
theorem hasPointedCWType_of_homeomorph {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a₀ : A} {b₀ : B} (h : HasPointedCWType A a₀) (φ : A ≃ₜ B) (hφ : φ a₀ = b₀) :
    HasPointedCWType B b₀ :=
  h.of_basedHomotopyEquiv
    { toFun := φ
      invFun := φ.symm
      map_base := hφ
      inv_map_base := by rw [← hφ]; exact φ.symm_apply_apply a₀
      left := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id A) {a₀}).cast
        (ContinuousMap.ext fun a => (φ.symm_apply_apply a).symm) rfl
      right := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id B) {b₀}).cast
        (ContinuousMap.ext fun b => (φ.apply_symm_apply b).symm) rfl }

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b : B}

/-- **Vanishing from the exact sequence**: if `p` is injective on `πᵢ` and surjective on `π_{i+1}`
at a point `e` of the fiber, then `πᵢ(F, e)` is trivial (for `i = 0`, as pointed sets). -/
theorem subsingleton_fiber_of_injective_of_surjective (hp : IsSerreFibration p) (e : fiber p b)
    (i : ℕ) (hinj : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin i) p (fiber_spec e)))
    (hsurj : Function.Surjective
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (i + 1)) p (fiber_spec e))) :
    Subsingleton (HomotopyGroup (Fin i) (fiber p b) e) := by
  suffices h : ∀ c : HomotopyGroup (Fin i) (fiber p b) e, c = ⟦GenLoop.const⟧ from
    ⟨fun a a' => (h a).trans (h a').symm⟩
  intro c
  have h1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) c =
      ⟦GenLoop.const⟧ := by
    apply hinj
    refine (map_map_fiberIncl e i c).trans ?_
    exact congrArg (fun γ => (⟦γ⟧ : HomotopyGroup (Fin i) B b))
      (StableAdams.CubicalRelativeHomotopy.GenLoop.map_const (N := Fin i) (x := e.1) p (fiber_spec e)).symm
  have h2 : c ∈ Set.range (fibBoundary hp e i) := by
    rw [range_fibBoundary_eq]; exact h1
  obtain ⟨g, rfl⟩ := h2
  obtain ⟨α, rfl⟩ := hsurj g
  exact fibBoundary_map hp e i α

/-- **The fiber inclusion is bijective on `π_{n+1}`** when `p` is surjective on `π_{n+2}` and
`π_{n+1}` of the base vanishes. -/
theorem bijective_map_fiberIncl_of (hp : IsSerreFibration p) (e : fiber p b) (n : ℕ)
    (hsurj : Function.Surjective
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 2)) p (fiber_spec e)))
    (hB : Subsingleton (HomotopyGroup (Fin (n + 1)) B b)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) (fiberIncl p b)
      (rfl : fiberIncl p b e = e.1)) := by
  refine ⟨?_, fun α => ?_⟩
  · have : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (n + 1)) (fiberIncl p b)
        (rfl : fiberIncl p b e = e.1)) := by
      refine (injective_iff_map_eq_one _).2 fun c hc => ?_
      have h1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) c =
          ⟦GenLoop.const⟧ := by
        rw [← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, hc, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one]
      have h2 : c ∈ Set.range (fibBoundary hp e (n + 1)) := by
        rw [range_fibBoundary_eq]; exact h1
      obtain ⟨g, rfl⟩ := h2
      obtain ⟨α, rfl⟩ := hsurj g
      rw [fibBoundary_map hp e (n + 1) α, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one]
    exact this
  · have h : α ∈ Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) (fiberIncl p b)
        (rfl : fiberIncl p b e = e.1)) := by
      rw [range_fiberIncl_eq hp e]
      exact Subsingleton.elim _ _
    exact h

/-- Path connectedness of a space from the triviality of `π₀` at one point. -/
theorem pathConnectedSpace_of_subsingleton_pi0 {T : Type u} [TopologicalSpace T] (t₀ : T)
    (h : Subsingleton (HomotopyGroup (Fin 0) T t₀)) : PathConnectedSpace T := by
  have hj : ∀ t : T, Joined t t₀ := fun t => (pt0_eq_iff t₀ t t₀).1 (Subsingleton.elim _ _)
  exact ⟨⟨t₀⟩, fun t t' => (hj t).trans (hj t').symm⟩

/-- Triviality of `πᵢ` transported along a path. -/
theorem subsingleton_homotopyGroup_of_joined {T : Type u} [TopologicalSpace T] {t₀ t : T}
    (hj : Joined t₀ t) (i : ℕ) (h : Subsingleton (HomotopyGroup (Fin i) T t₀)) :
    Subsingleton (HomotopyGroup (Fin i) T t) :=
  (basepointChange hj.somePath i).symm.subsingleton

end Generic

/-! ### The fibers of the tower -/

section Fibers

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)

/-- **The pointed fiber `F_m` of `p_m : P_m → P_{m-1}`**, `m = k + 2`: the actual fiber over the
base point of `P_{m-1}`. -/
abbrev Fib (k : ℕ) : Set (P hZ hab (k + 2)) := fiber (proj hZ hab (k + 1)) (base hZ hab (k + 1))

/-- The base point of `F_m`, the base point of `P_m`. -/
def fibBase (k : ℕ) : Fib hZ hab k := ⟨base hZ hab (k + 2), proj_base hZ hab (k + 1)⟩

/-- The inclusion `F_m → P_m`. -/
abbrev fibIncl (k : ℕ) : C(Fib hZ hab k, P hZ hab (k + 2)) :=
  fiberIncl (proj hZ hab (k + 1)) (base hZ hab (k + 1))

/-- **`p_m` is a Serre fibration** (the mapping-path endpoint map). -/
theorem isSerreFibration_proj (k : ℕ) : IsSerreFibration (proj hZ hab (k + 1)) :=
  isSerreFibration_endpointMap (r hZ hab k)

/-- **The specified mapping-path model of `F_m`**: the path fiber `P(r; base_{m-1})`, by the
identity on points. -/
def fibHomeomorph (k : ℕ) : pathFiber (r hZ hab k) (base hZ hab (k + 1)) ≃ₜ Fib hZ hab k :=
  endpointFiberHomeomorph (r hZ hab k) (base hZ hab (k + 1))

theorem fibHomeomorph_apply_val (k : ℕ) (q : pathFiber (r hZ hab k) (base hZ hab (k + 1))) :
    ((fibHomeomorph hZ hab k q).1 : mappingPath (r hZ hab k)).1 = q.1 := rfl

/-- The base point `q₀ = v(w₀)` of the source `Q` of `r`, with `r q₀ = base_{m-1}`. -/
theorem r_q₀ (k : ℕ) :
    r hZ hab k (TowerStage.q₀ (modelBase_isZeroCell hZ)) = base hZ hab (k + 1) :=
  (stage hZ hab k).r_q₀ (modelBase_isZeroCell hZ)

/-- The model matches base points: `(q₀, const) ↦ base_m`. -/
theorem fibHomeomorph_base (k : ℕ) :
    fibHomeomorph hZ hab k (pathFiberBase (r hZ hab k) (r_q₀ hZ hab k)) = fibBase hZ hab k := rfl

/-- Injectivity of `p_m` on `πᵢ` at the base point, for `i ≤ m - 1`. -/
theorem injective_map_proj (k i : ℕ) (hi : i ≤ k + 1) :
    Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin i) (proj hZ hab (k + 1))
      (fiber_spec (fibBase hZ hab k))) :=
  (bijective_map_proj hZ hab (k + 1) i hi).1

/-- Surjectivity of `p_m` on `πᵢ` at the base point, for `i ≤ m`. -/
theorem surjective_map_proj (k i : ℕ) (hi : i ≤ k + 2) :
    Function.Surjective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin i) (proj hZ hab (k + 1))
      (fiber_spec (fibBase hZ hab k))) := by
  rcases Nat.lt_or_ge i (k + 2) with h | h
  · exact (bijective_map_proj hZ hab (k + 1) i (by omega)).2
  · have := subsingleton_homotopyGroup_P hZ hab (k + 1) (base hZ hab (k + 1)) i (by omega)
    exact fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩

/-- **`πᵢ F_m = 0` for `i < m` at the base point** (including `i = 0`, as pointed sets). -/
theorem subsingleton_homotopyGroup_Fib_lt_base (k i : ℕ) (hi : i < k + 2) :
    Subsingleton (π_ i (Fib hZ hab k) (fibBase hZ hab k)) :=
  subsingleton_fiber_of_injective_of_surjective (isSerreFibration_proj hZ hab k)
    (fibBase hZ hab k) i (injective_map_proj hZ hab k i (by omega))
    (surjective_map_proj hZ hab k (i + 1) (by omega))

/-- **`F_m` is path connected.** -/
theorem pathConnectedSpace_Fib (k : ℕ) : PathConnectedSpace (Fib hZ hab k) :=
  pathConnectedSpace_of_subsingleton_pi0 (fibBase hZ hab k)
    (subsingleton_homotopyGroup_Fib_lt_base hZ hab k 0 (by omega))

/-- **`F_m` is `(m - 1)`-connected**: `πᵢ F_m = 0` for `i < m`, at every point. -/
theorem subsingleton_homotopyGroup_Fib_lt (k : ℕ) (q : Fib hZ hab k) (i : ℕ) (hi : i < k + 2) :
    Subsingleton (π_ i (Fib hZ hab k) q) :=
  have := pathConnectedSpace_Fib hZ hab k
  subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined (fibBase hZ hab k) q) i
    (subsingleton_homotopyGroup_Fib_lt_base hZ hab k i hi)

/-- **`πᵢ F_m = 0` for `i > m`**, at every point. -/
theorem subsingleton_homotopyGroup_Fib_gt (k : ℕ) (q : Fib hZ hab k) (i : ℕ) (hi : k + 2 < i) :
    Subsingleton (π_ i (Fib hZ hab k) q) := by
  have hE := subsingleton_homotopyGroup_P hZ hab (k + 2) q.1 i hi
  have hB := subsingleton_homotopyGroup_P hZ hab (k + 1) (base hZ hab (k + 1)) (i + 1) (by omega)
  exact subsingleton_fiber_of_injective_of_surjective (isSerreFibration_proj hZ hab k) q i
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩)

/-- **`π_m F_m → π_m P_m` is bijective.** -/
theorem bijective_map_fibIncl (k : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 2)) (fibIncl hZ hab k)
      (rfl : fibIncl hZ hab k (fibBase hZ hab k) = base hZ hab (k + 2))) :=
  bijective_map_fiberIncl_of (isSerreFibration_proj hZ hab k) (fibBase hZ hab k) (k + 1)
    (by
      have := subsingleton_homotopyGroup_P hZ hab (k + 1) (base hZ hab (k + 1)) (k + 3) (by omega)
      exact fun _ => ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩)
    (subsingleton_homotopyGroup_P hZ hab (k + 1) (base hZ hab (k + 1)) (k + 2) (by omega))

/-- The isomorphism `π_m F_m ≃* π_m P_m` induced by the inclusion. -/
def fibInclEquiv (k : ℕ) : π_ (k + 2) (Fib hZ hab k) (fibBase hZ hab k) ≃*
    π_ (k + 2) (P hZ hab (k + 2)) (base hZ hab (k + 2)) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (k + 2)) (fibIncl hZ hab k) rfl)
    (bijective_map_fibIncl hZ hab k)

/-- The isomorphism `π_m Z ≃* π_m P_m` induced by the unit `u_m`. -/
def unitMulEquiv (k : ℕ) : π_ (k + 2) Z z₀ ≃* π_ (k + 2) (P hZ hab (k + 2)) (base hZ hab (k + 2)) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (k + 2)) (unit hZ hab (k + 2))
    (unit_base hZ hab (k + 2))) (bijective_map_unit hZ hab (k + 2) (k + 2) le_rfl)

/-- **The actual group identification `π_m F_m ≃* π_m Z`**, `(u_m)_*⁻¹ ∘ ι_*`. -/
def fibEquiv (k : ℕ) : π_ (k + 2) (Fib hZ hab k) (fibBase hZ hab k) ≃* π_ (k + 2) Z z₀ :=
  (fibInclEquiv hZ hab k).trans (unitMulEquiv hZ hab k).symm

/-- **`F_m` has pointed CW type**, through its mapping-path model. -/
theorem hasPointedCWType_Fib (k : ℕ) : HasPointedCWType (Fib hZ hab k) (fibBase hZ hab k) :=
  hasPointedCWType_of_homeomorph
    (MappingPathCW.hasPointedCWType_pathFiber (r_q₀ hZ hab k)
      (TowerStage.isClosedHEP_q₀ (m := k + 1) (modelBase_isZeroCell hZ)) (stage hZ hab k).wellPointed
      (TowerStage.hasCWType_Q (m := k + 1) (modelBase_isZeroCell hZ))
      (CWHEP.PointedCWHomotopyType.hasCWType_of_hasPointedCWType (stage hZ hab k).cwType))
    (fibHomeomorph hZ hab k) (fibHomeomorph_base hZ hab k)

/-- The Eilenberg–Mac Lane coefficient group `π_m Z`, additively. -/
abbrev Coef (k : ℕ) : Type u := Additive (π_ (k + 2) Z z₀)

/-- The homomorphism `a = fibEquiv⁻¹ : π_m Z → π_m F_m`, additively. -/
def fibCoef (k : ℕ) : Coef (z₀ := z₀) k ≃+ Additive (π_ (k + 2) (Fib hZ hab k) (fibBase hZ hab k)) :=
  MulEquiv.toAdditive (fibEquiv hZ hab k).symm

/-- **The actual pointed homotopy equivalence `K(π_m Z, m) ≃ F_m`.** There is a based map
`F : K(π_m Z, m) → F_m` inducing `fibEquiv⁻¹ ∘ Θ` on `π_m`; it is a weak homotopy equivalence and
the forward map of a based homotopy equivalence. -/
theorem exists_basedHomotopyEquiv_K (k : ℕ) :
    ∃ (F : C(KA (Coef (z₀ := z₀) k) k, Fib hZ hab k)) (hF : F (kPt _ k) = fibBase hZ hab k),
      (∀ y : Additive (π_ (k + 2) (KA (Coef (z₀ := z₀) k) k) (kPt _ k)),
        fibEquiv hZ hab k (HomotopyGroup.map F hF y.toMul) = (kTheta _ k y).toMul) ∧
      F.IsWeakHomotopyEquivalence ∧
      ∃ e : BasedHomotopyEquiv (KA (Coef (z₀ := z₀) k) k) (Fib hZ hab k) (kPt _ k)
        (fibBase hZ hab k), e.toFun = F := by
  have := pathConnectedSpace_Fib hZ hab k
  let a : Coef (z₀ := z₀) k →+ Additive (π_ (k + 2) (Fib hZ hab k) (fibBase hZ hab k)) :=
    (fibCoef hZ hab k).toAddMonoidHom
  obtain ⟨F, hF, -, hFa⟩ := exists_map_inducing (m := k)
    (fun i hi => subsingleton_homotopyGroup_Fib_gt hZ hab k _ i hi) a
  have hw := isWeakHomotopyEquivalence_of_inducing
    (fun i hi => subsingleton_homotopyGroup_Fib_lt hZ hab k _ i hi)
    (fun i hi => subsingleton_homotopyGroup_Fib_gt hZ hab k _ i hi) a
    (fibCoef hZ hab k).bijective F hF hFa
  refine ⟨F, hF, fun y => ?_, hw,
    exists_basedHomotopyEquiv_of_isWeakHomotopyEquivalence F hF hw (hasPointedCWType_Fib hZ hab k)⟩
  have h := congrArg Additive.toMul (hFa y)
  change HomotopyGroup.map F hF y.toMul = (fibEquiv hZ hab k).symm (kTheta _ k y).toMul at h
  rw [h, MulEquiv.apply_symm_apply]

end Fibers

end StableAdams.ArithmeticFractureSquare.PostnikovFibers
