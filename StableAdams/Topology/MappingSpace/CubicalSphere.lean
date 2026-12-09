module

public import StableAdams.Topology.MappingSpace.PathComponents
public import Mathlib.Topology.Homotopy.Equiv
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Mapping spaces out of cubical spheres

`S^n = I^n/∂I^n` (`CubeSphere n`, basepoint the collapsed boundary, `n ≥ 1` via `[NeZero n]`),
`Map_*(S^n, Z) = PtMap (sphereBase n) z` (compact-open based maps, `k`-ified).

* `sphereMapHomeo`: `Map_*(S^n, Z) ≃ₜ k Ω^n Z` by precomposition with `I^n → S^n`, natural in
  based maps (`sphereMapHomeo_natural`).
* `sphereComponentsEquiv`: `π_0 Map_*(S^n, Z) ≃ π_n Z`, natural.
* `sphereMapHomotopyGroupMulEquiv`: `π_j(Map_*(S^n, Z), const) ≃* π_{n+j} Z` for `j ≥ 1`, natural;
  coordinates: the `n` sphere coordinates first, the `j` loop coordinates last
  (`loopCoordEquiv`); also `loopsHomotopyGroupMulEquiv` for `Ω^n Z`.
* `translateEquiv`: translation `β ↦ α · β` of `Ω^N X` in a cube coordinate is a homotopy
  equivalence with homotopy inverse translation by the reversed loop.
* `pinchFold n k`, `k ∈ ℤ`: pinch the first coordinate into `|k|` equal pieces and fold (reflect
  first if `k < 0`). It induces `x ↦ x ^ k` on `π_n Z` (`sphereComponentsEquiv_pinchFold`) and on
  `π_j(Map_*(S^n, Z), const)`, `j ≥ 1` (`ptPre_pinchFold_homotopyGroup`).
* pinching in one cube coordinate commutes strictly with concatenation in another
  (`pinch_transAt`, `pinchZ_transAt`).
* `suspCyl`: the map `S^n × I → S^{n+1}`, `([a], t) ↦ [a, t]`, with the suspension coordinate last.

Not formalized here are the basepoint-change isomorphisms `π_j(Map, f) ≅ π_j(Map, g)` along
paths, hence the identification of `π_j` at an arbitrary component with `π_j` at `const`.
-/

open scoped unitInterval Topology Topology.Homotopy
open Topology StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Serre

universe u w w'

/-! ### The cubical sphere `S^n = I^n / ∂I^n` -/

/-- The relation collapsing the boundary `∂I^n` to a point. -/
def sphereRel (n : ℕ) (a b : Cube n) : Prop := a ∈ cubeBoundary n ∧ b ∈ cubeBoundary n

/-- The cubical sphere `S^n = I^n / ∂I^n`. -/
abbrev CubeSphere (n : ℕ) := Quot (sphereRel n)

/-- The quotient map `I^n → S^n`. -/
def sphereMk (n : ℕ) : C(Cube n, CubeSphere n) := ⟨Quot.mk _, continuous_quot_mk⟩

/-- The corner `(0, …, 0)`, a boundary point for `n ≥ 1`. -/
def cubeCorner (n : ℕ) : Cube n := fun _ => 0

theorem cubeCorner_mem (n : ℕ) [NeZero n] : cubeCorner n ∈ cubeBoundary n := ⟨0, Or.inl rfl⟩

/-- The basepoint of `S^n` (`n ≥ 1`): the collapsed boundary. -/
def sphereBase (n : ℕ) [NeZero n] : CubeSphere n := sphereMk n (cubeCorner n)

theorem sphereMk_boundary {n : ℕ} [NeZero n] {a : Cube n} (ha : a ∈ cubeBoundary n) :
    sphereMk n a = sphereBase n :=
  Quot.sound ⟨ha, cubeCorner_mem n⟩

/-! ### Clause: `Map_*(S^n, Z) ≅ k Ω^n Z` -/

section MapLoop

variable {Z : Type w} [TopologicalSpace Z] (n : ℕ) [NeZero n] (z : Z)

/-- Based maps `S^n → Z` are the cubical `n`-loops (precomposition with `I^n → S^n`). -/
def sphereLoopEquiv : PtMapSet (sphereBase n) z ≃ Ω^ (Fin n) Z z where
  toFun f := ⟨f.1.comp (sphereMk n), fun y hy =>
    (congrArg f.1 (sphereMk_boundary (n := n) hy)).trans f.2⟩
  invFun p := ⟨⟨Quot.lift p fun a b h => (p.2 a h.1).trans (p.2 b h.2).symm,
    continuous_quot_lift _ p.1.continuous⟩, p.2 _ (cubeCorner_mem n)⟩
  left_inv f := by
    apply Subtype.ext
    ext s
    induction s using Quot.ind
    rfl
  right_inv p := rfl

@[simp] theorem sphereLoopEquiv_apply (f : PtMapSet (sphereBase n) z) (y : Cube n) :
    sphereLoopEquiv n z f y = f.1 (sphereMk n y) := rfl

@[simp] theorem sphereLoopEquiv_symm_apply (p : Ω^ (Fin n) Z z) (y : Cube n) :
    ((sphereLoopEquiv n z).symm p).1 (sphereMk n y) = p y := rfl

theorem continuous_sphereLoopEquiv : Continuous (sphereLoopEquiv n z) :=
  ((ContinuousMap.continuous_precomp (sphereMk n)).comp continuous_subtype_val).subtype_mk _

theorem continuous_sphereLoopEquiv_symm_comp (K : CompHaus.{u}) (φ : C(tests K, Ω^ (Fin n) Z z)) :
    Continuous ((sphereLoopEquiv n z).symm ∘ φ) := by
  refine Continuous.subtype_mk ?_ _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine (isQuotientMap_quot_mk (r := sphereRel n)).continuous_lift_prod_right ?_
  exact continuous_eval.comp (φ.continuous.prodMap continuous_id)

end MapLoop

/-- A continuous bijection which is continuous on compact Hausdorff tests in the inverse direction
becomes a homeomorphism after `k`-ification. -/
def kifyHomeomorphOfTests {A : Type*} {B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ B) (he : Continuous e)
    (he' : ∀ (K : CompHaus.{u}) (φ : C(tests K, B)), Continuous (e.symm ∘ φ)) :
    kify.{u} A ≃ₜ kify.{u} B where
  toEquiv := WithGeneratedByTopology.equiv.trans (e.trans WithGeneratedByTopology.equiv.symm)
  continuous_toFun := (kifyMap.{u} ⟨e, he⟩).continuous
  continuous_invFun := by
    rw [WithGeneratedByTopology.continuous_from_iff]
    intro K φ
    exact (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) (e.symm ∘ φ)).2
      (he' K φ)

section MapLoopHomeo

variable {Z : Type w} [TopologicalSpace Z] (n : ℕ) [NeZero n] (z : Z)

/-- **`Map_*(S^n, Z) ≅ k Ω^n Z`**: the `k`-ified based mapping space of `S^n = I^n/∂I^n` is the
`k`-ified cubical `n`-loop space (with the compact-open subspace topology on `Ω^n Z`), by
precomposition with the quotient map `I^n → S^n`. -/
def sphereMapHomeo : PtMap.{u} (sphereBase n) z ≃ₜ kify.{u} (Ω^ (Fin n) Z z) :=
  kifyHomeomorphOfTests.{u} (sphereLoopEquiv n z) (continuous_sphereLoopEquiv n z)
    (continuous_sphereLoopEquiv_symm_comp n z)

@[simp] theorem sphereMapHomeo_apply (f : PtMap.{u} (sphereBase n) z) (y : Cube n) :
    WithGeneratedByTopology.equiv (sphereMapHomeo.{u} n z f) y =
      (WithGeneratedByTopology.equiv f).1 (sphereMk n y) := rfl

/-- Based postcomposition `Map_*(S^n, Z) → Map_*(S^n, Z')`. -/
def ptPost {Z' : Type w'} [TopologicalSpace Z'] (z' : Z') (g : C(Z, Z')) (hg : g z = z') :
    C(PtMap.{u} (sphereBase n) z, PtMap.{u} (sphereBase n) z') :=
  kifyMap.{u} ⟨fun f => ⟨g.comp f.1, show g (f.1 _) = z' by rw [f.2, hg]⟩,
    ((ContinuousMap.continuous_postcomp g).comp continuous_subtype_val).subtype_mk _⟩

/-- Postcomposition `Ω^n Z → Ω^n Z'` as a continuous map. -/
def loopPost {Z' : Type w'} [TopologicalSpace Z'] (z' : Z') (g : C(Z, Z')) (hg : g z = z') :
    C(Ω^ (Fin n) Z z, Ω^ (Fin n) Z' z') :=
  ⟨StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg,
    ((ContinuousMap.continuous_postcomp g).comp continuous_subtype_val).subtype_mk _⟩

/-- Naturality of `sphereMapHomeo` in based maps `Z → Z'`. -/
theorem sphereMapHomeo_natural {Z' : Type w'} [TopologicalSpace Z'] (z' : Z') (g : C(Z, Z'))
    (hg : g z = z') (f : PtMap.{u} (sphereBase n) z) :
    sphereMapHomeo.{u} n z' (ptPost.{u} n z z' g hg f) =
      kifyMap.{u} (loopPost n z z' g hg) (sphereMapHomeo.{u} n z f) := rfl

/-- The constant map, the basepoint of `Map_*(S^n, Z)`. -/
def ptConst : PtMap.{u} (sphereBase n) z := ptMk.{u} ⟨ContinuousMap.const _ z, rfl⟩

theorem sphereMapHomeo_ptConst :
    sphereMapHomeo.{u} n z (ptConst.{u} n z) = WithGeneratedByTopology.equiv.symm GenLoop.const :=
  rfl

end MapLoopHomeo

/-! ### Clause: path components are `π_n Z` -/

section Components

variable {Z : Type w} [TopologicalSpace Z] (n : ℕ) [NeZero n] (z : Z)

/-- **The path components of `Map_*(S^n, Z)` are `π_n Z`.** -/
def sphereComponentsEquiv :
    ZerothHomotopy (PtMap.{u} (sphereBase n) z) ≃ HomotopyGroup (Fin n) Z z :=
  Quotient.congr ((sphereMapHomeo.{u} n z).toEquiv.trans WithGeneratedByTopology.equiv)
    fun f g => by
      change Joined f g ↔ GenLoop.Homotopic _ _
      rw [genLoop_homotopic_iff_joined]
      change _ ↔ Joined (WithGeneratedByTopology.equiv (sphereMapHomeo.{u} n z f))
        (WithGeneratedByTopology.equiv (sphereMapHomeo.{u} n z g))
      rw [← joined_kify_iff]
      exact ⟨fun h => h.map (sphereMapHomeo.{u} n z).continuous, fun h => by
        simpa using h.map (sphereMapHomeo.{u} n z).symm.continuous⟩

theorem sphereComponentsEquiv_mk (f : PtMap.{u} (sphereBase n) z) :
    sphereComponentsEquiv.{u} n z (ZerothHomotopy.mk f) =
      ⟦sphereLoopEquiv n z (WithGeneratedByTopology.equiv f)⟧ := rfl

/-- Naturality of the component bijection in based maps `Z → Z'`. -/
theorem sphereComponentsEquiv_natural {Z' : Type w'} [TopologicalSpace Z'] (z' : Z')
    (g : C(Z, Z')) (hg : g z = z') (f : PtMap.{u} (sphereBase n) z) :
    sphereComponentsEquiv.{u} n z' (ZerothHomotopy.mk (ptPost.{u} n z z' g hg f)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg (sphereComponentsEquiv.{u} n z (ZerothHomotopy.mk f)) := rfl

end Components

/-! ### Homotopy groups under homeomorphisms and `k`-ification -/

section Transport

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a generalized loop, typed as an element of the homotopy group. -/
def hcls {N : Type*} {x : X} (p : Ω^ N X x) : HomotopyGroup N X x := ⟦p⟧

theorem hcls_eq {N : Type*} {x : X} (p : Ω^ N X x) : hcls p = ⟦p⟧ := rfl

/-- Mathlib's `mul_spec`: `[p] * [q] = [transAt i q p]` (note the order). -/
theorem hcls_mul {N : Type*} [DecidableEq N] [Nonempty N] {x : X} (i : N) (p q : Ω^ N X x) :
    hcls p * hcls q = hcls (GenLoop.transAt i q p) :=
  HomotopyGroup.mul_spec

theorem hcls_inv {N : Type*} [DecidableEq N] [Nonempty N] {x : X} (i : N) (p : Ω^ N X x) :
    (hcls p)⁻¹ = hcls (GenLoop.symmAt i p) :=
  HomotopyGroup.inv_spec

theorem hcls_const {N : Type*} [DecidableEq N] [Nonempty N] {x : X} :
    hcls (GenLoop.const : Ω^ N X x) = 1 := HomotopyGroup.one_def.symm

theorem hcls_eq_iff {N : Type*} {x : X} (p q : Ω^ N X x) :
    hcls p = hcls q ↔ GenLoop.Homotopic p q := Quotient.eq (r := GenLoop.Homotopic.setoid N x)

/-- A homeomorphism induces an isomorphism of cubical homotopy groups. -/
def homeoHomotopyGroupMulEquiv (N : Type*) [DecidableEq N] [Nonempty N] (h : X ≃ₜ Y) {x : X}
    {y : Y} (hxy : h x = y) : HomotopyGroup N X x ≃* HomotopyGroup N Y y where
  toFun := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (h : C(X, Y)) hxy
  invFun := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (h.symm : C(Y, X)) (by rw [← hxy]; simp)
  left_inv a := by
    refine Quotient.inductionOn a fun p => ?_
    exact congrArg (Quotient.mk (GenLoop.Homotopic.setoid N x))
      (GenLoop.ext _ _ fun t => h.symm_apply_apply _)
  right_inv a := by
    refine Quotient.inductionOn a fun p => ?_
    exact congrArg (Quotient.mk (GenLoop.Homotopic.setoid N y))
      (GenLoop.ext _ _ fun t => h.apply_symm_apply _)
  map_mul' := (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (h : C(X, Y)) hxy).map_mul

theorem homeoHomotopyGroupMulEquiv_mk (N : Type*) [DecidableEq N] [Nonempty N] (h : X ≃ₜ Y)
    {x : X} {y : Y} (hxy : h x = y) (p : Ω^ N X x) :
    homeoHomotopyGroupMulEquiv N h hxy ⟦p⟧ = ⟦StableAdams.CubicalRelativeHomotopy.GenLoop.map (h : C(X, Y)) hxy p⟧ := rfl

/-- `π_j(kY) ≅ π_j(Y)` as groups, `j ≥ 1`. -/
def kifyHomotopyGroupMulEquiv (j : ℕ) [NeZero j] (y : kify.{u} Y) :
    HomotopyGroup (Fin j) (kify.{u} Y) y ≃*
      HomotopyGroup (Fin j) Y (WithGeneratedByTopology.equiv y) where
  toEquiv := homotopyGroupKifyEquiv j y
  map_mul' a b := by
    induction a, b using Quotient.inductionOn₂ with
    | h p q =>
      exact (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom
        ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩ rfl).map_mul
          (⟦p⟧ : HomotopyGroup (Fin j) (kify.{u} Y) y) ⟦q⟧

/-- A homeomorphism of generalized loop spaces induces a bijection of homotopy groups. -/
def genLoopHomeoHomotopyGroupEquiv {M N : Type*} {x : X} {y : Y} (h : Ω^ M X x ≃ₜ Ω^ N Y y) :
    HomotopyGroup M X x ≃ HomotopyGroup N Y y :=
  Quotient.congr h.toEquiv fun p q => by
    change GenLoop.Homotopic p q ↔ GenLoop.Homotopic (h p) (h q)
    rw [genLoop_homotopic_iff_joined, genLoop_homotopic_iff_joined]
    exact ⟨fun hj => hj.map h.continuous, fun hj => by simpa using hj.map h.symm.continuous⟩

/-- ... and an isomorphism if it carries concatenation in one coordinate to concatenation in
another. -/
def genLoopHomeoHomotopyGroupMulEquiv {M N : Type*} [DecidableEq M] [Nonempty M] [DecidableEq N]
    [Nonempty N] {x : X} {y : Y} (h : Ω^ M X x ≃ₜ Ω^ N Y y) (i : M) (i' : N)
    (hh : ∀ p q, h (GenLoop.transAt i p q) = GenLoop.transAt i' (h p) (h q)) :
    HomotopyGroup M X x ≃* HomotopyGroup N Y y where
  toEquiv := genLoopHomeoHomotopyGroupEquiv h
  map_mul' a b := by
    induction a, b using Quotient.inductionOn₂ with
    | h p q =>
      change genLoopHomeoHomotopyGroupEquiv h (hcls p * hcls q) = hcls (h p) * hcls (h q)
      rw [hcls_mul i, hcls_mul i', ← hh]
      rfl

theorem genLoopHomeoHomotopyGroupMulEquiv_mk {M N : Type*} [DecidableEq M] [Nonempty M]
    [DecidableEq N] [Nonempty N] {x : X} {y : Y} (h : Ω^ M X x ≃ₜ Ω^ N Y y) (i : M) (i' : N)
    (hh : ∀ p q, h (GenLoop.transAt i p q) = GenLoop.transAt i' (h p) (h q)) (p : Ω^ M X x) :
    genLoopHomeoHomotopyGroupMulEquiv h i i' hh ⟦p⟧ = ⟦h p⟧ := rfl

end Transport

/-! ### Clause: positive homotopy groups at the constant map are `π_{n+j} Z` -/

section LoopsOfLoops

variable {X : Type*} [TopologicalSpace X] {x : X} {M N : Type*}

theorem transAt_apply [DecidableEq N] (i : N) (f g : Ω^ N X x) (t : I^N) :
    GenLoop.transAt i f g t = if (t i : ℝ) ≤ 1 / 2
      then f (Function.update t i <| Set.projIcc 0 1 zero_le_one (2 * t i))
      else g (Function.update t i <| Set.projIcc 0 1 zero_le_one (2 * t i - 1)) := by
  rw [GenLoop.transAt, GenLoop.coe_copy]
theorem symmAt_apply [DecidableEq N] (i : N) (f : Ω^ N X x) (t : I^N) :
    GenLoop.symmAt i f t = f fun j => if j = i then σ (t i) else t j := by
  rw [GenLoop.symmAt, GenLoop.coe_copy]
theorem genLoopGenLoopEquiv_apply' (p : Ω^ M (Ω^ N X x) GenLoop.const) (y : I^(M ⊕ N)) : GenLoop.genLoopGenLoopEquiv x p y = p (y ∘ Sum.inl) (y ∘ Sum.inr) := rfl
theorem genLoopGenLoopEquiv_transAt [DecidableEq M] [DecidableEq N] (i : M) (p q : Ω^ M (Ω^ N X x) GenLoop.const) :
    GenLoop.genLoopGenLoopEquiv x (GenLoop.transAt i p q) =
      GenLoop.transAt (Sum.inl i) (GenLoop.genLoopGenLoopEquiv x p) (GenLoop.genLoopGenLoopEquiv x q) := by
  refine GenLoop.ext _ _ fun y => ?_
  change GenLoop.transAt i p q (y ∘ Sum.inl) (y ∘ Sum.inr) = _
  rw [transAt_apply, transAt_apply]
  have h1 : ∀ v : I, Function.update y (Sum.inl i) v ∘ Sum.inl = Function.update (y ∘ Sum.inl) i v :=
    fun v => Function.update_comp_eq_of_injective _ Sum.inl_injective _ _
  have h2 : ∀ v : I, Function.update y (Sum.inl i) v ∘ Sum.inr = y ∘ Sum.inr :=
    fun v => Function.update_comp_eq_of_forall_ne _ _ fun _ => Sum.inr_ne_inl
  by_cases h : (y (Sum.inl i) : ℝ) ≤ 1 / 2
  · simp only [Function.comp_apply, h, ite_true]
    rw [genLoopGenLoopEquiv_apply', h1, h2]
  · simp only [Function.comp_apply, h, ite_false]
    rw [genLoopGenLoopEquiv_apply', h1, h2]
theorem congr_transAt [DecidableEq M] [DecidableEq N] (e : M ≃ N) (i : M) (p q : Ω^ M X x) :
    GenLoop.congr x e (GenLoop.transAt i p q) =
      GenLoop.transAt (e i) (GenLoop.congr x e p) (GenLoop.congr x e q) := by
  refine GenLoop.ext _ _ fun y => ?_
  change GenLoop.transAt i p q (fun m => y (e m)) = _
  rw [transAt_apply, transAt_apply]
  have h1 : ∀ v : I, (fun m => Function.update y (e i) v (e m)) = Function.update (fun m => y (e m)) i v :=
    fun v => Function.update_comp_eq_of_injective y e.injective i v
  split_ifs
  · change _ = p (fun m => Function.update y (e i) _ (e m))
    rw [h1]
  · change _ = q (fun m => Function.update y (e i) _ (e m))
    rw [h1]

end LoopsOfLoops

section HigherGroups

variable {Z : Type w} [TopologicalSpace Z] (z : Z)

/-- The coordinate convention `Fin j ⊕ Fin n ≃ Fin (n + j)`: the `n` cube coordinates of `S^n`
come first (`inr b ↦ b`), the `j` loop coordinates last (`inl a ↦ n + a`). -/
def loopCoordEquiv (j n : ℕ) : Fin j ⊕ Fin n ≃ Fin (n + j) :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

theorem loopCoordEquiv_inl (j n : ℕ) (a : Fin j) :
    loopCoordEquiv j n (Sum.inl a) = Fin.natAdd n a := rfl

theorem loopCoordEquiv_inr (j n : ℕ) (b : Fin n) :
    loopCoordEquiv j n (Sum.inr b) = Fin.castAdd j b := rfl

/-- `Ω^j (Ω^n Z) ≅ Ω^{n+j} Z`, `(p : I^j → Ω^n Z) ↦ ((s, t) ↦ p t s)` with `s ∈ I^n` the first
`n` coordinates and `t ∈ I^j` the last `j`. -/
def loopsHomeo (j n : ℕ) :
    Ω^ (Fin j) (Ω^ (Fin n) Z z) GenLoop.const ≃ₜ Ω^ (Fin (n + j)) Z z :=
  (GenLoop.genLoopGenLoopEquiv z).trans (GenLoop.congr z (loopCoordEquiv j n))

theorem loopsHomeo_apply (j n : ℕ) (p : Ω^ (Fin j) (Ω^ (Fin n) Z z) GenLoop.const)
    (y : Cube (n + j)) :
    loopsHomeo z j n p y = p (fun a => y (Fin.natAdd n a)) (fun b => y (Fin.castAdd j b)) := rfl

theorem loopsHomeo_transAt (j n : ℕ) (i : Fin j) (p q : Ω^ (Fin j) (Ω^ (Fin n) Z z) GenLoop.const) :
    loopsHomeo z j n (GenLoop.transAt i p q) =
      GenLoop.transAt (Fin.natAdd n i) (loopsHomeo z j n p) (loopsHomeo z j n q) := by
  change GenLoop.congr z (loopCoordEquiv j n)
    (GenLoop.genLoopGenLoopEquiv z (GenLoop.transAt i p q)) = _
  rw [genLoopGenLoopEquiv_transAt, congr_transAt]
  rfl

/-- **`π_j(Ω^n Z, const) ≅ π_{n+j}(Z, z)`** for `j ≥ 1` (coordinates as in `loopCoordEquiv`). -/
def loopsHomotopyGroupMulEquiv (j n : ℕ) [NeZero j] :
    HomotopyGroup (Fin j) (Ω^ (Fin n) Z z) GenLoop.const ≃* HomotopyGroup (Fin (n + j)) Z z :=
  genLoopHomeoHomotopyGroupMulEquiv (loopsHomeo z j n) 0 (Fin.natAdd n 0)
    (loopsHomeo_transAt z j n 0)

theorem loopsHomotopyGroupMulEquiv_mk (j n : ℕ) [NeZero j]
    (p : Ω^ (Fin j) (Ω^ (Fin n) Z z) GenLoop.const) :
    loopsHomotopyGroupMulEquiv z j n ⟦p⟧ = ⟦loopsHomeo z j n p⟧ := rfl

variable (n : ℕ) [NeZero n]

/-- **`π_j(Map_*(S^n, Z), const) ≅ π_{n+j}(Z, z)`** for `j ≥ 1`: transport along
`Map_*(S^n, Z) ≅ k Ω^n Z`, `π_j(kY) = π_j(Y)`, and `Ω^j Ω^n Z ≅ Ω^{n+j} Z`. -/
def sphereMapHomotopyGroupMulEquiv (j : ℕ) [NeZero j] :
    HomotopyGroup (Fin j) (PtMap.{u} (sphereBase n) z) (ptConst.{u} n z) ≃*
      HomotopyGroup (Fin (n + j)) Z z :=
  ((homeoHomotopyGroupMulEquiv (Fin j) (sphereMapHomeo.{u} n z)
    (sphereMapHomeo_ptConst.{u} n z)).trans (kifyHomotopyGroupMulEquiv.{u} j _)).trans
    (loopsHomotopyGroupMulEquiv z j n)

theorem ptPost_ptConst {Z' : Type w'} [TopologicalSpace Z'] (z' : Z') (g : C(Z, Z'))
    (hg : g z = z') : ptPost.{u} n z z' g hg (ptConst.{u} n z) = ptConst.{u} n z' :=
  congrArg ptMk (Subtype.ext (ContinuousMap.ext fun _ => hg))

omit [NeZero n] in
theorem loopPost_const {Z' : Type w'} [TopologicalSpace Z'] (z' : Z') (g : C(Z, Z'))
    (hg : g z = z') : loopPost n z z' g hg GenLoop.const = GenLoop.const :=
  StableAdams.CubicalRelativeHomotopy.GenLoop.map_const g hg

/-- Naturality of `π_j(Map_*(S^n, Z), const) ≅ π_{n+j}(Z, z)` in based maps `Z → Z'`. -/
theorem sphereMapHomotopyGroupMulEquiv_natural {Z' : Type w'} [TopologicalSpace Z'] (z' : Z')
    (g : C(Z, Z')) (hg : g z = z') (j : ℕ) [NeZero j]
    (a : HomotopyGroup (Fin j) (PtMap.{u} (sphereBase n) z) (ptConst.{u} n z)) :
    sphereMapHomotopyGroupMulEquiv.{u} z' n j
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (ptPost.{u} n z z' g hg) (ptPost_ptConst.{u} z n z' g hg) a) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg (sphereMapHomotopyGroupMulEquiv.{u} z n j a) := by
  induction a using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk (GenLoop.Homotopic.setoid _ z')) (GenLoop.ext _ _ fun _ => rfl)

end HigherGroups

/-! ### Concatenation with variable split point, pinch-fold, translation -/

section Concat

variable {X : Type*} [TopologicalSpace X] {x : X} {N : Type*} [DecidableEq N]

/-- Clamping `ℝ → I`. -/
abbrev clampI (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

theorem coe_clampI (r : ℝ) : (clampI r : ℝ) = max 0 (min 1 r) := rfl

theorem clampI_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampI r : ℝ) = r := by
  rw [coe_clampI, min_eq_right h1, max_eq_right h0]

theorem clampI_zero : clampI 0 = 0 := Subtype.ext (clampI_of_mem le_rfl zero_le_one)

theorem clampI_one : clampI 1 = 1 := Subtype.ext (clampI_of_mem zero_le_one le_rfl)

theorem clampI_coe (s : I) : clampI s = s := Subtype.ext (clampI_of_mem s.2.1 s.2.2)

theorem update_mem_boundary (t : N → I) (i : N) {v : I} (hv : v = 0 ∨ v = 1) :
    Function.update t i v ∈ Cube.boundary N :=
  ⟨i, by rw [Function.update_self]; exact hv⟩

theorem boundary_cases {t : N → I} (ht : t ∈ Cube.boundary N) (i : N) :
    (t i = 0 ∨ t i = 1) ∨ ∀ v, Function.update t i v ∈ Cube.boundary N := by
  obtain ⟨j, hj⟩ := ht
  by_cases h : j = i
  · subst h; exact Or.inl hj
  · exact Or.inr fun v => ⟨j, by rw [Function.update_of_ne h]; exact hj⟩

/-- Concatenation in coordinate `i` with split point `c`: `a` on `t i ≤ c`, `b` on `t i ≥ c`,
each reparametrized affinely. -/
def catFun (i : N) (c : ℝ) (a b : (N → I) → X) (t : N → I) : X :=
  if (t i : ℝ) ≤ c then a (Function.update t i (clampI (t i / c)))
    else b (Function.update t i (clampI ((t i - c) / (1 - c))))

theorem continuous_catFun_param {P : Type*} [TopologicalSpace P] (i : N) (c : P → ℝ)
    (hc : Continuous c) (hc0 : ∀ p, 0 < c p) (hc1 : ∀ p, c p < 1)
    (A B : P → (N → I) → X) (hA : Continuous fun q : P × (N → I) => A q.1 q.2)
    (hB : Continuous fun q : P × (N → I) => B q.1 q.2)
    (hA1 : ∀ p t, t i = 1 → A p t = x) (hB0 : ∀ p t, t i = 0 → B p t = x) :
    Continuous fun q : P × (N → I) => catFun i (c q.1) (A q.1) (B q.1) q.2 := by
  have hti : Continuous fun q : P × (N → I) => (q.2 i : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hcq : Continuous fun q : P × (N → I) => c q.1 := hc.comp continuous_fst
  unfold catFun
  refine Continuous.if_le ?_ ?_ hti hcq ?_
  · exact hA.comp (continuous_fst.prodMk (continuous_snd.update i
      (continuous_projIcc.comp (hti.div hcq fun q => (hc0 _).ne'))))
  · exact hB.comp (continuous_fst.prodMk (continuous_snd.update i
      (continuous_projIcc.comp ((hti.sub hcq).div (continuous_const.sub hcq)
        fun q => (sub_pos.2 (hc1 _)).ne'))))
  · intro q hq
    rw [hq, div_self (hc0 _).ne', sub_self, zero_div, clampI_one, clampI_zero,
      hA1 _ _ (Function.update_self _ _ _), hB0 _ _ (Function.update_self _ _ _)]

omit [TopologicalSpace X] in
theorem catFun_boundary (i : N) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (a b : (N → I) → X)
    (ha : ∀ t ∈ Cube.boundary N, a t = x) (hb : ∀ t ∈ Cube.boundary N, b t = x)
    (t : N → I) (ht : t ∈ Cube.boundary N) : catFun i c a b t = x := by
  unfold catFun
  rcases boundary_cases ht i with h | h
  · rcases h with h | h
    · rw [h]
      split_ifs with hh
      · simp only [Set.Icc.coe_zero, zero_div]
        exact ha _ (update_mem_boundary t i (Or.inl clampI_zero))
      · exact absurd hc0.le (by simpa using hh)
    · rw [h]
      split_ifs with hh
      · exact absurd hc1 (not_lt.2 (by simpa using hh))
      · simp only [Set.Icc.coe_one, div_self (sub_pos.2 hc1).ne']
        exact hb _ (update_mem_boundary t i (Or.inr clampI_one))
  · split_ifs
    · exact ha _ (h _)
    · exact hb _ (h _)

/-- Concatenation of generalized loops in coordinate `i` at split point `c ∈ (0, 1)`. -/
def catAt (i : N) (c : Set.Ioo (0 : ℝ) 1) (a b : Ω^ N X x) : Ω^ N X x :=
  ⟨⟨catFun i c a b, by
    have := continuous_catFun_param (P := Unit) (x := x) i (fun _ => (c : ℝ)) continuous_const
      (fun _ => c.2.1) (fun _ => c.2.2) (fun _ => a) (fun _ => b)
      (a.1.continuous.comp continuous_snd) (b.1.continuous.comp continuous_snd)
      (fun _ t ht => a.2 t ⟨i, Or.inr ht⟩) (fun _ t ht => b.2 t ⟨i, Or.inl ht⟩)
    exact this.comp ((continuous_const (y := ())).prodMk continuous_id)⟩,
    catFun_boundary i c.2.1 c.2.2 a b a.2 b.2⟩

theorem catAt_apply (i : N) (c : Set.Ioo (0 : ℝ) 1) (a b : Ω^ N X x) (t : N → I) :
    catAt i c a b t = catFun i c a b t := rfl

/-- The midpoint split. -/
def halfSplit : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

theorem coe_halfSplit : (halfSplit : ℝ) = 1 / 2 := rfl

theorem transAt_eq_catAt (i : N) (a b : Ω^ N X x) : GenLoop.transAt i a b = catAt i halfSplit a b := by
  refine GenLoop.ext _ _ fun t => ?_
  rw [transAt_apply, catAt_apply, catFun]
  change _ = if (t i : ℝ) ≤ 1 / 2 then _ else _
  rw [coe_halfSplit]
  congr 4
  · ring
  · ring

/-- The straight-line family of split points from `c` to `c'`. -/
def splitPath (c c' : Set.Ioo (0 : ℝ) 1) (u : I) : Set.Ioo (0 : ℝ) 1 :=
  ⟨(1 - u) * c + u * c', by
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have := c.2.1; have := c.2.2; have := c'.2.1; have := c'.2.2
    rcases le_total (c : ℝ) c' with h | h
    · constructor
      · nlinarith [mul_nonneg hu0 (sub_nonneg.2 h)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 h)]
    · constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 h)]
      · nlinarith [mul_nonneg hu0 (sub_nonneg.2 h)]⟩

theorem continuous_splitPath (c c' : Set.Ioo (0 : ℝ) 1) :
    Continuous fun u => (splitPath c c' u : ℝ) := by
  unfold splitPath; fun_prop

/-- Continuity of concatenation in families. -/
theorem continuous_catAt_family {P : Type*} [TopologicalSpace P] (i : N) (c : P → Set.Ioo (0 : ℝ) 1)
    (hc : Continuous fun p => (c p : ℝ)) (F G : C(P, Ω^ N X x)) :
    Continuous fun p => catAt i (c p) (F p) (G p) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  exact continuous_catFun_param (x := x) i (fun p => (c p : ℝ)) hc (fun p => (c p).2.1)
    (fun p => (c p).2.2) (fun p => F p) (fun p => G p)
    (continuous_eval.comp (F.continuous.prodMap continuous_id))
    (continuous_eval.comp (G.continuous.prodMap continuous_id))
    (fun p t ht => (F p).2 t ⟨i, Or.inr ht⟩) (fun p t ht => (G p).2 t ⟨i, Or.inl ht⟩)

/-- Changing the split point does not change the homotopy class. -/
theorem catAt_homotopic (i : N) (c c' : Set.Ioo (0 : ℝ) 1) (a b : Ω^ N X x) :
    GenLoop.Homotopic (catAt i c a b) (catAt i c' a b) := by
  rw [genLoop_homotopic_iff_joined]
  have h0 : splitPath c c' 0 = c := Subtype.ext (by simp [splitPath])
  have h1 : splitPath c c' 1 = c' := Subtype.ext (by simp [splitPath])
  refine ⟨{ toFun := fun u => catAt i (splitPath c c' u) a b
            continuous_toFun := continuous_catAt_family i _ (continuous_splitPath c c')
              (ContinuousMap.const _ a) (ContinuousMap.const _ b)
            source' := by simp only [h0]
            target' := by simp only [h1] }⟩

theorem hcls_catAt [Nonempty N] (i : N) (c : Set.Ioo (0 : ℝ) 1) (a b : Ω^ N X x) :
    hcls (catAt i c a b) = hcls b * hcls a := by
  rw [hcls_mul i, transAt_eq_catAt, hcls_eq_iff]
  exact catAt_homotopic i c halfSplit a b

theorem map_catAt {Y : Type*} [TopologicalSpace Y] {y : Y} (g : C(X, Y)) (hg : g x = y) (i : N)
    (c : Set.Ioo (0 : ℝ) 1) (a b : Ω^ N X x) :
    StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg (catAt i c a b) =
      catAt i c (StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg a) (StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg b) := by
  refine GenLoop.ext _ _ fun t => ?_
  simp only [StableAdams.CubicalRelativeHomotopy.GenLoop.map_apply, catAt_apply, catFun]
  split_ifs <;> rfl

theorem catAt_const (i : N) (c : Set.Ioo (0 : ℝ) 1) :
    catAt i c (GenLoop.const : Ω^ N X x) GenLoop.const = GenLoop.const := by
  refine GenLoop.ext _ _ fun t => ?_
  simp only [catAt_apply, catFun]
  split_ifs <;> rfl

/-! ### Pinch-fold: `s`-fold concatenation with equal pieces -/

/-- The split point `(s+1)/(s+2)`. -/
def pinchSplit (s : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨(s + 1) / (s + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

/-- `pinch i s γ`: subdivide coordinate `i` into `s` equal pieces and put a copy of `γ` on each
(the pinch `S^n → ⋁_s S^n` followed by the fold); `pinch i 0 γ` is constant. -/
def pinch (i : N) : ℕ → Ω^ N X x → Ω^ N X x
  | 0, _ => GenLoop.const
  | 1, γ => γ
  | (s + 2), γ => catAt i (pinchSplit s) (pinch i (s + 1) γ) γ

theorem hcls_pinch [Nonempty N] (i : N) : ∀ (s : ℕ) (γ : Ω^ N X x), hcls (pinch i s γ) = hcls γ ^ s
  | 0, γ => by rw [pow_zero]; exact hcls_const
  | 1, γ => by rw [pow_one]; rfl
  | (s + 2), γ => by
    rw [pinch, hcls_catAt, hcls_pinch i (s + 1) γ, ← pow_succ']

theorem map_pinch {Y : Type*} [TopologicalSpace Y] {y : Y} (g : C(X, Y)) (hg : g x = y) (i : N) :
    ∀ (s : ℕ) (γ : Ω^ N X x),
      StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg (pinch i s γ) = pinch i s (StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg γ)
  | 0, γ => StableAdams.CubicalRelativeHomotopy.GenLoop.map_const g hg
  | 1, γ => rfl
  | (s + 2), γ => by rw [pinch, pinch, map_catAt, map_pinch g hg i (s + 1)]

theorem continuous_symmAt (i : N) : Continuous (GenLoop.symmAt (X := X) (x := x) i) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have hr : Continuous fun t : N → I => fun j => if j = i then σ (t i) else t j :=
    continuous_pi fun j => by
      split_ifs
      · exact unitInterval.continuous_symm.comp (continuous_apply i)
      · exact continuous_apply j
  exact continuous_eval.comp (continuous_fst.prodMk (hr.comp continuous_snd))

theorem symmAt_const (i : N) : GenLoop.symmAt i (GenLoop.const : Ω^ N X x) = GenLoop.const :=
  GenLoop.ext _ _ fun t => by rw [symmAt_apply]; rfl

/-- The integer pinch-fold: for negative `k` first reflect coordinate `i`. -/
def pinchZ (i : N) : ℤ → Ω^ N X x → Ω^ N X x
  | Int.ofNat s => pinch i s
  | Int.negSucc s => fun γ => pinch i (s + 1) (GenLoop.symmAt i γ)

theorem hcls_pinchZ [Nonempty N] (i : N) (k : ℤ) (γ : Ω^ N X x) :
    hcls (pinchZ i k γ) = hcls γ ^ k := by
  cases k with
  | ofNat s => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hcls_pinch i s γ
  | negSucc s =>
    rw [zpow_negSucc, ← inv_pow]
    change hcls (pinch i (s + 1) (GenLoop.symmAt i γ)) = _
    rw [hcls_pinch, hcls_inv i]

theorem map_pinchZ {Y : Type*} [TopologicalSpace Y] {y : Y} (g : C(X, Y)) (hg : g x = y) (i : N)
    (k : ℤ) (γ : Ω^ N X x) :
    StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg (pinchZ i k γ) = pinchZ i k (StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg γ) := by
  cases k with
  | ofNat s => exact map_pinch g hg i s γ
  | negSucc s =>
    change StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg (pinch i (s + 1) (GenLoop.symmAt i γ)) =
      pinch i (s + 1) (GenLoop.symmAt i (StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg γ))
    rw [map_pinch, StableAdams.CubicalRelativeHomotopy.GenLoop.map_symmAt]

/-! ### Translation by a loop -/

theorem iteT {α : Sort*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem iteF {α : Sort*} {c : Prop} [Decidable c] (h : ¬c) (a b : α) :
    (if c then a else b) = b := by simp [h]

theorem continuous_transAt_right (i : N) (α : Ω^ N X x) :
    Continuous (GenLoop.transAt i α) := by
  have : GenLoop.transAt i α = fun β => catAt i halfSplit α β := funext (transAt_eq_catAt i α)
  rw [this]
  exact continuous_catAt_family i (fun _ => halfSplit) continuous_const (ContinuousMap.const _ α)
    (ContinuousMap.id _)

/-- Left translation `β ↦ α · β` (concatenation in coordinate `i`, `α` first). -/
def transLeft (i : N) (α : Ω^ N X x) : C(Ω^ N X x, Ω^ N X x) :=
  ⟨GenLoop.transAt i α, continuous_transAt_right i α⟩

theorem symmAt_symmAt (i : N) (α : Ω^ N X x) : GenLoop.symmAt i (GenLoop.symmAt i α) = α := by
  refine GenLoop.ext _ _ fun t => ?_
  rw [symmAt_apply, symmAt_apply]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp [unitInterval.symm_symm]
  · simp [h]

theorem symm_fun_update (t : N → I) (i : N) (W : I) :
    (fun j => if j = i then σ (Function.update t i W i) else Function.update t i W j) =
      Function.update t i (σ W) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The split value `3(1-u)/4` of the cancellation homotopy. -/
def kSplit (u : I) : ℝ := 3 * (1 - (u : ℝ)) / 4

/-- The cancellation homotopy `α · (ᾱ · β) ≃ β`, uniformly in `β`: at time `u` the loop `α` is
run up to `1 - u` and back, then `β`. -/
def cancelFun (i : N) (α : Ω^ N X x) (u : I) (β : Ω^ N X x) (t : N → I) : X :=
  if (t i : ℝ) ≤ kSplit u then
    α (Function.update t i (clampI (min (2 * t i) (3 * (1 - (u : ℝ)) - 4 * t i))))
  else β (Function.update t i (clampI ((t i - kSplit u) / (1 - kSplit u))))

theorem kSplit_nonneg (u : I) : 0 ≤ kSplit u := by
  unfold kSplit; have := u.2.2; linarith

theorem kSplit_le (u : I) : kSplit u ≤ 3 / 4 := by
  unfold kSplit; have := u.2.1; linarith

theorem continuous_cancelFun (i : N) (α : Ω^ N X x) :
    Continuous fun q : (I × Ω^ N X x) × (N → I) => cancelFun i α q.1.1 q.1.2 q.2 := by
  have hti : Continuous fun q : (I × Ω^ N X x) × (N → I) => (q.2 i : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hu : Continuous fun q : (I × Ω^ N X x) × (N → I) => (q.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hk : Continuous fun q : (I × Ω^ N X x) × (N → I) => kSplit q.1.1 := by
    unfold kSplit; fun_prop
  unfold cancelFun
  refine Continuous.if_le ?_ ?_ hti hk ?_
  · exact α.1.continuous.comp (continuous_snd.update i (continuous_projIcc.comp
      ((continuous_const.mul hti).min ((continuous_const.mul (continuous_const.sub hu)).sub
        (continuous_const.mul hti)))))
  · exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.update i (continuous_projIcc.comp ((hti.sub hk).div (continuous_const.sub hk)
        fun q => (by have := kSplit_le q.1.1; linarith : (0:ℝ) < 1 - kSplit q.1.1).ne'))))
  · intro q hq
    have h0 : min (2 * (q.2 i : ℝ)) (3 * (1 - (q.1.1 : ℝ)) - 4 * q.2 i) = 0 := by
      rw [hq]; unfold kSplit
      have := kSplit_nonneg q.1.1; unfold kSplit at this
      rw [min_eq_right (by linarith)]; ring
    rw [h0, hq, sub_self, zero_div, clampI_zero]
    rw [GenLoop.boundary α _ (update_mem_boundary _ i (Or.inl rfl)),
      GenLoop.boundary q.1.2 _ (update_mem_boundary _ i (Or.inl rfl))]

theorem cancelFun_boundary (i : N) (α : Ω^ N X x) (u : I) (β : Ω^ N X x) (t : N → I)
    (ht : t ∈ Cube.boundary N) : cancelFun i α u β t = x := by
  unfold cancelFun
  rcases boundary_cases ht i with h | h
  · rcases h with h | h
    · rw [h, iteT (by simpa using kSplit_nonneg u)]
      have hu := u.2.2
      have : min (2 * ((0 : I) : ℝ)) (3 * (1 - (u : ℝ)) - 4 * ((0 : I) : ℝ)) = 0 := by
        simp only [Set.Icc.coe_zero, mul_zero, sub_zero]
        exact min_eq_left (by linarith)
      rw [this, clampI_zero]
      exact GenLoop.boundary α _ (update_mem_boundary _ i (Or.inl rfl))
    · rw [h, iteF (by have := kSplit_le u; simp only [Set.Icc.coe_one]; linarith)]
      rw [Set.Icc.coe_one, div_self (by have := kSplit_le u; linarith), clampI_one]
      exact GenLoop.boundary β _ (update_mem_boundary _ i (Or.inr rfl))
  · split_ifs
    · exact GenLoop.boundary α _ (h _)
    · exact GenLoop.boundary β _ (h _)

/-- The cancellation homotopy as a map `I × Ω^N → Ω^N`. -/
def cancelHtpy (i : N) (α : Ω^ N X x) : C(I × Ω^ N X x, Ω^ N X x) :=
  ⟨fun p => ⟨⟨cancelFun i α p.1 p.2, (continuous_cancelFun i α).comp
      ((continuous_const (y := p)).prodMk continuous_id)⟩, cancelFun_boundary i α p.1 p.2⟩,
    Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_cancelFun i α)) _⟩

theorem cancelFun_zero (i : N) (α β : Ω^ N X x) (t : N → I) :
    cancelFun i α 0 β t = GenLoop.transAt i α (GenLoop.transAt i (GenLoop.symmAt i α) β) t := by
  have hs0 : (0 : ℝ) ≤ t i := (t i).2.1
  have hs1 : (t i : ℝ) ≤ 1 := (t i).2.2
  have hk : kSplit 0 = 3 / 4 := by unfold kSplit; norm_num
  rw [transAt_apply]
  unfold cancelFun
  rw [hk]
  simp only [Set.Icc.coe_zero, sub_zero, mul_one]
  by_cases h1 : (t i : ℝ) ≤ 1 / 2
  · rw [iteT h1, iteT (by linarith)]
    exact congrArg (fun v => α (Function.update t i v))
      (congrArg clampI (min_eq_left (by linarith)))
  · have hv : (clampI (2 * t i - 1) : ℝ) = 2 * t i - 1 := clampI_of_mem (by linarith) (by linarith)
    rw [iteF h1, transAt_apply, Function.update_self, hv]
    simp only [Function.update_idem]
    by_cases h2 : (t i : ℝ) ≤ 3 / 4
    · rw [iteT (by linarith : 2 * (t i : ℝ) - 1 ≤ 1 / 2), symmAt_apply, iteT h2,
        symm_fun_update]
      refine congrArg (fun v => α (Function.update t i v)) (Subtype.ext ?_)
      rw [unitInterval.coe_symm_eq, min_eq_right (by linarith),
        clampI_of_mem (r := 3 - 4 * (t i : ℝ)) (by linarith) (by linarith),
        clampI_of_mem (r := 2 * (2 * (t i : ℝ) - 1)) (by linarith) (by linarith)]
      ring
    · rw [iteF (by linarith : ¬ 2 * (t i : ℝ) - 1 ≤ 1 / 2), iteF h2]
      exact congrArg (fun v => β (Function.update t i v)) (congrArg clampI (by ring))

theorem cancelFun_one (i : N) (α β : Ω^ N X x) (t : N → I) : cancelFun i α 1 β t = β t := by
  have hk : kSplit 1 = 0 := by unfold kSplit; norm_num
  unfold cancelFun
  rw [hk]
  split_ifs with h
  · have h0 : t i = 0 := Subtype.ext (le_antisymm h (t i).2.1)
    rw [GenLoop.boundary β t ⟨i, Or.inl h0⟩, h0]
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, sub_self, min_self, clampI_zero]
    exact GenLoop.boundary α _ (update_mem_boundary _ i (Or.inl rfl))
  · rw [sub_zero, sub_zero, div_one, clampI_coe, Function.update_eq_self]

/-- `α · (ᾱ · β) ≃ β`, uniformly in `β`. -/
def cancelHomotopy (i : N) (α : Ω^ N X x) :
    ((transLeft i α).comp (transLeft i (GenLoop.symmAt i α))).Homotopy (ContinuousMap.id _) where
  toContinuousMap := cancelHtpy i α
  map_zero_left β := GenLoop.ext _ _ fun t => cancelFun_zero i α β t
  map_one_left β := GenLoop.ext _ _ fun t => cancelFun_one i α β t

/-- **Translation by a loop is a homotopy equivalence** `Ω^N X → Ω^N X`, with homotopy inverse
translation by the reversed loop. -/
def translateEquiv (i : N) (α : Ω^ N X x) : ContinuousMap.HomotopyEquiv (Ω^ N X x) (Ω^ N X x) where
  toFun := transLeft i α
  invFun := transLeft i (GenLoop.symmAt i α)
  left_inv := by
    have h := cancelHomotopy i (GenLoop.symmAt i α)
    rw [symmAt_symmAt] at h
    exact ⟨h⟩
  right_inv := ⟨cancelHomotopy i α⟩

theorem translateEquiv_apply (i : N) (α β : Ω^ N X x) :
    translateEquiv i α β = GenLoop.transAt i α β := rfl

end Concat

/-! ### Homotopy equivalences restrict to path components; `k`-ification -/

section Components

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy `I × X → Y` after `k`-ification of source and target. -/
def kifyHomotopy {f g : C(X, Y)} (H : f.Homotopy g) :
    (kifyMap.{u} f).Homotopy (kifyMap.{u} g) :=
  haveI := isGeneratedBy_unitInterval_prod.{u} (kify.{u} X)
  { toContinuousMap := toKify.{u} (T := I × kify.{u} X).symm
      ⟨fun p => H (p.1, WithGeneratedByTopology.equiv p.2),
        (H.continuous.comp (continuous_fst.prodMk
          (WithGeneratedByTopology.continuous_equiv.comp continuous_snd))).continuousGeneratedBy⟩
    map_zero_left := fun _ => congrArg WithGeneratedByTopology.equiv.symm (H.apply_zero _)
    map_one_left := fun _ => congrArg WithGeneratedByTopology.equiv.symm (H.apply_one _) }

/-- `k`-ification preserves homotopy equivalences. -/
def kifyHomotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    ContinuousMap.HomotopyEquiv (kify.{u} X) (kify.{u} Y) where
  toFun := kifyMap.{u} e.toFun
  invFun := kifyMap.{u} e.invFun
  left_inv := ⟨kifyHomotopy.{u} e.left_inv.some⟩
  right_inv := ⟨kifyHomotopy.{u} e.right_inv.some⟩

end Components

/-! ### The pinch-fold self-maps of `S^n` -/

section PinchFold

variable (n : ℕ) [NeZero n]

/-- The tautological `n`-loop `I^n → S^n`. -/
def tautLoop : Ω^ (Fin n) (CubeSphere n) (sphereBase n) :=
  ⟨sphereMk n, fun _ hy => sphereMk_boundary hy⟩

/-- **The degree-`k` pinch-fold `S^n → S^n`**: for `k = s ≥ 0`, pinch the first cube coordinate
into `s` equal pieces and fold the resulting wedge of `s` spheres (`k = 0`: constant); for
`k < 0`, first reflect the first coordinate. -/
def pinchFold (k : ℤ) : PtMapSet (sphereBase n) (sphereBase n) :=
  (sphereLoopEquiv n (sphereBase n)).symm (pinchZ 0 k (tautLoop n))

theorem pinchFold_sphereMk (k : ℤ) (y : Cube n) :
    (pinchFold n k).1 (sphereMk n y) = pinchZ 0 k (tautLoop n) y := rfl

variable {Z : Type w} [TopologicalSpace Z] (z : Z)

/-- Precomposition with a based self-map of `S^n`. -/
def ptPreSet (φ : PtMapSet (sphereBase n) (sphereBase n)) (f : PtMapSet (sphereBase n) z) :
    PtMapSet (sphereBase n) z :=
  ⟨f.1.comp φ.1, show f.1 (φ.1 _) = z by rw [φ.2, f.2]⟩

/-- Precomposition `Map_*(S^n, Z) → Map_*(S^n, Z)` with a based self-map of `S^n`. -/
def ptPre (φ : PtMapSet (sphereBase n) (sphereBase n)) :
    C(PtMap.{u} (sphereBase n) z, PtMap.{u} (sphereBase n) z) :=
  kifyMap.{u} ⟨ptPreSet n z φ,
    ((ContinuousMap.continuous_precomp φ.1).comp continuous_subtype_val).subtype_mk _⟩

theorem ptPre_ptConst (φ : PtMapSet (sphereBase n) (sphereBase n)) :
    ptPre.{u} n z φ (ptConst.{u} n z) = ptConst.{u} n z := rfl

/-- Precomposition with the pinch-fold is the pinch-fold of the `n`-loop. -/
theorem sphereLoopEquiv_ptPreSet_pinchFold (k : ℤ) (f : PtMapSet (sphereBase n) z) :
    sphereLoopEquiv n z (ptPreSet n z (pinchFold n k) f) = pinchZ 0 k (sphereLoopEquiv n z f) := by
  have : sphereLoopEquiv n z (ptPreSet n z (pinchFold n k) f) =
      StableAdams.CubicalRelativeHomotopy.GenLoop.map f.1 f.2 (pinchZ 0 k (tautLoop n)) := rfl
  rw [this, map_pinchZ]
  rfl

/-- **On `π_n Z = π_0 Map_*(S^n, Z)`, the pinch-fold of degree `k` induces the `k`-th power.** -/
theorem sphereComponentsEquiv_pinchFold (k : ℤ) (f : PtMap.{u} (sphereBase n) z) :
    sphereComponentsEquiv.{u} n z (ZerothHomotopy.mk (ptPre.{u} n z (pinchFold n k) f)) =
      sphereComponentsEquiv.{u} n z (ZerothHomotopy.mk f) ^ k := by
  change hcls (sphereLoopEquiv n z (ptPreSet n z (pinchFold n k) (WithGeneratedByTopology.equiv f)))
    = hcls (sphereLoopEquiv n z (WithGeneratedByTopology.equiv f)) ^ k
  rw [sphereLoopEquiv_ptPreSet_pinchFold, hcls_pinchZ]

end PinchFold

/-! ### Pinch in an inner coordinate of `Ω^{n+j}` -/

section Slice

variable {Z : Type w} [TopologicalSpace Z] {z : Z} {n j : ℕ} [NeZero n]

theorem castAdd_zero_ne_natAdd (a : Fin j) : (Fin.castAdd j (0 : Fin n)) ≠ Fin.natAdd n a := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero] at this
  have := NeZero.pos n
  omega

theorem slice_update_natAdd (y : Cube (n + j)) (v : I) :
    (fun a => Function.update y (Fin.castAdd j (0 : Fin n)) v (Fin.natAdd n a)) =
      fun a => y (Fin.natAdd n a) :=
  funext fun a => Function.update_of_ne (castAdd_zero_ne_natAdd a).symm _ _

theorem slice_update_castAdd (y : Cube (n + j)) (v : I) :
    (fun b => Function.update y (Fin.castAdd j (0 : Fin n)) v (Fin.castAdd j b)) =
      Function.update (fun b => y (Fin.castAdd j b)) 0 v :=
  Function.update_comp_eq_of_injective y (Fin.castAdd_injective n j) 0 v

/-- The pinch in the first sphere coordinate of `Ω^{n+j}` is the pinch of each slice. -/
theorem pinch_slice (L : Ω^ (Fin (n + j)) Z z) (P : (Fin j → I) → Ω^ (Fin n) Z z)
    (hL : ∀ y, L y = P (fun a => y (Fin.natAdd n a)) (fun b => y (Fin.castAdd j b))) :
    ∀ (s : ℕ) (y : Cube (n + j)), pinch (Fin.castAdd j 0) s L y =
      pinch 0 s (P (fun a => y (Fin.natAdd n a))) (fun b => y (Fin.castAdd j b))
  | 0, y => rfl
  | 1, y => hL y
  | (s + 2), y => by
    rw [pinch, pinch, catAt_apply, catAt_apply, catFun, catFun]
    split_ifs
    · rw [pinch_slice L P hL (s + 1), slice_update_natAdd, slice_update_castAdd]
    · rw [hL, slice_update_natAdd, slice_update_castAdd]

theorem symmAt_slice (L : Ω^ (Fin (n + j)) Z z) (P : (Fin j → I) → Ω^ (Fin n) Z z)
    (hL : ∀ y, L y = P (fun a => y (Fin.natAdd n a)) (fun b => y (Fin.castAdd j b)))
    (y : Cube (n + j)) : GenLoop.symmAt (Fin.castAdd j 0) L y =
      GenLoop.symmAt 0 (P (fun a => y (Fin.natAdd n a))) (fun b => y (Fin.castAdd j b)) := by
  rw [symmAt_apply, symmAt_apply, hL]
  congr 2
  · funext a
    rw [iteF (castAdd_zero_ne_natAdd a).symm]
  · funext b
    by_cases h : b = 0
    · subst h; simp
    · rw [iteF h, iteF (fun h' => h (Fin.castAdd_injective n j h'))]

theorem pinchZ_slice (L : Ω^ (Fin (n + j)) Z z) (P : (Fin j → I) → Ω^ (Fin n) Z z)
    (hL : ∀ y, L y = P (fun a => y (Fin.natAdd n a)) (fun b => y (Fin.castAdd j b)))
    (k : ℤ) (y : Cube (n + j)) : pinchZ (Fin.castAdd j 0) k L y =
      pinchZ 0 k (P (fun a => y (Fin.natAdd n a))) (fun b => y (Fin.castAdd j b)) := by
  cases k with
  | ofNat s => exact pinch_slice L P hL s y
  | negSucc s =>
    exact pinch_slice (GenLoop.symmAt _ L) (fun a => GenLoop.symmAt 0 (P a))
      (symmAt_slice L P hL) (s + 1) y

end Slice

/-! ### The multiplier on positive homotopy groups at the constant map -/

section Multiplier

variable {Z : Type w} [TopologicalSpace Z] (n : ℕ) [NeZero n] (z : Z)

theorem sphereMapHomotopyGroupMulEquiv_pinchFold (j : ℕ) [NeZero j] (k : ℤ)
    (a : HomotopyGroup (Fin j) (PtMap.{u} (sphereBase n) z) (ptConst.{u} n z)) :
    sphereMapHomotopyGroupMulEquiv.{u} z n j
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (ptPre.{u} n z (pinchFold n k)) (ptPre_ptConst.{u} n z _) a) =
      sphereMapHomotopyGroupMulEquiv.{u} z n j a ^ k := by
  induction a using Quotient.inductionOn with
  | h p =>
    change hcls _ = hcls _ ^ k
    rw [← hcls_pinchZ (Fin.castAdd j 0)]
    congr 1
    refine GenLoop.ext _ _ fun y => ?_
    rw [pinchZ_slice _ (fun a => sphereLoopEquiv n z (WithGeneratedByTopology.equiv (p a)))
      (fun _ => rfl)]
    exact congrArg (fun γ : Ω^ (Fin n) Z z => γ (fun b => y (Fin.castAdd j b)))
      (sphereLoopEquiv_ptPreSet_pinchFold n z k _)

/-- **On `π_j(Map_*(S^n, Z), const)`, `j ≥ 1`, precomposition with the degree-`k` pinch-fold
`S^n → S^n` is the `k`-th power** (multiplication by `k` in the abelian group). -/
theorem ptPre_pinchFold_homotopyGroup (j : ℕ) [NeZero j] (k : ℤ)
    (a : HomotopyGroup (Fin j) (PtMap.{u} (sphereBase n) z) (ptConst.{u} n z)) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (ptPre.{u} n z (pinchFold n k)) (ptPre_ptConst.{u} n z _) a = a ^ k :=
  (sphereMapHomotopyGroupMulEquiv.{u} z n j).injective (by
    rw [sphereMapHomotopyGroupMulEquiv_pinchFold, map_zpow])

end Multiplier

/-! ### Other components (`n ≥ 2`) -/

section Interchange

variable {X : Type*} [TopologicalSpace X] {x : X} {N : Type*} [DecidableEq N]

omit [TopologicalSpace X] in
theorem catFun_interchange {i i' : N} (h : i ≠ i') (c c' : ℝ) (A B A' B' : (N → I) → X)
    (t : N → I) :
    catFun i c (catFun i' c' A B) (catFun i' c' A' B') t =
      catFun i' c' (catFun i c A A') (catFun i c B B') t := by
  simp only [catFun, Function.update_of_ne h, Function.update_of_ne h.symm]
  split_ifs <;> rw [Function.update_comm h]

theorem catAt_transAt {i i' : N} (h : i ≠ i') (c : Set.Ioo (0 : ℝ) 1) (a b a' b' : Ω^ N X x) :
    catAt i c (GenLoop.transAt i' a b) (GenLoop.transAt i' a' b') =
      GenLoop.transAt i' (catAt i c a a') (catAt i c b b') := by
  simp only [transAt_eq_catAt]
  exact GenLoop.ext _ _ fun t => catFun_interchange h _ _ _ _ _ _ t

theorem transAt_const' (i : N) :
    GenLoop.transAt i (GenLoop.const : Ω^ N X x) GenLoop.const = GenLoop.const := by
  rw [transAt_eq_catAt, catAt_const]

theorem symmAt_transAt {i i' : N} (h : i ≠ i') (a b : Ω^ N X x) :
    GenLoop.symmAt i (GenLoop.transAt i' a b) =
      GenLoop.transAt i' (GenLoop.symmAt i a) (GenLoop.symmAt i b) := by
  refine GenLoop.ext _ _ fun t => ?_
  rw [symmAt_apply, transAt_apply, transAt_apply, iteF h.symm]
  have e : ∀ v : I, (fun j => if j = i then σ (Function.update t i' v i) else
      Function.update t i' v j) =
      Function.update (fun j => if j = i then σ (t i) else t j) i' v := by
    intro v; funext j
    by_cases hj : j = i'
    · subst hj; simp [h.symm]
    · by_cases hj' : j = i
      · subst hj'; simp [hj]
      · simp [hj, hj']
  split_ifs
  · rw [symmAt_apply, e]
  · rw [symmAt_apply, e]

/-- **Pinch in coordinate `i` commutes strictly with translation in another coordinate `i'`.** -/
theorem pinch_transAt {i i' : N} (h : i ≠ i') :
    ∀ (s : ℕ) (a b : Ω^ N X x),
      pinch i s (GenLoop.transAt i' a b) = GenLoop.transAt i' (pinch i s a) (pinch i s b)
  | 0, a, b => (transAt_const' i').symm
  | 1, a, b => rfl
  | (s + 2), a, b => by rw [pinch, pinch_transAt h (s + 1), catAt_transAt h]; rfl

theorem pinchZ_transAt {i i' : N} (h : i ≠ i') (k : ℤ) (a b : Ω^ N X x) :
    pinchZ i k (GenLoop.transAt i' a b) = GenLoop.transAt i' (pinchZ i k a) (pinchZ i k b) := by
  cases k with
  | ofNat s => exact pinch_transAt h s a b
  | negSucc s =>
    change pinch i (s + 1) (GenLoop.symmAt i (GenLoop.transAt i' a b)) = _
    rw [symmAt_transAt h, pinch_transAt h]
    rfl

end Interchange

section OtherComponents

variable {Z : Type w} [TopologicalSpace Z] (n : ℕ) [NeZero n] (z : Z)

/-- The second cube coordinate (`n ≥ 2`). -/
def coordOne (hn : 2 ≤ n) : Fin n := ⟨1, hn⟩

theorem coordOne_ne (hn : 2 ≤ n) : (0 : Fin n) ≠ coordOne n hn := by
  intro h; have := congrArg Fin.val h; simp [coordOne] at this

end OtherComponents

/-! ### Suspension -/

section Suspension

variable (n : ℕ) [NeZero n]

theorem append_mem_cubeBoundary_iff {r s : ℕ} (a : Cube r) (b : Cube s) :
    Fin.append a b ∈ cubeBoundary (r + s) ↔ a ∈ cubeBoundary r ∨ b ∈ cubeBoundary s := by
  have := Set.ext_iff.1 (appendHomeomorph_preimage_cubeBoundary r s) (a, b)
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true,
    true_and] at this
  exact this

/-- The last cube coordinate as a one-dimensional cube. -/
def lastCube (t : I) : Cube 1 := fun _ => t

theorem lastCube_mem_iff (t : I) : lastCube t ∈ cubeBoundary 1 ↔ t = 0 ∨ t = 1 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- `S^n × I → S^{n+1}`, `([a], t) ↦ [a, t]`: the cubical suspension coordinate is last. -/
def suspCyl : C(CubeSphere n × I, CubeSphere (n + 1)) :=
  ⟨fun p => Quot.lift (fun a => sphereMk (n + 1) (Fin.append a (lastCube p.2)))
      (fun a b h => (sphereMk_boundary ((append_mem_cubeBoundary_iff a _).2 (Or.inl h.1))).trans
        (sphereMk_boundary ((append_mem_cubeBoundary_iff b _).2 (Or.inl h.2))).symm) p.1, by
    refine (isQuotientMap_quot_mk (r := sphereRel n)).continuous_lift_prod_left ?_
    exact (sphereMk (n + 1)).continuous.comp ((Fin.appendHomeomorph (X := I) n 1).continuous.comp
      (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)))⟩

omit [NeZero n] in
theorem suspCyl_mk (a : Cube n) (t : I) :
    suspCyl n (sphereMk n a, t) = sphereMk (n + 1) (Fin.append a (lastCube t)) := rfl

theorem suspCyl_base (t : I) : suspCyl n (sphereBase n, t) = sphereBase (n + 1) :=
  sphereMk_boundary ((append_mem_cubeBoundary_iff _ _).2 (Or.inl (cubeCorner_mem n)))

omit [NeZero n] in
theorem suspCyl_end (q : CubeSphere n) {t : I} (ht : t = 0 ∨ t = 1) :
    suspCyl n (q, t) = sphereBase (n + 1) := by
  induction q using Quot.ind with
  | mk a => exact sphereMk_boundary ((append_mem_cubeBoundary_iff _ _).2
      (Or.inr ((lastCube_mem_iff t).2 ht)))

omit [NeZero n] in
theorem cube_eq_append (y : Cube (n + 1)) :
    y = Fin.append (fun b => y (Fin.castAdd 1 b)) (lastCube (y (Fin.natAdd n 0))) := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := y)]
  congr 1
  funext b
  rw [Subsingleton.elim b 0]
  rfl

end Suspension

end StableAdams.ArithmeticFractureSquare.Serre
