module

public import StableAdams.Topology.MappingSpace.CubicalSphere
public import StableAdams.Topology.MappingSpace.PushoutProductAdjunction
public import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv
public import StableAdams.Topology.CWComplex.Attachment.SequentialColimit
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Degree-map localization generators and conventions

Fix a submonoid `S ⊆ ℤ` (the intended `S` is `LocalizationCalculus.Spos p`, the positive integers
prime to `p`, or `LocalizationCalculus.Spositive`, all positive integers; the constructions below
make sense for any `S`). Models:

* spheres: the project's cubical spheres `S^n = I^n/∂I^n` (`Serre.CubeSphere n`, basepoint the
  collapsed boundary `Serre.sphereBase n`);
* `degreeMap s n : S^n → S^n`: the pinch-fold `Serre.pinchFold n s` (for `s > 0`: pinch the first
  cube coordinate into `s` equal oriented pieces and fold);
* `B s n`: the reduced mapping cylinder `CWHEP.RedCyl` of `degreeMap s n`, with the bottom
  inclusion `i s n : S^n → B s n` (`CWHEP.cylBot`);
* disks: `D^k = I^k` (`Serre.Cube k`) with boundary `∂D^k = ∂I^k` (`Serre.cubeBoundary k`); for
  `k = 0` the boundary is empty (`cubeBoundary_zero`);
* `jMap s n k = i s n □ (∂I^k₊ ↪ I^k₊)`: the pointed pushout-product `CompactTest.ppMap` from
  `(B ∧ ∂I^k₊) ⊔_{S^n ∧ ∂I^k₊} (S^n ∧ I^k₊)` to `B ∧ I^k₊` (smash with the adjoined-basepoint space,
  formed with `k`-products);
* `JIdx S`: triples `(s, n, k)` with `s ∈ S`, `n ≥ 2`, `k ≥ 0`, and the family `J`;
* `IsSLocalHigh S x`: `g ↦ g ^ s` is bijective on `π_n(X, x)` (Mathlib's `HomotopyGroup`) for every
  `s ∈ S` and `n ≥ 2`;
* `T S x₀`: the quotient of `X ⊔ ⊔_{(j, a)} B_j` by `J j z ∼ a z`, one cell for every `j ∈ J` and
  every *nonzero* pointed `a : A_j → X`; `tIncl : X → T S x₀`;
* `stageSp S X r` (`X_0 = X`, `X_{r+1} = T(X_r)`), `LS S X` the ordinary sequential colimit
  `CWHEP.Colim` (quotient topology of `Σ r, X_r`, i.e. the weak final topology), and
  `eta S X : X → L_S X` the zeroth stage map.

Structural facts proved here: continuity and pointedness of all maps, `i` is a based replacement of
`d` (`cylProj ∘ i = d`, a homotopy `i ≃ j ∘ d` rel basepoint), the universal property of `T` for
maps out (unpointed and pointed), that the zero map extends (so omitting it changes nothing on
extension problems), the universal property and weak topology of `L_S X`, that `η` is the composite
of the stage inclusions, and that `T`, every stage and `L_S` are `k`-spaces (`IsGeneratedBy
tests.{u}`, the project's compact-generation convention) when `X` is; the generators' source and
target are `k`-spaces for every `X`.

Representation choices: the cubical sphere and pinch-fold are the ones for which
`Serre.sphereComponentsEquiv_pinchFold` and `Serre.ptPre_pinchFold_homotopyGroup` compute the
multiplier `x ↦ x ^ s` on `π_n` and on higher homotopy of `Map_*(S^n, Z)`; the disk-boundary pairs
are the cube pairs used by `CompactTest.extensionsEquivLifts` (pushout-product adjunction) and the
boundary-lifting criterion `Serre.hasRLPSet_cubeBoundary_iff`; the cells of `T` are indexed by the
pairs `(j, a)` with `a` a nonzero pointed map, which is the indexing used in the functoriality proof
(label `a ↦ f a`, collapsing when `f a = 0`).
-/

open Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegree

/-! ### Spheres -/

section Sphere

variable (n : ℕ)

theorem sphereRel_eqvGen_imp {a b : Cube n} (h : Relation.EqvGen (sphereRel n) a b) :
    a = b ∨ (a ∈ cubeBoundary n ∧ b ∈ cubeBoundary n) := by
  induction h with
  | rel a b h => exact Or.inr h
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h.2, h.1⟩
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    · rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩

variable [NeZero n]

/-- A point of `I^n` maps to the basepoint of `S^n` exactly when it lies on `∂I^n`. -/
theorem sphereMk_eq_base_iff (a : Cube n) : sphereMk n a = sphereBase n ↔ a ∈ cubeBoundary n := by
  refine ⟨fun h => ?_, sphereMk_boundary⟩
  rcases sphereRel_eqvGen_imp n (Quot.eqvGen_exact h) with h | h
  · rw [h]; exact cubeCorner_mem n
  · exact h.1

theorem preimage_sphereBase : sphereMk n ⁻¹' {sphereBase n} = cubeBoundary n :=
  Set.ext fun a => sphereMk_eq_base_iff n a

/-- The basepoint of `S^n` is closed. -/
theorem isClosed_sphereBase : IsClosed ({sphereBase n} : Set (CubeSphere n)) := by
  rw [← isQuotientMap_quot_mk.isClosed_preimage]
  change IsClosed (sphereMk n ⁻¹' {sphereBase n})
  rw [preimage_sphereBase]
  exact isClosed_cubeBoundary n

instance : CompactSpace (CubeSphere n) := Quot.compactSpace

end Sphere

/-! ### The degree map and its reduced mapping cylinder -/

section Cylinder

variable (s : ℤ) (n : ℕ) [NeZero n]

/-- **The degree map** `d_{s,n} : S^n → S^n`: the pinch-fold of degree `s` (for `s > 0`: pinch the
first coordinate into `s` equal oriented pieces, then fold). -/
def degreeMap : C(CubeSphere n, CubeSphere n) := (pinchFold n s).1

theorem degreeMap_base : degreeMap s n (sphereBase n) = sphereBase n := (pinchFold n s).2

theorem degreeMap_sphereMk (y : Cube n) :
    degreeMap s n (sphereMk n y) = pinchZ 0 s (tautLoop n) y := rfl

/-- For `s = m ≥ 0` the degree map is the plain `m`-fold pinch followed by fold (no reflection). -/
theorem degreeMap_natCast_sphereMk (m : ℕ) (y : Cube n) :
    degreeMap (m : ℤ) n (sphereMk n y) = pinch 0 m (tautLoop n) y := rfl

/-- **The reduced mapping cylinder** `B_{s,n} = M(d_{s,n})` (basepoint track collapsed). -/
abbrev B : Type := RedCyl (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n)

/-- The basepoint of `B_{s,n}`. -/
def bBase : B s n := cylBot (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n)
  (sphereBase n)

/-- **The bottom inclusion** `i_{s,n} : A_{s,n} = S^n → B_{s,n}`, `x ↦ [x, 0]`. -/
def i : C(CubeSphere n, B s n) :=
  cylBot (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n)

theorem i_base : i s n (sphereBase n) = bBase s n := rfl

/-- The cylinder projection `B_{s,n} → S^n` composed with `i` is `d_{s,n}`. -/
theorem cylProj_comp_i :
    (cylProj (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n)).comp (i s n) =
      degreeMap s n := rfl

/-- The top inclusion followed by the projection is the identity of the target sphere. -/
theorem cylProj_comp_top (y : CubeSphere n) :
    cylProj (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n)
      (cylTop (degreeMap s n) (degreeMap_base s n) (isClosed_sphereBase n) y) = y := rfl

end Cylinder

/-! ### The pushout-product generators -/

section Generators

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

/-- `∂D^0 = ∅`. -/
instance isEmpty_cubeBoundary_zero : IsEmpty (cubeBoundary 0) := by
  rw [cubeBoundary_zero]; exact Set.isEmpty_coe_sort.mpr rfl

/-- The source `(B ∧ ∂D^k₊) ⊔_{S^n ∧ ∂D^k₊} (S^n ∧ D^k₊)` of `j_{s,n,k}`. -/
abbrev jSource : Type :=
  PP.{u} (sphereBase n) (bBase s n) (i s n) (i_base s n) (bdIncl k)

/-- The target `B ∧ D^k₊` of `j_{s,n,k}`. -/
abbrev jTarget : Type := Smash.{u} (T := Cube k) (bBase s n)

/-- The basepoint of the source. -/
def jSourceBase : jSource.{u} s n k :=
  ppBase.{u} (sphereBase n) (bBase s n) (i s n) (i_base s n) (bdIncl k)

/-- The basepoint of the target. -/
def jTargetBase : jTarget.{u} s n k := smashBase.{u} (T := Cube k) (bBase s n)

/-- **The generator** `j_{s,n,k} = i_{s,n} □ (∂D^k₊ ↪ D^k₊)`. -/
def jMap : C(jSource.{u} s n k, jTarget.{u} s n k) :=
  ppMap.{u} (sphereBase n) (bBase s n) (i s n) (i_base s n) (bdIncl k)

theorem jMap_base : jMap.{u} s n k (jSourceBase.{u} s n k) = jTargetBase.{u} s n k :=
  ppMap_base.{u} (sphereBase n) (bBase s n) (i s n) (i_base s n) (bdIncl k)

/-- The source and target of every generator are `k`-spaces. -/
instance : IsGeneratedBy tests.{u} (jSource.{u} s n k) := inferInstance

instance : IsGeneratedBy tests.{u} (jTarget.{u} s n k) := inferInstance

end Generators

/-- Indices of the generating set: `s ∈ S`, `n ≥ 2`, `k ≥ 0`. -/
structure JIdx (S : Submonoid ℤ) : Type where
  /-- The degree `s ∈ S`. -/
  s : S
  /-- The sphere dimension. -/
  n : ℕ
  /-- `n ≥ 2`. -/
  two_le : 2 ≤ n
  /-- The disk dimension. -/
  k : ℕ

namespace JIdx

variable {S : Submonoid ℤ} (j : JIdx S)

instance : NeZero j.n := ⟨by have := j.two_le; omega⟩

/-- The source `A_j`. -/
abbrev A : Type := jSource.{u} (j.s : ℤ) j.n j.k

/-- The target `B_j`. -/
abbrev Bj : Type := jTarget.{u} (j.s : ℤ) j.n j.k

/-- The basepoint of `A_j`. -/
def aBase : A.{u} j := jSourceBase.{u} (j.s : ℤ) j.n j.k

/-- The basepoint of `B_j`. -/
def bjBase : Bj.{u} j := jTargetBase.{u} (j.s : ℤ) j.n j.k

/-- The member `j : A_j → B_j` of `J`. -/
def map : C(A.{u} j, Bj.{u} j) := jMap.{u} (j.s : ℤ) j.n j.k

theorem map_base : map.{u} j (aBase.{u} j) = bjBase.{u} j := jMap_base.{u} _ _ _

end JIdx

/-- **The generating set** `J`, as the family `j ↦ (j : A_j → B_j)`. -/
def J (S : Submonoid ℤ) : ∀ j : JIdx S, C(JIdx.A.{u} j, JIdx.Bj.{u} j) := fun j => JIdx.map.{u} j

/-! ### Locality in higher degrees -/

/-- **`S`-local in higher degrees**: for every `s ∈ S` and `n ≥ 2` (written `n + 2`), the `s`-th
power (multiplication by `s`) is bijective on `π_n(X, x)`. -/
def IsSLocalHigh (S : Submonoid ℤ) {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ s ∈ S, ∀ n : ℕ, Function.Bijective fun g : HomotopyGroup (Fin (n + 2)) X x => g ^ s

theorem isSLocalHigh_iff (S : Submonoid ℤ) {X : Type*} [TopologicalSpace X] (x : X) :
    IsSLocalHigh S x ↔ ∀ s ∈ S, ∀ (n : ℕ) [NeZero n], 2 ≤ n →
      Function.Bijective fun g : HomotopyGroup (Fin n) X x => g ^ s := by
  constructor
  · intro h s hs n _ hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact h s hs m
  · intro h s hs m
    exact h s hs (m + 2) (by omega)

/-! ### The one-step attachment `T` -/

section OneStep

variable (S : Submonoid ℤ) {X : Type u} [TopologicalSpace X] (x₀ : X)

/-- The cells of `T(X)`: a generator `j ∈ J` and a *nonzero* pointed map `a : A_j → X`. -/
abbrev CellIdx : Type u :=
  Σ j : JIdx S, {a : C(JIdx.A.{u} j, X) // a (JIdx.aBase.{u} j) = x₀ ∧
    a ≠ ContinuousMap.const _ x₀}

/-- The generating relation `j z ∼ a z` on `X ⊔ ⊔_{(j, a)} B_j`. -/
def TRel : X ⊕ (Σ c : CellIdx.{u} S x₀, JIdx.Bj.{u} c.1) →
    X ⊕ (Σ c : CellIdx.{u} S x₀, JIdx.Bj.{u} c.1) → Prop :=
  fun p q => ∃ (c : CellIdx.{u} S x₀) (z : JIdx.A.{u} c.1),
    p = Sum.inr ⟨c, J S c.1 z⟩ ∧ q = Sum.inl (c.2.1 z)

/-- **The one-step attachment** `T(X)`: one copy of `B_j` attached along every nonzero pointed
`a : A_j → X`, as the quotient of `X ⊔ ⊔_{(j, a)} B_j` (quotient topology). -/
abbrev T : Type u := Quot (TRel.{u} S x₀)

/-- The inclusion `X → T(X)`. -/
def tIncl : C(X, T.{u} S x₀) := ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- The cell `B_j → T(X)` indexed by `(j, a)`. -/
def tCell (c : CellIdx.{u} S x₀) : C(JIdx.Bj.{u} c.1, T.{u} S x₀) :=
  ⟨fun b => Quot.mk _ (Sum.inr ⟨c, b⟩),
    continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩

/-- The basepoint of `T(X)`. -/
def tBase : T.{u} S x₀ := tIncl.{u} S x₀ x₀

/-- The pushout square commutes: `cell_{(j,a)} ∘ j = incl ∘ a`. -/
theorem tCell_J (c : CellIdx.{u} S x₀) (z : JIdx.A.{u} c.1) :
    tCell.{u} S x₀ c (J S c.1 z) = tIncl.{u} S x₀ (c.2.1 z) :=
  Quot.sound ⟨c, z, rfl, rfl⟩

theorem tCell_comp_J (c : CellIdx.{u} S x₀) :
    (tCell.{u} S x₀ c).comp (J S c.1) = (tIncl.{u} S x₀).comp c.2.1 :=
  ContinuousMap.ext (tCell_J.{u} S x₀ c)

/-- The cells are pointed. -/
theorem tCell_base (c : CellIdx.{u} S x₀) :
    tCell.{u} S x₀ c (JIdx.bjBase.{u} c.1) = tBase.{u} S x₀ := by
  calc tCell.{u} S x₀ c (JIdx.bjBase.{u} c.1)
      = tCell.{u} S x₀ c (J S c.1 (JIdx.aBase.{u} c.1)) :=
        congrArg (tCell.{u} S x₀ c) (JIdx.map_base.{u} c.1).symm
    _ = tIncl.{u} S x₀ (c.2.1 (JIdx.aBase.{u} c.1)) := tCell_J.{u} S x₀ c _
    _ = tBase.{u} S x₀ := congrArg (tIncl.{u} S x₀) c.2.2.1

variable {W : Type*} [TopologicalSpace W]

/-- The map out of `T(X)` induced by compatible maps on `X` and on the cells. -/
def tDesc (g : C(X, W)) (h : ∀ c : CellIdx.{u} S x₀, C(JIdx.Bj.{u} c.1, W))
    (hc : ∀ (c : CellIdx.{u} S x₀) (z : JIdx.A.{u} c.1), h c (J S c.1 z) = g (c.2.1 z)) : C(T.{u} S x₀, W) :=
  ⟨Quot.lift (Sum.elim g fun p => h p.1 p.2) (by rintro _ _ ⟨c, z, rfl, rfl⟩; exact hc c z),
    continuous_quot_lift _ (g.continuous.sumElim (continuous_sigma fun c => (h c).continuous))⟩

theorem tDesc_incl (g : C(X, W)) (h : ∀ c : CellIdx.{u} S x₀, C(JIdx.Bj.{u} c.1, W))
    (hc : ∀ (c : CellIdx.{u} S x₀) (z : JIdx.A.{u} c.1), h c (J S c.1 z) = g (c.2.1 z)) (x : X) :
    tDesc.{u} S x₀ g h hc (tIncl.{u} S x₀ x) = g x := rfl

theorem tDesc_cell (g : C(X, W)) (h : ∀ c : CellIdx.{u} S x₀, C(JIdx.Bj.{u} c.1, W))
    (hc : ∀ (c : CellIdx.{u} S x₀) (z : JIdx.A.{u} c.1), h c (J S c.1 z) = g (c.2.1 z))
    (c : CellIdx.{u} S x₀) (b : JIdx.Bj.{u} c.1) :
    tDesc.{u} S x₀ g h hc (tCell.{u} S x₀ c b) = h c b := rfl

/-- Maps out of `T(X)` are determined on `X` and the cells. -/
theorem t_ext {φ ψ : C(T.{u} S x₀, W)} (hX : φ.comp (tIncl.{u} S x₀) = ψ.comp (tIncl.{u} S x₀))
    (hB : ∀ c, φ.comp (tCell.{u} S x₀ c) = ψ.comp (tCell.{u} S x₀ c)) : φ = ψ := by
  ext p
  induction p using Quot.ind with | mk p => ?_
  rcases p with x | ⟨c, b⟩
  · exact DFunLike.congr_fun hX x
  · exact DFunLike.congr_fun (hB c) b

/-- **The zero map already extends**: the constant map `A_j → X` at the basepoint extends over
`B_j` by the constant map, so omitting it from the cells changes no extension problem. -/
theorem zero_extends (j : JIdx S) :
    (ContinuousMap.const (JIdx.Bj.{u} j) x₀).comp (J S j) = ContinuousMap.const _ x₀ := rfl

/-- After one step, every pointed `a : A_j → X` (zero or not) extends over `B_j` through the
inclusion `X → T(X)`, by a pointed map. -/
theorem exists_extension (j : JIdx S) (a : C(JIdx.A.{u} j, X)) (ha : a (JIdx.aBase.{u} j) = x₀) :
    ∃ e : C(JIdx.Bj.{u} j, T.{u} S x₀), e.comp (J S j) = (tIncl.{u} S x₀).comp a ∧
      e (JIdx.bjBase.{u} j) = tBase.{u} S x₀ := by
  classical
  by_cases h0 : a = ContinuousMap.const _ x₀
  · subst h0
    exact ⟨ContinuousMap.const _ (tBase.{u} S x₀), rfl, rfl⟩
  · exact ⟨tCell.{u} S x₀ ⟨j, a, ha, h0⟩, tCell_comp_J.{u} S x₀ ⟨j, a, ha, h0⟩,
      tCell_base.{u} S x₀ ⟨j, a, ha, h0⟩⟩

/-- **Compact generation.** If `X` is a `k`-space, so is `T(X)`. -/
instance isGeneratedBy_T [IsGeneratedBy tests.{u} X] : IsGeneratedBy tests.{u} (T.{u} S x₀) :=
  inferInstance

end OneStep

/-! ### Pointed spaces, stages and `L_S` -/

/-- A pointed topological space in universe `u`. -/
structure PtSp : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  /-- The topology. -/
  [top : TopologicalSpace carrier]
  /-- The basepoint. -/
  base : carrier

attribute [instance] PtSp.top

section Stages

variable (S : Submonoid ℤ) (X : PtSp.{u})

/-- `T` on pointed spaces. -/
def tPt : PtSp.{u} := ⟨T.{u} S X.base, tBase.{u} S X.base⟩

/-- The stages `X_0 = X`, `X_{r+1} = T(X_r)`. -/
def stageSp : ℕ → PtSp.{u}
  | 0 => X
  | r + 1 => tPt.{u} S (stageSp r)

/-- The underlying space of the stage `X_r`. -/
abbrev Xr (r : ℕ) : Type u := (stageSp.{u} S X r).carrier

theorem stageSp_zero : stageSp.{u} S X 0 = X := rfl

theorem stageSp_succ (r : ℕ) : stageSp.{u} S X (r + 1) = tPt.{u} S (stageSp.{u} S X r) := rfl

/-- The inclusion `X_r → X_{r+1} = T(X_r)`. -/
def stageIncl (r : ℕ) : C(Xr.{u} S X r, Xr.{u} S X (r + 1)) := tIncl.{u} S (stageSp.{u} S X r).base

theorem stageIncl_base (r : ℕ) :
    stageIncl.{u} S X r (stageSp.{u} S X r).base = (stageSp.{u} S X (r + 1)).base := rfl

/-- Every stage of a `k`-space is a `k`-space. -/
theorem isGeneratedBy_Xr [IsGeneratedBy tests.{u} X.carrier] (r : ℕ) :
    IsGeneratedBy tests.{u} (Xr.{u} S X r) := by
  induction r with
  | zero => assumption
  | succ r ih => exact isGeneratedBy_T.{u} S (X := Xr.{u} S X r) (stageSp.{u} S X r).base

/-- **The localization** `L_S X = colim_{r < ω} X_r`: the ordinary sequential colimit, with the
quotient topology of `Σ r, X_r` (the weak final topology of the stages). -/
abbrev LS : Type u := Colim (stageIncl.{u} S X)

/-- The stage map `X_r → L_S X`. -/
def lsStage (r : ℕ) : C(Xr.{u} S X r, LS.{u} S X) := stage (stageIncl.{u} S X) r

/-- The basepoint of `L_S X`. -/
def lsBase : LS.{u} S X := lsStage.{u} S X 0 X.base

/-- `L_S X` as a pointed space. -/
def lsPt : PtSp.{u} := ⟨LS.{u} S X, lsBase.{u} S X⟩

/-- **The unit** `η_X : X → L_S X`, the actual inclusion of the zeroth stage. -/
def eta : C(X.carrier, LS.{u} S X) := lsStage.{u} S X 0

theorem eta_base : eta.{u} S X X.base = lsBase.{u} S X := rfl

/-- The stage maps are compatible with the inclusions. -/
theorem lsStage_comp_stageIncl (r : ℕ) :
    (lsStage.{u} S X (r + 1)).comp (stageIncl.{u} S X r) = lsStage.{u} S X r :=
  ContinuousMap.ext (stage_succ (stageIncl.{u} S X) r)

/-- The stage maps are pointed. -/
theorem lsStage_base (r : ℕ) : lsStage.{u} S X r (stageSp.{u} S X r).base = lsBase.{u} S X := by
  induction r with
  | zero => rfl
  | succ r ih => exact (stage_succ (stageIncl.{u} S X) r _).trans ih

/-- **Compact generation.** If `X` is a `k`-space, so is `L_S X`. -/
theorem isGeneratedBy_LS [IsGeneratedBy tests.{u} X.carrier] :
    IsGeneratedBy tests.{u} (LS.{u} S X) := by
  have := isGeneratedBy_Xr.{u} S X
  exact inferInstanceAs (IsGeneratedBy tests.{u} (Quotient (colimSetoid (stageIncl.{u} S X))))

end Stages

end StableAdams.ArithmeticFractureSquare.SphereDegree
