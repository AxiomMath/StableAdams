module

public import StableAdams.Topology.Grassmannian.PaddedUnion
public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Diagram
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The orthogonal-projection Γ-space (the geometric all-arity direct sum on `∐ₙ G∞(n)`)

The fixed finite-pointed model of a unital coherent commutative object on `M = ∐ₙ G∞(n)`: `𝐤` goes to the space of
`k`-tuples of mutually orthogonal finite-rank orthogonal projections of `ℂ^∞`, and a based map `f : 𝐤 → 𝐥` acts by
summing over fibres, `(f_* P)_j = ∑_{f(i)=j} P_i`. All arities, permutations, folds, the empty input, the zero
projection and every substitution law are the functoriality of this strict functor; no block sum and hence no ambient
padding choice is involved.

* `OrthStage X N`: tuples of mutually orthogonal star projections in `M_N(ℂ)` (vanishing at the basepoint), with
  the subspace topology; `padO` pads them to `ℕ × ℕ`; **`Orth X := ⋃_N OrthStage X N`** with the union topology;
* `isStarProjection_sum`: a finite sum of mutually orthogonal star projections is a star projection;
* `pushStage f`, stagewise `MonoidGamma.push` (`padO_pushStage`); **`pushOrth f : Orth X → Orth Y`**,
  continuous, with `pushOrth_id`, `pushOrth_comp`, `pushOrth_zero`;
* `orthTop : FinPt ⥤ PtTop` and **`orthGamma : GammaSpace.{0}`**, the pointed singular complex of `orthTop`
  (reduced: `Orth 𝟎` is a point).
-/

noncomputable section

open CategoryTheory Matrix Topology Finset StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Orthogonal sums of star projections -/

theorem isStarProjection_sum {ι : Type*} {N : ℕ} (S : Finset ι) (P : ι → Matrix (Fin N) (Fin N) ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : ∀ i j, i ≠ j → P i * P j = 0) :
    IsStarProjection (∑ i ∈ S, P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsStarProjection.zero (Matrix (Fin N) (Fin N) ℂ)
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine (hP a).add ih ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => horth a j (fun h => ha (h ▸ hj))

theorem sum_mul_sum_eq_zero {ι : Type*} {N : ℕ} (S T : Finset ι) (P : ι → Matrix (Fin N) (Fin N) ℂ)
    (horth : ∀ i j, i ≠ j → P i * P j = 0) (hST : Disjoint S T) :
    (∑ i ∈ S, P i) * (∑ j ∈ T, P j) = 0 := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => horth i j ?_
  rintro rfl
  exact Finset.disjoint_left.1 hST hi hj

/-! ### Padding -/

/-- A square matrix padded by zeros. -/
def padM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℕ → ℕ → ℂ := fun i j =>
  if h : i < N then (if h' : j < N then A ⟨i, h⟩ ⟨j, h'⟩ else 0) else 0

/-- Padding as an additive map. -/
def padHom (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →+ (ℕ → ℕ → ℂ) where
  toFun := padM
  map_zero' := by funext i j; simp [padM]
  map_add' A B := by
    funext i j
    simp only [padM, Pi.add_apply]
    split_ifs <;> simp

theorem continuous_padM (N : ℕ) : Continuous (padM : Matrix (Fin N) (Fin N) ℂ → ℕ → ℕ → ℂ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold padM
  split_ifs
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const
  · exact continuous_const

/-! ### The stages -/

/-- Tuples of mutually orthogonal star projections in `M_N(ℂ)`, vanishing at the basepoint. -/
def OrthSet (X : FinPt) (N : ℕ) : Set (X.Elt → Matrix (Fin N) (Fin N) ℂ) :=
  {A | A 0 = 0 ∧ (∀ s, IsStarProjection (A s)) ∧ ∀ s t, s ≠ t → A s * A t = 0}

/-- The stage `N`. -/
abbrev OrthStage (X : FinPt) (N : ℕ) : Type := ↥(OrthSet X N)

/-- The padded tuple. -/
def padO (X : FinPt) (N : ℕ) (A : OrthStage X N) : X.Elt → ℕ → ℕ → ℂ := fun s => padM (A.1 s)

theorem continuous_padO (X : FinPt) (N : ℕ) : Continuous (padO X N) :=
  continuous_pi fun s => (continuous_padM N).comp ((continuous_apply s).comp continuous_subtype_val)

/-- **The space of orthogonal finite-rank projection tuples** `Orth X = ⋃_N OrthStage X N`. -/
abbrev Orth (X : FinPt) : Type := Union.Un (X := fun N => OrthStage X N) (padO X)

/-- The stage map. -/
abbrev stgO (X : FinPt) (N : ℕ) : OrthStage X N → Orth X := Union.stg (X := fun N => OrthStage X N) (padO X) N

instance (X : FinPt) : T2Space (Orth X) := Union.t2_Un _ (continuous_padO X)

/-- An orthogonal tuple as a vector of the additive monoid `ℕ → ℕ → ℂ`. -/
def toVec {X : FinPt} (z : Orth X) : MonoidGamma.Vec (ℕ → ℕ → ℂ) X :=
  ⟨z.1, by
    obtain ⟨N, A, h⟩ := z.2
    rw [← h]
    change padM (A.1 0) = 0
    rw [A.2.1]
    exact (padHom N).map_zero⟩

/-! ### Pushforward -/

/-- Pushforward on a stage: sum over fibres. -/
def pushStage {X Y : FinPt} (f : X ⟶ Y) {N : ℕ} (A : OrthStage X N) : OrthStage Y N :=
  ⟨fun s => if s = 0 then 0 else ∑ t ∈ univ.filter (fun t => f.toFun t = s), A.1 t, by
    refine ⟨by simp, fun s => ?_, fun s s' hss' => ?_⟩
    · by_cases hs : s = 0
      · simpa [hs] using IsStarProjection.zero (Matrix (Fin N) (Fin N) ℂ)
      · simp only [hs, ↓reduceIte]
        exact isStarProjection_sum _ _ A.2.2.1 A.2.2.2
    · by_cases hs : s = 0
      · simp [hs]
      · by_cases hs' : s' = 0
        · simp [hs']
        · simp only [hs, hs', ↓reduceIte]
          refine sum_mul_sum_eq_zero _ _ _ A.2.2.2 ?_
          refine Finset.disjoint_left.2 fun t ht ht' => hss' ?_
          simp only [mem_filter, mem_univ, true_and] at ht ht'
          rw [← ht, ← ht']⟩

theorem padO_pushStage {X Y : FinPt} (f : X ⟶ Y) {N : ℕ} (A : OrthStage X N) :
    padO Y N (pushStage f A) = (MonoidGamma.push f ⟨padO X N A, by
      change padM (A.1 0) = 0; rw [A.2.1]; exact (padHom N).map_zero⟩).1 := by
  funext s
  by_cases hs : s = 0
  · simp only [padO, pushStage, hs, ↓reduceIte, MonoidGamma.push]
    exact (padHom N).map_zero
  · rw [MonoidGamma.push_apply_ne _ _ hs]
    simp only [padO, pushStage, hs, ↓reduceIte]
    exact map_sum (padHom N) _ _

theorem continuous_pushStage {X Y : FinPt} (f : X ⟶ Y) (N : ℕ) :
    Continuous (pushStage f : OrthStage X N → OrthStage Y N) := by
  refine Continuous.subtype_mk (continuous_pi fun s => ?_) _
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]; exact continuous_const
  · simp only [hs, ↓reduceIte]
    exact continuous_finsetSum _ fun t _ => (continuous_apply t).comp continuous_subtype_val

/-- **The pushforward of orthogonal tuples** along a based map. -/
def pushOrth {X Y : FinPt} (f : X ⟶ Y) (z : Orth X) : Orth Y :=
  ⟨(MonoidGamma.push f (toVec z)).1, by
    obtain ⟨N, A, h⟩ := z.2
    refine ⟨N, pushStage f A, ?_⟩
    rw [padO_pushStage]
    congr 2
    exact Subtype.ext h⟩

theorem pushOrth_stg {X Y : FinPt} (f : X ⟶ Y) {N : ℕ} (A : OrthStage X N) :
    pushOrth f (stgO X N A) = stgO Y N (pushStage f A) := by
  apply Subtype.ext
  change (MonoidGamma.push f (toVec (stgO X N A))).1 = padO Y N (pushStage f A)
  rw [padO_pushStage]
  rfl

theorem continuous_pushOrth {X Y : FinPt} (f : X ⟶ Y) : Continuous (pushOrth f : Orth X → Orth Y) :=
  Union.continuous_of_stg _ fun N => by
    have : pushOrth f ∘ stgO X N = stgO Y N ∘ pushStage f := funext (pushOrth_stg f)
    rw [this]
    exact (Union.continuous_stg _ N).comp (continuous_pushStage f N)

theorem pushOrth_id {X : FinPt} (z : Orth X) : pushOrth (𝟙 X) z = z :=
  Subtype.ext (congrArg (fun v : MonoidGamma.Vec (ℕ → ℕ → ℂ) X => v.1) (MonoidGamma.push_id (toVec z)))

theorem pushOrth_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (z : Orth X) :
    pushOrth (f ≫ g) z = pushOrth g (pushOrth f z) :=
  Subtype.ext (congrArg (fun v : MonoidGamma.Vec (ℕ → ℕ → ℂ) Z => v.1) (MonoidGamma.push_comp f g (toVec z)))

/-! ### The basepoint and the Γ-space -/

/-- The zero tuple (at stage `0`). -/
def zeroStage (X : FinPt) : OrthStage X 0 :=
  ⟨fun _ => 0, rfl, fun _ => IsStarProjection.zero _, fun _ _ _ => by simp⟩

/-- **The zero tuple.** -/
def orthZero (X : FinPt) : Orth X := stgO X 0 (zeroStage X)

theorem orthZero_val (X : FinPt) : (orthZero X).1 = fun _ => 0 :=
  funext fun _ => (padHom 0).map_zero

theorem pushOrth_zero {X Y : FinPt} (f : X ⟶ Y) : pushOrth f (orthZero X) = orthZero Y := by
  apply Subtype.ext
  rw [orthZero_val]
  funext s
  by_cases hs : s = 0
  · simp [pushOrth, MonoidGamma.push, hs]
  · change (MonoidGamma.push f (toVec (orthZero X))).1 s = 0
    rw [MonoidGamma.push_apply_ne _ _ hs]
    exact Finset.sum_eq_zero fun t _ => congrFun (orthZero_val X) t

/-- **The pointed topological functor** `𝐤 ↦ (Orth 𝐤, 0)`. -/
def orthTop : FinPt ⥤ PtTop.{0} where
  obj X := ⟨TopCat.of (Orth X), orthZero X⟩
  map f := ⟨⟨pushOrth f, continuous_pushOrth f⟩, pushOrth_zero f⟩
  map_id X := PtTop.hom_ext (ContinuousMap.ext fun z => pushOrth_id z)
  map_comp f g := PtTop.hom_ext (ContinuousMap.ext fun z => pushOrth_comp f g z)

theorem subsingleton_orth_zero : Subsingleton (Orth (FinPt.of 0)) :=
  ⟨fun z w => Subtype.ext (funext fun s => by
    have hz : z.1 0 = 0 := (toVec z).2
    have hw : w.1 0 = 0 := (toVec w).2
    rw [Subsingleton.elim s 0, hz, hw])⟩

/-- **The orthogonal-projection Γ-space** (pointed singular complex of `orthTop`). -/
def orthGamma : GammaSpace.{0} where
  obj := orthTop ⋙ PtTop.singFunctor
  property K := by
    have := subsingleton_orth_zero
    constructor
    intro σ τ
    apply ((TopCat.of (Orth (FinPt.of 0))).toSSetObjEquiv K).injective
    exact ContinuousMap.ext fun _ => Subsingleton.elim _ _

theorem orthGamma_obj (X : FinPt) : orthGamma.obj.obj X = PtTop.sing (orthTop.obj X) := rfl

theorem orthGamma_map {X Y : FinPt} (f : X ⟶ Y) : orthGamma.obj.map f = PtTop.singMap (orthTop.map f) := rfl

end StableAdams.ConnectiveComplexKTheory.KGeom
