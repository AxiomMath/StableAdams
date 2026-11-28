module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Convex.StdSimplex
public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.LocalAtTarget
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# Geometric realization of simplicial spaces

For a simplicial space `X : SimplexCategoryᵒᵖ ⥤ TopCat.{u}` the realization `|X|` is the quotient
of `Σ n, X_n × Δ^n` (Mathlib's topological simplices `SimplexCategory.toTop.{u}`) by the face and
degeneracy identifications `(θ^* x, t) ∼ (x, θ_* t)`. When every `X_n` is a `k`-space, the domain
and the quotient are `k`-spaces (`Δ^n` is compact Hausdorff, so `X_n × Δ^n = X_n ×ₖ Δ^n`), so the
quotient is the realization formed in `k`-spaces.

* `Real X`, `Real.ι`, `Real.lift`, `Real.map`: the realization, its cells, maps out of it.
* `Real.contractibleSpace_of_extraDeg`: a simplicial space with an extra degeneracy has a
  contractible realization, by the explicit homotopy prepending the extra vertex with weight `s`.
* `continuous_kProd_real`: maps out of `A ×ₖ |X|` are continuous once they are on each
  `A ×ₖ (X_n × Δ^n)` (compact-test exponential law).
-/

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Simplicial unitInterval

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.Bar

/-! ### Topological simplices -/

/-- The topological `n`-simplex `Δ^n` (the carrier of `SimplexCategory.toTop.{u}.obj ⦋n⦌`). -/
abbrev Simp (n : ℕ) : Type u := ULift.{u} (stdSimplex ℝ (Fin (n + 1)))

/-- The barycentric coordinates of a point of `Δ^n`. -/
def Simp.coord {n : ℕ} (t : Simp.{u} n) : Fin (n + 1) → ℝ := (t.down : Fin (n + 1) → ℝ)

/-- The affine map `θ_* : Δ^m → Δ^n`. -/
def smap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (t : Simp.{u} m) : Simp.{u} n :=
  ⟨stdSimplex.map θ.toOrderHom t.down⟩

/-- The structure model `Convexity.StdSimplex ℝ M` of the standard simplex on a finite type is
homeomorphic to the set model `stdSimplex ℝ M`. -/
def toStdSimplexSet (M : Type*) [Fintype M] : Convexity.StdSimplex ℝ M ≃ₜ stdSimplex ℝ M where
  toFun w := ⟨w.weights, fun i ↦ w.weights_nonneg i, w.total_of_fintype⟩
  invFun x :=
    { weights := Finsupp.equivFunOnFinite.symm x.1
      nonneg := fun i ↦ by simpa using x.2.1 i
      total := by simpa [Finsupp.sum_fintype] using x.2.2 }
  left_inv w := by ext; simp
  right_inv x := by ext; simp
  continuous_toFun :=
    Continuous.subtype_mk (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous _
  continuous_invFun := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ M).continuous_iff]
    exact continuous_subtype_val.congr fun x ↦ by ext; simp

lemma toStdSimplexSet_map {M N : Type*} [Fintype M] [Fintype N] (f : M → N)
    (w : Convexity.StdSimplex ℝ M) :
    toStdSimplexSet N (Convexity.StdSimplex.map f w) = stdSimplex.map f (toStdSimplexSet M w) := by
  classical
  ext y
  change (Convexity.StdSimplex.map f w).weights y = _
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Convexity.StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum,
    Finset.sum_apply,
    ← Finset.sum_eq_of_subset (s₁ := {x | f x = y}) (by simp)
      _ (fun x _ hx ↦ Finsupp.single_eq_of_ne' (by simpa using hx))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain rfl : f x = y := by simpa using hx
  rw [Finsupp.single_eq_same]
  rfl

/-- `Δ^n` is homeomorphic to Mathlib's topological simplex `SimplexCategory.toTop.{u}.obj ⦋n⦌`. -/
def Simp.toTopHomeo (n : ℕ) : Simp.{u} n ≃ₜ SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  Homeomorph.ulift.trans ((toStdSimplexSet _).symm.trans Homeomorph.ulift.symm)

theorem smap_eq_toTop {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (t : Simp.{u} m) :
    Simp.toTopHomeo n (smap θ t) = SimplexCategory.toTop.{u}.map θ (Simp.toTopHomeo m t) := by
  apply ULift.down_injective
  apply (toStdSimplexSet _).injective
  change toStdSimplexSet _ ((toStdSimplexSet _).symm (stdSimplex.map θ.toOrderHom t.down)) =
    toStdSimplexSet _ (Convexity.StdSimplex.map θ ((toStdSimplexSet _).symm t.down))
  rw [toStdSimplexSet_map, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rfl

theorem smap_coord {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (t : Simp.{u} m) (j : Fin (n + 1)) :
    (smap θ t).coord j = ∑ i ∈ Finset.univ.filter (fun i => θ.toOrderHom i = j), t.coord i := by
  simp only [Simp.coord, smap, stdSimplex.map_coe]
  rw [FunOnFinite.linearMap_apply_apply]

theorem Simp.ext {n : ℕ} {s t : Simp.{u} n} (h : ∀ j, s.coord j = t.coord j) : s = t := by
  rcases s with ⟨s⟩; rcases t with ⟨t⟩
  congr 1
  exact Subtype.ext (funext h)

/-! ### `k`-spaces times locally compact Hausdorff spaces in any universe -/

/-- `X × T` is a `k`-space for a `k`-space `X` and a locally compact Hausdorff `T` in any
universe (through `ULift`). -/
theorem isGeneratedBy_prod_any {X : Type v} [TopologicalSpace X] [IsGeneratedBy tests.{u} X]
    (T : Type) [TopologicalSpace T] [LocallyCompactSpace T] [T2Space T] :
    IsGeneratedBy tests.{u} (X × T) := by
  have : LocallyCompactSpace (ULift.{u} T) :=
    (Homeomorph.ulift.{u} (X := T)).isOpenEmbedding.locallyCompactSpace
  have : IsGeneratedBy tests.{u} (X × ULift.{u} T) := isGeneratedBy_prod (X := X) (ULift.{u} T)
  exact ((Homeomorph.refl X).prodCongr Homeomorph.ulift).isQuotientMap.isGeneratedBy

/-- The product `T × X` form. -/
theorem isGeneratedBy_prod_any_left {X : Type v} [TopologicalSpace X] [IsGeneratedBy tests.{u} X]
    (T : Type) [TopologicalSpace T] [LocallyCompactSpace T] [T2Space T] :
    IsGeneratedBy tests.{u} (T × X) := by
  have : IsGeneratedBy tests.{u} (X × T) := isGeneratedBy_prod_any T
  exact (Homeomorph.prodComm X T).isQuotientMap.isGeneratedBy

/-! ### The realization -/

variable (X : SimplexCategoryᵒᵖ ⥤ TopCat.{u})

/-- The `n`-th space of a simplicial space. -/
abbrev Lev (n : ℕ) : Type u := X.obj (op ⦋n⦌)

/-- The simplicial operator `θ^* : X_n → X_m`. -/
abbrev op' {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Lev X n) : Lev X m := X.map θ.op x

/-- The domain `Σ n, X_n × Δ^n` of the realization. -/
abbrev Pre : Type u := Σ n : ℕ, Lev X n × Simp.{u} n

/-- The face and degeneracy identifications `(θ^* x, t) ∼ (x, θ_* t)`. -/
inductive Rel : Pre X → Pre X → Prop
  | mk {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Lev X n) (t : Simp.{u} m) :
      Rel ⟨m, (op' X θ x, t)⟩ ⟨n, (x, smap θ t)⟩

/-- **The geometric realization** `|X| = (Σ n, X_n × Δ^n) / ∼`, with the quotient topology. -/
def Real : Type u := Quot (Rel X)

instance : TopologicalSpace (Real X) := inferInstanceAs (TopologicalSpace (Quot (Rel X)))

namespace Real

variable {X}

/-- The quotient map. -/
def mk : Pre X → Real X := Quot.mk _

theorem isQuotientMap_mk : IsQuotientMap (mk (X := X)) := isQuotientMap_quot_mk

theorem continuous_mk : Continuous (mk (X := X)) := continuous_quot_mk

theorem mk_surjective : Function.Surjective (mk (X := X)) := Quot.mk_surjective

/-- The cell `(x, t) ↦ [x, t]` of a nondegenerate or degenerate simplex. -/
def ι (n : ℕ) (x : Lev X n) (t : Simp.{u} n) : Real X := mk ⟨n, (x, t)⟩

theorem continuous_ι (n : ℕ) : Continuous fun p : Lev X n × Simp.{u} n => ι n p.1 p.2 :=
  continuous_mk.comp (@continuous_sigmaMk ℕ (fun n => Lev X n × Simp.{u} n) _ n)

theorem ι_rel {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Lev X n) (t : Simp.{u} m) :
    ι m (op' X θ x) t = ι n x (smap θ t) :=
  Quot.sound (Rel.mk θ x t)

theorem ind {P : Real X → Prop} (h : ∀ n x t, P (ι n x t)) (z : Real X) : P z := by
  obtain ⟨⟨n, x, t⟩, rfl⟩ := mk_surjective z
  exact h n x t

/-- Maps out of the realization, from cellwise maps compatible with the identifications. -/
def lift {Z : Type*} (f : ∀ n, Lev X n → Simp.{u} n → Z)
    (hf : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Lev X n) (t : Simp.{u} m),
      f m (op' X θ x) t = f n x (smap θ t)) : Real X → Z :=
  Quot.lift (fun p => f p.1 p.2.1 p.2.2) fun _ _ h => by
    cases h with
    | mk θ x t => exact hf θ x t

@[simp] theorem lift_ι {Z : Type*} (f : ∀ n, Lev X n → Simp.{u} n → Z) (hf) (n : ℕ) (x : Lev X n)
    (t : Simp.{u} n) : lift f hf (ι n x t) = f n x t := rfl

theorem continuous_lift {Z : Type*} [TopologicalSpace Z] (f : ∀ n, Lev X n → Simp.{u} n → Z) (hf)
    (hc : ∀ n, Continuous fun p : Lev X n × Simp.{u} n => f n p.1 p.2) :
    Continuous (lift f hf) :=
  continuous_quot_lift _ (continuous_sigma fun n => hc n)

/-- The realization of a levelwise map commuting with the simplicial operators. -/
def map {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (g : ∀ n, Lev X n → Lev Y n)
    (hg : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Lev X n), g m (op' X θ x) = op' Y θ (g n x)) :
    Real X → Real Y :=
  lift (fun n x t => ι n (g n x) t) fun θ x t => by
    simp only [hg]
    exact ι_rel θ _ t

@[simp] theorem map_ι {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (g : ∀ n, Lev X n → Lev Y n) (hg)
    (n : ℕ) (x : Lev X n) (t : Simp.{u} n) : map g hg (ι n x t) = ι n (g n x) t := rfl

/-! ### `k`-space structure -/

theorem isGeneratedBy_pre [∀ n, IsGeneratedBy tests.{u} (Lev X n)] :
    IsGeneratedBy tests.{u} (Pre X) :=
  have : ∀ n, IsGeneratedBy tests.{u} (Lev X n × Simp.{u} n) := fun n =>
    isGeneratedBy_prod (Simp.{u} n)
  inferInstance

/-- The realization of a simplicial `k`-space is a `k`-space. -/
theorem isGeneratedBy [∀ n, IsGeneratedBy tests.{u} (Lev X n)] :
    IsGeneratedBy tests.{u} (Real X) :=
  have := isGeneratedBy_pre (X := X)
  isQuotientMap_mk.isGeneratedBy

end Real

/-! ### Maps out of `A ×ₖ |X|` -/

section KProd

variable {X}

/-- Maps out of `A ×ₖ (Σ i, P i)` for `k`-spaces `P i` are continuous once they are on each
`A ×ₖ P i`. -/
theorem continuous_kProd_sigma {A : Type v} [TopologicalSpace A] {ι : Type w} {P : ι → Type x}
    [∀ i, TopologicalSpace (P i)] [∀ i, IsGeneratedBy tests.{u} (P i)] {Z : Type*}
    [TopologicalSpace Z] (g : kProd.{u} A (Σ i, P i) → Z)
    (hg : ∀ i, Continuous fun p : kProd.{u} A (P i) =>
      g (WithGeneratedByTopology.equiv.symm ((WithGeneratedByTopology.equiv p).1,
        ⟨i, (WithGeneratedByTopology.equiv p).2⟩))) : Continuous g := by
  have hgen : ∀ x : Σ i, P i, ContinuousGeneratedBy tests.{u}
      (fun a : A => g (WithGeneratedByTopology.equiv.symm (a, x))) := by
    rintro ⟨i, y⟩
    exact (WithGeneratedByTopology.equiv (expEquiv (A := A) (T := P i) ⟨_, hg i⟩ y)).2
  let G : (Σ i, P i) → kHom.{u} A Z := fun x => WithGeneratedByTopology.equiv.symm ⟨_, hgen x⟩
  have hG : Continuous G := by
    refine continuous_sigma fun i => ?_
    exact (expEquiv (A := A) (T := P i) ⟨_, hg i⟩).continuous
  exact ((expEquiv (A := A) (T := Σ i, P i)).symm ⟨G, hG⟩).continuous

/-- Maps out of `A ×ₖ |X|`, for a simplicial `k`-space `X`, are continuous once they are on each
`A ×ₖ (X_n × Δ^n)`. -/
theorem continuous_kProd_real {A : Type v} [TopologicalSpace A]
    [∀ n, IsGeneratedBy tests.{u} (Lev X n)] {Z : Type*} [TopologicalSpace Z]
    (g : kProd.{u} A (Real X) → Z)
    (hg : ∀ n, Continuous fun p : kProd.{u} A (Lev X n × Simp.{u} n) =>
      g (WithGeneratedByTopology.equiv.symm ((WithGeneratedByTopology.equiv p).1,
        Real.ι n (WithGeneratedByTopology.equiv p).2.1 (WithGeneratedByTopology.equiv p).2.2))) :
    Continuous g := by
  have := Real.isGeneratedBy_pre (X := X)
  have := Real.isGeneratedBy (X := X)
  have hq := isQuotientMap_kProdMap_id_left (T := A)
    (q := ⟨Real.mk (X := X), Real.continuous_mk⟩) Real.isQuotientMap_mk
  rw [hq.continuous_iff]
  have : ∀ n, IsGeneratedBy tests.{u} (Lev X n × Simp.{u} n) := fun n =>
    isGeneratedBy_prod (Simp.{u} n)
  exact continuous_kProd_sigma (P := fun n => Lev X n × Simp.{u} n) _ hg

end KProd

/-! ### Maps out of open subsets of the realization -/

section OpenSubset

variable {X}

/-- A map out of an open subset `S ⊆ |X|` is continuous once it is continuous on each open cell
piece `{(x, t) | [x, t] ∈ S} ⊆ X_n × Δ^n`: the realization restricted over an open set is still a
quotient. -/
theorem Real.continuous_of_isOpen {S : Set (Real X)} (hS : IsOpen S) {Z : Type*}
    [TopologicalSpace Z] (f : S → Z)
    (hf : ∀ n, Continuous fun p : {p : Lev X n × Simp.{u} n // ι n p.1 p.2 ∈ S} =>
      f ⟨ι n p.1.1 p.1.2, p.2⟩) : Continuous f := by
  have hq := Real.isQuotientMap_mk.restrictPreimage_isOpen hS
  rw [hq.continuous_iff, continuous_iff_continuousAt]
  rintro ⟨⟨n, p⟩, hp⟩
  have hj : IsOpenEmbedding ((Real.mk ⁻¹' S).restrictPreimage
      (@Sigma.mk ℕ (fun n => Lev X n × Simp.{u} n) n)) :=
    Set.restrictPreimage_isOpenEmbedding _ IsOpenEmbedding.sigmaMk
  have : ((Real.mk ⁻¹' S).restrictPreimage (@Sigma.mk ℕ (fun n => Lev X n × Simp.{u} n) n))
      ⟨p, hp⟩ = ⟨⟨n, p⟩, hp⟩ := rfl
  rw [← this, ← hj.continuousAt_iff]
  exact (hf n).continuousAt

end OpenSubset

/-! ### Extra degeneracies and contractibility -/

section ExtraDeg

/-- `θ⁺ : ⦋m+1⦌ → ⦋n+1⦌`, `0 ↦ 0`, `i + 1 ↦ θ(i) + 1`. -/
def shiftFun {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) : Fin (m + 2) → Fin (n + 2) :=
  Fin.cases 0 fun i => (f i).succ

theorem shiftFun_monotone {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : Monotone f) :
    Monotone (shiftFun f) := by
  intro a b hab
  induction a using Fin.cases with
  | zero => exact Fin.zero_le _
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (by simp)
    | succ b =>
      simp only [shiftFun, Fin.cases_succ, Fin.succ_le_succ_iff]
      exact hf (Fin.succ_le_succ_iff.1 hab)

/-- The shifted operator `θ⁺`. -/
def shift {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom ⟨shiftFun θ.toOrderHom, shiftFun_monotone θ.toOrderHom.monotone⟩

@[simp] theorem shift_zero {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : (shift θ).toOrderHom 0 = 0 := rfl

@[simp] theorem shift_succ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (shift θ).toOrderHom i.succ = (θ.toOrderHom i).succ := rfl

/-- The vertex `0 : ⦋0⦌ → ⦋n⦌`. -/
def vert0 (n : ℕ) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨fun _ => 0, monotone_const⟩

/-- The point of `Δ^0`. -/
def Simp.pt : Simp.{u} 0 := ⟨stdSimplex.vertex 0⟩

/-- The cone coordinates `(s, (1 - s) t) ∈ Δ^{n+1}` for `t ∈ Δ^n`. -/
def cone {n : ℕ} (s : I) (t : Simp.{u} n) : Simp.{u} (n + 1) :=
  ⟨⟨Fin.cons (s : ℝ) fun i => (1 - s) * t.coord i, by
    refine ⟨fun j => ?_, ?_⟩
    · induction j using Fin.cases with
      | zero => exact s.2.1
      | succ j =>
        simp only [Fin.cons_succ]
        exact mul_nonneg (sub_nonneg.2 s.2.2) (t.down.2.1 j)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum]
      have : ∑ i, t.coord i = 1 := t.down.2.2
      rw [this]
      ring⟩⟩

@[simp] theorem cone_coord_zero {n : ℕ} (s : I) (t : Simp.{u} n) : (cone s t).coord 0 = s := rfl

@[simp] theorem cone_coord_succ {n : ℕ} (s : I) (t : Simp.{u} n) (j : Fin (n + 1)) :
    (cone s t).coord j.succ = (1 - s) * t.coord j := rfl

theorem continuous_cone (n : ℕ) : Continuous fun p : I × Simp.{u} n => cone p.1 p.2 := by
  refine continuous_uliftUp.comp (Continuous.subtype_mk (continuous_pi fun j => ?_) _)
  have ht : ∀ i, Continuous fun p : I × Simp.{u} n => p.2.coord i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))
  induction j using Fin.cases with
  | zero => exact continuous_subtype_val.comp continuous_fst
  | succ j =>
    simp only [Fin.cons_succ]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (ht j)

theorem smap_shift_cone {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : I) (t : Simp.{u} m) :
    smap (shift θ) (cone s t) = cone s (smap θ t) := by
  refine Simp.ext fun j => ?_
  rw [smap_coord, Finset.sum_filter, Fin.sum_univ_succ]
  induction j using Fin.cases with
  | zero =>
    simp only [shift_zero, ite_true, cone_coord_zero, shift_succ, Fin.succ_ne_zero, ite_false,
      Finset.sum_const_zero, add_zero]
  | succ j =>
    simp only [shift_zero, (Fin.succ_ne_zero j).symm, ite_false, zero_add, shift_succ,
      Fin.succ_inj, cone_coord_succ, smap_coord, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

theorem cone_zero {n : ℕ} (t : Simp.{u} n) : cone 0 t = smap (SimplexCategory.δ 0) t := by
  refine Simp.ext fun j => ?_
  rw [smap_coord, Finset.sum_filter]
  have hδ : ∀ i : Fin (n + 1), (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom i = i.succ :=
    fun i => rfl
  simp only [hδ]
  induction j using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ j =>
    simp only [cone_coord_succ, Set.Icc.coe_zero, sub_zero, one_mul, Fin.succ_inj]
    rw [Finset.sum_ite_eq']
    simp

theorem cone_one {n : ℕ} (t : Simp.{u} n) : cone 1 t = smap (vert0 (n + 1)) Simp.pt := by
  refine Simp.ext fun j => ?_
  rw [smap_coord, Finset.sum_filter]
  have hv : ∀ i : Fin 1, (vert0 (n + 1)).toOrderHom i = 0 := fun _ => rfl
  simp only [hv]
  induction j using Fin.cases with
  | zero => rw [cone_coord_zero]; simp [Simp.pt, Simp.coord]
  | succ j =>
    rw [cone_coord_succ]
    have : ¬ (0 : Fin (n + 2)) = j.succ := (Fin.succ_ne_zero j).symm
    simp [this]

variable {X}

/-- **A simplicial space with an extra degeneracy has a contractible realization.** The data:
continuous `S : X_n → X_{n+1}` with `S θ^* = (θ⁺)^* S`, `d₀ S = id`, and a point `x₀ ∈ X_0` with
`(vertex 0)^* S x = x₀`. The contraction prepends the extra vertex with weight `s`:
`[x, t] ↦ [S x, (s, (1 - s) t)]`. -/
theorem Real.contractibleSpace_of_extraDeg (S : ∀ n, Lev X n → Lev X (n + 1))
    (hS : ∀ n, Continuous (S n))
    (hSθ : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Lev X n), S m (op' X θ x) = op' X (shift θ) (S n x))
    (hd0 : ∀ n (x : Lev X n), op' X (SimplexCategory.δ 0) (S n x) = x) (x₀ : Lev X 0)
    (hv : ∀ n (x : Lev X n), op' X (vert0 (n + 1)) (S n x) = x₀) : ContractibleSpace (Real X) := by
  let h₀ : I → Real X → Real X := fun s => Real.lift (fun n x t => Real.ι (n + 1) (S n x) (cone s t))
    fun θ x t => by
      rw [hSθ, Real.ι_rel, smap_shift_cone]
  have hcont : Continuous fun p : I × Real X => h₀ p.1 p.2 := by
    refine Real.isQuotientMap_mk.continuous_lift_prod_right
      (g := fun p : I × Real X => h₀ p.1 p.2) ?_
    let F : (Σ n, (Lev X n × Simp.{u} n) × I) → Real X := fun q =>
      Real.ι (q.1 + 1) (S q.1 q.2.1.1) (cone q.2.2 q.2.1.2)
    have hF : Continuous F := continuous_sigma fun n =>
      (Real.continuous_ι (n + 1)).comp (((hS n).comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_cone n).comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    have : (fun p : I × Pre X => h₀ p.1 (Real.mk p.2)) =
        F ∘ Homeomorph.sigmaProdDistrib ∘ Prod.swap := by
      funext ⟨s, n, x, t⟩
      rfl
    rw [this]
    exact hF.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
  have : Nonempty (Real X) := ⟨Real.ι 0 x₀ Simp.pt⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨Real.ι 0 x₀ Simp.pt, ⟨⟨⟨fun p => h₀ p.1 p.2, hcont⟩, fun z => ?_, fun z => ?_⟩⟩⟩
  · induction z using Real.ind with
    | h n x t =>
      change Real.ι (n + 1) (S n x) (cone 0 t) = Real.ι n x t
      rw [cone_zero, ← Real.ι_rel, hd0]
  · induction z using Real.ind with
    | h n x t =>
      change Real.ι (n + 1) (S n x) (cone 1 t) = Real.ι 0 x₀ Simp.pt
      rw [cone_one, ← Real.ι_rel, hv]

end ExtraDeg

end StableAdams.ArithmeticFractureSquare.Bar
