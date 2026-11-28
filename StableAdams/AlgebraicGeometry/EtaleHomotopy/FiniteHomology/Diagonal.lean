module

public import StableAdams.Algebra.Homology.TotalComplex.StaircaseFiniteImage
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.FiniteHomology.ProFiniteDimensional
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Algebra.Homology.EilenbergZilber.CochainRetract
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pro-finite-dimensionality of a diagonal from that of the columns

Let `A : J ⥤ Bis` be a diagram of bisimplicial sets and `k` a finite field.

**`proFinDim_diag_of_columns`**: if every column `A ⋙ colF p` has pro-finite-dimensional homology
(`ProFinDim`) in every degree, so does the diagonal `A ⋙ diagF`, in every degree.

* `finiteDimensional_range_dualMap_iff`: a linear map has finite-dimensional range iff its
  transpose does (`range T* ≃ (range T)*`); `finiteDimensional_range_Hmap_iff`: so the cohomology
  map `ConstCoh.Hmap` of a map of simplicial sets has finite-dimensional range iff its homology map
  `HHmap` does.
* `CFin k F n`: the concrete cochain form, every cocycle restricting modulo a coboundary into a
  finite set; `cFin_of_proFinDim` (finite `k`) and `proFinDim_of_cFin`.
* `colFin_of_cFin`: the concrete form for the columns is the column condition `ColFin` of the
  cochain double complex; `cFin_diag_of_totFin`: the total finite-image condition (`totFin`, the
  staircase) gives the concrete form for the diagonal, through the Eilenberg–Zilber retract
  `AW^* ∇^* = id - η^* δ - δ η^*`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

section duality

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **A linear map has finite-dimensional range iff its transpose does.** -/
theorem finiteDimensional_range_dualMap_iff (T : V →ₗ[K] W) :
    FiniteDimensional K (LinearMap.range T.dualMap) ↔ FiniteDimensional K (LinearMap.range T) := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  let e : Module.Dual K (LinearMap.range T) ≃ₗ[K] (LinearMap.ker T).dualAnnihilator :=
    T.quotKerEquivRange.dualMap.trans (Submodule.dualQuotEquivDualAnnihilator _)
  constructor
  · intro h
    have : Module.Finite K (Module.Dual K (LinearMap.range T)) := Module.Finite.equiv e.symm
    exact Module.finite_dual_iff K |>.1 this
  · intro h
    exact Module.Finite.equiv e

end duality

variable {k : Type} [Field k]

/-- **The cohomology map has finite-dimensional range iff the homology map does.** -/
theorem finiteDimensional_range_Hmap_iff {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    FiniteDimensional k (LinearMap.range (ConstCoh.Hmap k f n)) ↔
      FiniteDimensional k (LinearMap.range (HHmap k f n)) := by
  have key : (dualE X n).toLinearMap ∘ₗ ConstCoh.Hmap k f n =
      (HHmap k f n).dualMap ∘ₗ (dualE Y n).toLinearMap :=
    LinearMap.ext fun d => LinearMap.ext fun c => dualE_natural f n d c
  have h1 : LinearMap.range ((HHmap k f n).dualMap ∘ₗ (dualE Y n).toLinearMap) =
      LinearMap.range (HHmap k f n).dualMap :=
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
  have h2 : LinearMap.range ((dualE X n).toLinearMap ∘ₗ ConstCoh.Hmap k f n) =
      (LinearMap.range (ConstCoh.Hmap k f n)).map (dualE X n).toLinearMap :=
    LinearMap.range_comp _ _
  rw [← finiteDimensional_range_dualMap_iff (HHmap k f n), ← h1, ← key, h2]
  let e := Submodule.equivMapOfInjective _ (dualE X n).injective (LinearMap.range (ConstCoh.Hmap k f n))
  exact ⟨fun h => Module.Finite.equiv e, fun h => Module.Finite.equiv e.symm⟩

open SheafCech StableAdams.ArithmeticFractureSquare.FieldDuality

/-- Simplicial coboundaries (zero in degree `0`). -/
def SB (S : SSet.{0}) (n : ℕ) (x : S.obj (op (SimplexCategory.mk n)) → k) : Prop :=
  match n, x with
  | 0, x => x = 0
  | m + 1, x => ∃ z, x = simpD k S m z

variable (k) in
/-- **The concrete finite-image condition** for a diagram of simplicial sets. -/
def CFin {J : Type*} [Category J] (F : J ⥤ SSet.{0}) (n : ℕ) : Prop :=
  ∀ j : J, ∃ (j' : J) (f : j' ⟶ j) (T : Set ((F.obj j') _⦋n⦌ → k)), T.Finite ∧
    ∀ φ : (F.obj j) _⦋n⦌ → k, simpD k _ n φ = 0 →
      ∃ t ∈ T, SB (F.obj j') n (precompK k ((F.map f).app _) φ - t)

variable {J : Type*} [Category J]

/-- The simplicial cochain differential squares to zero. -/
lemma simpD_simpD (S : SSet.{0}) (m : ℕ) (z : S _⦋m⦌ → k) :
    simpD k S (m + 1) (simpD k S m z) = 0 := by
  obtain ⟨φ, rfl⟩ := (cochainFunEquiv k S m).surjective z
  rw [← cochainFunEquiv_pull, ← cochainFunEquiv_pull]
  have : pull (dIn (simpC k S) (m + 1)) (pull (dIn (simpC k S) m) φ) = 0 := by
    apply Cochain.toLin.injective
    refine LinearMap.ext fun v => ?_
    rw [pull_apply, pull_apply, map_zero, LinearMap.zero_apply]
    have h := congrArg (fun g => ModuleCat.Hom.hom g v) ((simpC k S).d_comp_d (m + 2) (m + 1) m)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    change Cochain.toLin φ ((simpC k S).d (m + 1) m ((simpC k S).d (m + 2) (m + 1) v)) = 0
    rw [h, map_zero]
  rw [this, map_zero]

lemma simpD_precompK_of_cocycle {S' S : SSet.{0}} (h : S' ⟶ S) (n : ℕ) {φ : S _⦋n⦌ → k}
    (hφ : simpD k S n φ = 0) : simpD k S' n (precompK k (h.app _) φ) = 0 := by
  rw [← simpD_naturality, hφ, map_zero]

/-- **`ProFinDim` gives the concrete finite-image condition**, over a finite field. -/
theorem cFin_of_proFinDim [Finite k] {F : J ⥤ SSet.{0}} {n : ℕ} (h : ProFinDim k F n) :
    CFin k F n := by
  intro j
  obtain ⟨j', f, hfd⟩ := h j
  have hfd' : FiniteDimensional k (LinearMap.range (ConstCoh.Hmap k (F.map f) n)) :=
    (finiteDimensional_range_Hmap_iff _ _).2 hfd
  have : Finite (LinearMap.range (ConstCoh.Hmap k (F.map f) n)) := Module.finite_of_finite k
  cases n with
  | zero =>
    choose rep hrep using fun c : ConstCoh.H k (F.obj j') 0 => cls0_surj c
    refine ⟨j', f, Set.range fun c : LinearMap.range (ConstCoh.Hmap k (F.map f) 0) => (rep c.1).1,
      Set.finite_range _, fun φ hφ => ⟨_, ⟨⟨_, ⟨cls0 ⟨φ, hφ⟩, rfl⟩⟩, rfl⟩, ?_⟩⟩
    have h1 := (hrep (ConstCoh.Hmap k (F.map f) 0 (cls0 ⟨φ, hφ⟩))).trans (Hmap_cls0 _ _)
    change precompK k ((F.map f).app _) φ - (rep _).1 = 0
    rw [cls0_inj h1]
    exact sub_self _
  | succ m =>
    choose rep hrep using fun c : ConstCoh.H k (F.obj j') (m + 1) => cls_surj c
    refine ⟨j', f, Set.range fun c : LinearMap.range (ConstCoh.Hmap k (F.map f) (m + 1)) =>
      (rep c.1).1, Set.finite_range _, fun φ hφ => ⟨_, ⟨⟨_, ⟨cls ⟨φ, hφ⟩, rfl⟩⟩, rfl⟩, ?_⟩⟩
    have h1 := (hrep (ConstCoh.Hmap k (F.map f) (m + 1) (cls ⟨φ, hφ⟩))).trans (Hmap_cls _ _)
    obtain ⟨z, hz⟩ := (cls_eq_iff _ _).1 h1.symm
    refine ⟨-z, ?_⟩
    change precompK k ((F.map f).app _) φ - (rep _).1 = _
    rw [hz, map_neg]
    change precompK k ((F.map f).app _) φ - (precompK k ((F.map f).app _) φ + _) = _
    abel

/-- **The concrete finite-image condition gives `ProFinDim`.** -/
theorem proFinDim_of_cFin {F : J ⥤ SSet.{0}} {n : ℕ} (h : CFin k F n) : ProFinDim k F n := by
  classical
  intro j
  obtain ⟨j', f, T, hT, hT'⟩ := h j
  refine ⟨j', f, (finiteDimensional_range_Hmap_iff _ _).1 ?_⟩
  cases n with
  | zero =>
    let g : ((F.obj j') _⦋0⦌ → k) → ConstCoh.H k (F.obj j') 0 := fun t =>
      if ht : simpD k _ 0 t = 0 then cls0 ⟨t, ht⟩ else 0
    have : FiniteDimensional k (Submodule.span k (g '' T)) :=
      FiniteDimensional.span_of_finite k (hT.image g)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span k (g '' T)) ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨φ, rfl⟩ := cls0_surj d
    obtain ⟨t, ht, hst⟩ := hT' φ.1 φ.2
    have hst' : precompK k ((F.map f).app _) φ.1 = t := sub_eq_zero.1 hst
    have htc : simpD k _ 0 t = 0 := hst' ▸ simpD_precompK_of_cocycle _ 0 φ.2
    refine Submodule.subset_span ⟨t, ht, ?_⟩
    simp only [g, htc, ↓reduceDIte]
    rw [Hmap_cls0]
    congr 1
    exact Subtype.ext hst'.symm
  | succ m =>
    let g : ((F.obj j') _⦋m + 1⦌ → k) → ConstCoh.H k (F.obj j') (m + 1) := fun t =>
      if ht : simpD k _ (m + 1) t = 0 then cls ⟨t, ht⟩ else 0
    have : FiniteDimensional k (Submodule.span k (g '' T)) :=
      FiniteDimensional.span_of_finite k (hT.image g)
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span k (g '' T)) ?_
    rintro _ ⟨d, rfl⟩
    obtain ⟨φ, rfl⟩ := cls_surj d
    obtain ⟨t, ht, z, hz⟩ := hT' φ.1 φ.2
    have hte : t = precompK k ((F.map f).app _) φ.1 + simpD k _ m (-z) := by
      rw [map_neg, ← sub_eq_add_neg, ← hz, sub_sub_cancel]
    have htc : simpD k _ (m + 1) t = 0 := by
      rw [hte, map_add, simpD_precompK_of_cocycle _ _ φ.2, simpD_simpD, add_zero]
    refine Submodule.subset_span ⟨t, ht, ?_⟩
    simp only [g, htc, ↓reduceDIte]
    rw [Hmap_cls]
    exact ((cls_eq_iff _ _).2 ⟨-z, hte⟩).symm

/-! ### Columns and diagonals of bisimplicial diagrams -/

open Diag Diag.Staircase

variable {A : J ⥤ Diag.Bis}

/-- The concrete condition for the columns is the column condition of the cochain double complex. -/
lemma colFin_of_cFin (h : ∀ p q, CFin k (A ⋙ colF p) q) : ColFin (dvA k A) (resA k A) := by
  intro j p q
  obtain ⟨j', f, T, hT, hT'⟩ := h p q j
  refine ⟨j', f, T, hT, fun x hx => ?_⟩
  obtain ⟨t, ht, hB⟩ := hT' x ((simpD_col k (A.obj j) p q x).trans hx)
  refine ⟨t, ht, ?_⟩
  cases q with
  | zero => exact hB
  | succ q =>
    obtain ⟨z, hz⟩ := hB
    exact ⟨z, hz.trans (simpD_col k (A.obj j') p q z)⟩

/-- **The diagonal from the total complex**, through the Eilenberg–Zilber retract. -/
lemma cFin_diag_of_totFin {n : ℕ} (h : TotFin (dhA k A) (dvA k A) (resA k A) n) :
    CFin k (A ⋙ diagF) n := by
  intro j
  obtain ⟨j', f, T, hT, hT'⟩ := h j
  refine ⟨j', f, awS k (A.obj j') n '' T, hT.image _, fun φ₀ hφ => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : cell (A.obj j) n n → k, φ = φ₀ := ⟨φ₀, rfl⟩
  have hφ' : δD k (A.obj j) n φ = 0 := (simpD_diag k (A.obj j) n φ).symm.trans hφ
  obtain ⟨t, ht, hB⟩ := hT' (nablaS k (A.obj j) n φ) (by
    change δTC k _ n (nablaS k _ n φ) = 0
    rw [nablaS_δD, hφ', map_zero])
  refine ⟨awS k (A.obj j') n t, ⟨t, ht, rfl⟩, ?_⟩
  cases n with
  | zero =>
    have hL : awS k (A.obj j') 0 (resT (resA k A) f 0 (nablaS k (A.obj j) 0 φ)) =
        preC k (A.map f) 0 0 φ := by
      change awS k _ 0 (resTC k (A.map f) 0 (nablaS k _ 0 φ)) = _
      rw [← preC_awS, awS_nablaS_zero, hφ', map_zero, sub_zero]
    have e : resT (resA k A) f 0 (nablaS k (A.obj j) 0 φ) = t := sub_eq_zero.1 hB
    change preC k (A.map f) 0 0 φ - awS k _ 0 t = 0
    rw [← hL, e, sub_self]
  | succ m =>
    obtain ⟨ω, hω⟩ := hB
    have hL : awS k (A.obj j') (m + 1) (resT (resA k A) f (m + 1) (nablaS k (A.obj j) (m + 1) φ)) =
        preC k (A.map f) _ _ φ - δD k _ m (preC k (A.map f) m m (etaS k _ m φ)) := by
      change awS k _ (m + 1) (resTC k (A.map f) (m + 1) (nablaS k _ (m + 1) φ)) = _
      rw [← preC_awS, awS_nablaS_succ, hφ', map_zero, sub_zero, map_sub, preC_δD]
    have hω' : awS k (A.obj j') (m + 1) (δT (dhA k A) (dvA k A) j' m ω) =
        δD k _ m (awS k _ m ω) := by
      change awS k _ (m + 1) (δTC k _ m ω) = _
      rw [← awS_δTC]
    refine ⟨awS k _ m ω + preC k (A.map f) m m (etaS k _ m φ), ?_⟩
    refine Eq.trans ?_ (simpD_diag k (A.obj j') m _).symm
    rw [map_add, ← hω']
    have e := congrArg (awS k (A.obj j') (m + 1)) hω
    rw [map_sub, hL] at e
    change preC k (A.map f) _ _ φ - awS k _ (m + 1) t = _
    rw [← e]
    abel

/-- **`ProFinDim` of the diagonal from `ProFinDim` of the columns**, over a finite field. -/
theorem proFinDim_diag_of_columns [Finite k] (hcol : ∀ p q, ProFinDim k (A ⋙ colF p) q) (n : ℕ) :
    ProFinDim k (A ⋙ diagF) n :=
  proFinDim_of_cFin (cFin_diag_of_totFin (totFin (fun _f p q x => preC_dhC _ p q x)
    (fun _f p q x => preC_dvC _ p q x) (fun g' f p q x => resA_comp A g' f p q x)
    (fun _j p q x => dhC_dhC p q x) (fun _j p q x => dvC_dvC p q x) (fun _j p q x => dhC_dvC p q x)
    (colFin_of_cFin fun p q => cFin_of_proFinDim (hcol p q)) n))

end HolimTot

end StableAdams.EtaleHomotopyType
