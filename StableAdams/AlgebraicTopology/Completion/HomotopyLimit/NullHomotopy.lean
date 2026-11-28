module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ChainRealization
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.AcyclicCone
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Chain maps inducing zero on homology are null-homotopic over a field

For a chain map `w : C ⟶ D` of complexes of `k`-vector spaces with `H_i(w) = 0` for every `i`,
there are linear maps `H_i : C_i → D_{i+1}` with `w_0 = d H_0` and
`w_{i+1} = d H_{i+1} + H_i d`.

Construction: choose sections `σ_i` of `d : C_{i+1} ↠ B_i(C)` and `ρ_i` of `d : D_{i+1} ↠ B_i(D)`,
and a retraction `r_i : Z_i(C) → B_i(C)`. On cycles put
`τ_i z = w σ_i (r_i z) + ρ_i (w (z - r_i z))` (the second argument is a boundary since `H_i(w) = 0`),
so that `d τ_i z = w z` and `τ_i = w σ_i` on boundaries. Then `H_i x = τ_i (x - σ_{i-1}(d x))`.

* `bdK`, `bd_le_cyc`, `w_cyc_mem_bd`;
* **`exists_nullHomotopy`**.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology

variable {k : Type u} [Field k] {C D : ChainComplex (ModuleCat.{u} k) ℕ}

/-- The boundaries in degree `i`. -/
abbrev bdK (C : ChainComplex (ModuleCat.{u} k) ℕ) (i : ℕ) : Submodule k (C.X i) :=
  LinearMap.range (C.d (i + 1) i).hom

lemma bd_le_cyc (C : ChainComplex (ModuleCat.{u} k) ℕ) (i : ℕ) : bdK C i ≤ cycK C i := by
  rintro _ ⟨x, rfl⟩
  exact LinearMap.mem_ker.2 (dd_zero C i _ x)

lemma w_cyc_mem_bd (w : C ⟶ D) (hw : ∀ i, (HomologicalComplex.homologyMap w i).hom = 0) (i : ℕ)
    (z : C.X i) (hz : z ∈ cycK C i) : (w.f i).hom z ∈ bdK D i := by
  have h := LinearMap.congr_fun (hw i) (cls C i z (LinearMap.mem_ker.1 hz))
  rw [LinearMap.zero_apply, cls_naturality, ← cls_zero' D i (map_zero _)] at h
  obtain ⟨b, hb⟩ := (cls_eq_cls_iff D i (ChainComplex.prev ℕ i) _ _ _ _).1 h
  exact ⟨b, by rw [hb, sub_zero]⟩

/-- **A chain map inducing zero on homology is null-homotopic over a field.** -/
theorem exists_nullHomotopy (w : C ⟶ D) (hw : ∀ i, (HomologicalComplex.homologyMap w i).hom = 0) :
    ∃ H : ∀ i, C.X i →ₗ[k] D.X (i + 1),
      (∀ x, (w.f 0).hom x = (D.d 1 0).hom (H 0 x)) ∧
      ∀ i x, (w.f (i + 1)).hom x =
        (D.d (i + 2) (i + 1)).hom (H (i + 1) x) + H i ((C.d (i + 1) i).hom x) := by
  classical
  have hσ := fun i => ((C.d (i + 1) i).hom.rangeRestrict).exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  choose σ hσ using hσ
  have hρ := fun i => ((D.d (i + 1) i).hom.rangeRestrict).exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  choose ρ hρ using hρ
  let incl : ∀ i, bdK C i →ₗ[k] cycK C i := fun i => Submodule.inclusion (bd_le_cyc C i)
  have hr := fun i => (incl i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Submodule.inclusion_injective _))
  choose r hr using hr
  let wZ : ∀ i, cycK C i →ₗ[k] bdK D i := fun i =>
    ((w.f i).hom ∘ₗ (cycK C i).subtype).codRestrict _ fun z => w_cyc_mem_bd w hw i z.1 z.2
  let τ : ∀ i, cycK C i →ₗ[k] D.X (i + 1) := fun i =>
    (w.f (i + 1)).hom ∘ₗ σ i ∘ₗ r i + ρ i ∘ₗ wZ i ∘ₗ (LinearMap.id - incl i ∘ₗ r i)
  have hdσ : ∀ i (b : bdK C i), (C.d (i + 1) i).hom (σ i b) = b.1 := fun i b =>
    congrArg Subtype.val (LinearMap.congr_fun (hσ i) b)
  have hdρ : ∀ i (b : bdK D i), (D.d (i + 1) i).hom (ρ i b) = b.1 := fun i b =>
    congrArg Subtype.val (LinearMap.congr_fun (hρ i) b)
  have hrincl : ∀ i (b : bdK C i), r i (incl i b) = b := fun i b => LinearMap.congr_fun (hr i) b
  have hdτ : ∀ i (z : cycK C i), (D.d (i + 1) i).hom (τ i z) = (w.f i).hom z.1 := fun i z => by
    simp only [τ, LinearMap.add_apply, LinearMap.comp_apply, map_add, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [comm_apply, hdσ, hdρ]
    change (w.f i).hom (r i z).1 + (w.f i).hom (z - incl i (r i z)).1 = _
    rw [Submodule.coe_sub, map_sub]
    change (w.f i).hom (r i z).1 + ((w.f i).hom z.1 - (w.f i).hom (r i z).1) = _
    abel
  have hτincl : ∀ i (b : bdK C i), τ i (incl i b) = (w.f (i + 1)).hom (σ i b) := fun i b => by
    simp only [τ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hrincl, sub_self, map_zero, add_zero]
  let proj : ∀ j, C.X (j + 1) →ₗ[k] cycK C (j + 1) := fun j =>
    (LinearMap.id - σ j ∘ₗ (C.d (j + 1) j).hom.rangeRestrict).codRestrict _ fun x => by
      rw [LinearMap.mem_ker, d_next_eq_zero_iff C (j + 1) (ChainComplex.next_nat_succ j)]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      rw [hdσ]
      exact sub_self _
  let all0 : C.X 0 →ₗ[k] cycK C 0 := LinearMap.codRestrict _ LinearMap.id fun x => by
    rw [LinearMap.mem_ker, C.shape 0 ((ComplexShape.down ℕ).next 0) (by simp)]
    rfl
  let H : ∀ i, C.X i →ₗ[k] D.X (i + 1) := fun i =>
    match i with
    | 0 => τ 0 ∘ₗ all0
    | j + 1 => τ (j + 1) ∘ₗ proj j
  have hproj : ∀ j (x : C.X (j + 1)),
      ((proj j x : cycK C (j + 1)) : C.X (j + 1)) = x - σ j ((C.d (j + 1) j).hom.rangeRestrict x) :=
    fun _ _ => rfl
  refine ⟨H, fun x => ?_, fun i x => ?_⟩
  · change _ = (D.d (0 + 1) 0).hom (τ 0 (all0 x))
    rw [hdτ]
    rfl
  · have h1 : (D.d (i + 2) (i + 1)).hom (H (i + 1) x) =
        (w.f (i + 1)).hom x - (w.f (i + 1)).hom (σ i ((C.d (i + 1) i).hom.rangeRestrict x)) := by
      change (D.d (i + 1 + 1) (i + 1)).hom (τ (i + 1) (proj i x)) = _
      rw [hdτ, hproj, map_sub]
    have h2 : H i ((C.d (i + 1) i).hom x) =
        (w.f (i + 1)).hom (σ i ((C.d (i + 1) i).hom.rangeRestrict x)) := by
      rw [← hτincl]
      cases i with
      | zero =>
        change τ 0 (all0 _) = _
        congr 1
      | succ j =>
        change τ (j + 1) (proj j _) = _
        congr 1
        apply Subtype.ext
        rw [hproj]
        have h0 : (C.d (j + 1) j).hom.rangeRestrict ((C.d (j + 1 + 1) (j + 1)).hom x) = 0 :=
          Subtype.ext (dd_zero C (j + 1) j x)
        rw [h0, map_zero, sub_zero]
        rfl
    rw [h1, h2, sub_add_cancel]

end HolimTot

end StableAdams.EtaleHomotopyType
