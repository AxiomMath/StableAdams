module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebra
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateIntegral
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FiberSeparation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Interpolation on fibres

* `isMod_of_isModerate`: the weight `mwt` is dominated by `vwt`.
* `exists_sep_modAlg`: elements of `B = modAlg S p` separate the points of each fibre.
* **`exists_lagrange`**: for every finite set `F` of points in one fibre and `x ∈ F` there is `L ∈ B`
  with `L x = 1` and `L y = 0` for `y ∈ F`, `y ≠ x`.
* `continuous_of_isHoloCov`: holomorphic functions on the covering are continuous.
-/

noncomputable section

open Set Topology Filter Polynomial

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable {S : Finset ℂ} {E : Type} [TopologicalSpace E] {p : E → ((↑S : Set ℂ)ᶜ : Set ℂ)}

lemma mwt_le_vwt (S : Finset ℂ) (N : ℕ) (t : ℂ) : mwt S N t ≤ vwt S N t := by
  unfold mwt vwt
  gcongr with s _
  exact le_max_right _ _

lemma isMod_of_isModerate {b : E → ℂ} (h : IsModerate S p b) : IsMod S p b := by
  obtain ⟨C, N, hC⟩ := h
  refine ⟨|C|, N, fun e => (hC e).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (mwt_nonneg _ _ _)).trans
    (mul_le_mul_of_nonneg_left (mwt_le_vwt _ _ _) (abs_nonneg _))

/-- **Elements of `B` separate fibre points.** -/
lemma exists_sep_modAlg (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite) {x y : E}
    (hne : x ≠ y) (hxy : p x = p y) : ∃ b : modAlg S p, (b : E → ℂ) x ≠ (b : E → ℂ) y := by
  obtain ⟨b, hb, hm, hsep⟩ := exists_sep_moderate S hp hfin hne hxy
  exact ⟨⟨b, hb, isMod_of_isModerate hm⟩, hsep⟩

/-- **Lagrange interpolation on a fibre.** -/
lemma exists_lagrange (hp : IsCoveringMap p) (hfin : ∀ y, (p ⁻¹' {y}).Finite) (F : Finset E)
    (hF : ∀ y ∈ F, ∀ z ∈ F, p y = p z) {x : E} (hx : x ∈ F) :
    ∃ L : modAlg S p, (L : E → ℂ) x = 1 ∧ ∀ y ∈ F, y ≠ x → (L : E → ℂ) y = 0 := by
  classical
  have hsep : ∀ y ∈ F.erase x, ∃ b : modAlg S p, (b : E → ℂ) x ≠ (b : E → ℂ) y := fun y hy =>
    exists_sep_modAlg hp hfin (Finset.ne_of_mem_erase hy).symm (hF x hx y (Finset.mem_of_mem_erase hy))
  choose b hb using hsep
  let fac : E → modAlg S p := fun y =>
    if hy : y ∈ F.erase x then
      algebraMap ℂ (modAlg S p) (((b y hy : E → ℂ) x - (b y hy : E → ℂ) y)⁻¹) *
        (b y hy - algebraMap ℂ (modAlg S p) ((b y hy : E → ℂ) y))
    else 1
  have hcoe : ((∏ y ∈ F.erase x, fac y : modAlg S p) : E → ℂ) = ∏ y ∈ F.erase x, (fac y : E → ℂ) :=
    map_prod (modAlg S p).val _ _
  refine ⟨∏ y ∈ F.erase x, fac y, ?_, fun z hz hzx => ?_⟩
  · rw [hcoe, Finset.prod_apply]
    refine Finset.prod_eq_one fun y hy => ?_
    simp only [fac, dite_eq_left hy, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
      Pi.mul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact inv_mul_cancel₀ (sub_ne_zero.2 (hb y hy))
  · have hz' : z ∈ F.erase x := Finset.mem_erase.2 ⟨hzx, hz⟩
    rw [hcoe, Finset.prod_apply]
    refine Finset.prod_eq_zero hz' ?_
    simp only [fac, dite_eq_left hz', Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap,
      Pi.mul_apply, Pi.sub_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self, mul_zero]

/-- Holomorphic functions on a covering are continuous. -/
lemma continuous_of_isHoloCov (hp : IsCoveringMap p) {b : E → ℂ} (hb : IsHoloCov p b) :
    Continuous b := by
  classical
  rw [continuous_iff_continuousAt]
  intro e
  obtain ⟨σ, he, hσ⟩ := hp.isLocalHomeomorph e
  let r : ℂ → ((↑S : Set ℂ)ᶜ : Set ℂ) := fun t => if h : t ∉ S then ⟨t, h⟩ else p e
  have hr : ∀ t (h : t ∉ S), r t = ⟨t, h⟩ := fun t h => dite_eq_left h
  have hrc : ContinuousOn r ((↑S : Set ℂ)ᶜ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.subtype_mk fun t => t.2).congr fun t => ?_
    simp only [domRestrict_apply]
    exact (hr t.1 t.2).symm
  set V : Set ℂ := (↑) '' σ.target
  have hVo : IsOpen V := (isOpen_compl_finset S).isOpenMap_subtype_val _ σ.open_target
  have hVS : V ⊆ ((↑S : Set ℂ)ᶜ) := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hrV : ∀ t ∈ V, r t ∈ σ.target := by
    rintro _ ⟨y, hy, rfl⟩; rw [hr _ y.2]; exact hy
  let s : ℂ → E := fun t => σ.symm (r t)
  have hsc : ContinuousOn s V := σ.continuousOn_symm.comp (hrc.mono hVS) hrV
  have hps : ∀ t ∈ V, ((p (s t) : ((↑S : Set ℂ)ᶜ : Set ℂ)) : ℂ) = t := by
    intro t ht
    simp only [s]
    rw [hσ, σ.right_inv (hrV t ht), hr t (hVS ht)]
  have hdiff := hb V s hVo hsc hps
  have hpe : (p e : ℂ) ∈ V := ⟨p e, by rw [hσ]; exact σ.map_source he, rfl⟩
  have hcont : ContinuousAt (b ∘ s) (p e : ℂ) :=
    (hdiff _ hpe).differentiableAt (hVo.mem_nhds hpe) |>.continuousAt
  have hcomp : ContinuousAt (fun y => (b ∘ s) (p y : ℂ)) e :=
    ContinuousAt.comp (f := fun y => (p y : ℂ)) hcont
      (continuous_subtype_val.comp hp.continuous).continuousAt
  refine hcomp.congr ?_
  filter_upwards [σ.open_source.mem_nhds he] with y hy
  simp only [Function.comp_apply, s]
  rw [hr _ (p y).2]
  congr 1
  have : (⟨(p y : ℂ), (p y).2⟩ : ((↑S : Set ℂ)ᶜ : Set ℂ)) = σ y := by rw [hσ]
  rw [this, σ.left_inv hy]

end Artin

end StableAdams.EtaleHomotopyType
