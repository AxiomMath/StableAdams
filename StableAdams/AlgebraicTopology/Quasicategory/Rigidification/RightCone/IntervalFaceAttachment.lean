module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornFiltration
import StableAdams.AlgebraicTopology.Quasicategory.Slice.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.SpineInclusion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Attaching an interval face along its spine

In `Δ[k + 1]` let `V = {a, …, a + d}` (`d ≥ 1`, `a + d ≤ k + 1`) and `f : [d] → [k + 1]`,
`t ↦ a + t`.

* `range_ivMap`: the image of `Δ[d]` is the face on `V`;
* `image_Sp_ivMap`: the image of the spine `Sp[d]` is `Sp[k + 1] ∩ [V]`;
* **`attach_bead`**: if `K ∩ [V] = Sp[k + 1] ∩ [V]`, then `K ↪ K ∪ [V]` is inner anodyne (a
  cobase change of `Sp[d] ↪ Δ[d]`, `SpineAnodyne.spine_innerAnodyne`).
-/

open CategoryTheory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

universe u

open SSet SSet.stdSimplex StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.OrdJoin StableAdams.SectionedFibrationClassification.FaceFill
open StableAdams.SectionedFibrationClassification.MarkedY (Sp mem_Sp edgeSet)

variable {k : ℕ}

/-- The interval vertex set `{a, …, a + d}`. -/
def ivSet (k a d : ℕ) : Finset (Fin (k + 2)) :=
  Finset.univ.filter fun v => a ≤ v.val ∧ v.val ≤ a + d

lemma mem_ivSet {a d : ℕ} (v : Fin (k + 2)) : v ∈ ivSet k a d ↔ a ≤ v.val ∧ v.val ≤ a + d := by
  simp [ivSet]

/-- The interval embedding `t ↦ a + t`. -/
def ivHom (k a d : ℕ) (h : a + d ≤ k + 1) : ⦋d⦌ ⟶ ⦋k + 1⦌ :=
  SimplexCategory.mkHom ⟨fun t => ⟨a + t.val, by omega⟩, fun s t hst => by
    change a + s.val ≤ a + t.val
    have : s.val ≤ t.val := hst
    omega⟩

lemma ivHom_val {a d : ℕ} (h : a + d ≤ k + 1) (t : Fin (d + 1)) :
    ((ivHom k a d h).toOrderHom t).val = a + t.val := rfl

/-- The interval map `Δ[d] ⟶ Δ[k + 1]`. -/
noncomputable abbrev ivMap (k a d : ℕ) (h : a + d ≤ k + 1) : (Δ[d] : SSet.{u}) ⟶ Δ[k + 1] :=
  SSet.stdSimplex.map (ivHom k a d h)

instance mono_ivMap {a d : ℕ} (h : a + d ≤ k + 1) : Mono (ivMap.{u} k a d h) := by
  have : ∀ U, Mono ((ivMap.{u} k a d h).app U) := fun U => by
    rw [CategoryTheory.mono_iff_injective]
    intro w w' hw
    apply objEquiv.injective
    have e : objEquiv w ≫ ivHom k a d h = objEquiv w' ≫ ivHom k a d h := congrArg objEquiv hw
    ext t : 3
    have := congrArg (fun z => (z.toOrderHom t).val) e
    change a + _ = a + _ at this
    omega
  exact NatTrans.mono_of_mono_app _

lemma vset_ivMap_val {a d : ℕ} (h : a + d ≤ k + 1) {U : SimplexCategoryᵒᵖ}
    (w : (Δ[d] : SSet.{u}).obj U) (v : Fin (k + 2)) :
    v ∈ vset ((ivMap.{u} k a d h).app U w) ↔ ∃ t ∈ vset w, v.val = a + t.val := by
  unfold vset
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨s, rfl⟩, rfl⟩
  · rintro ⟨t, ⟨s, rfl⟩, hv⟩
    exact ⟨s, Fin.ext hv.symm⟩

/-- A simplex of `Δ[k + 1]` with vertices in `V` comes from `Δ[d]`. -/
lemma lift_iv {a d : ℕ} (h : a + d ≤ k + 1) {U : SimplexCategoryᵒᵖ}
    (z : (Δ[k + 1] : SSet.{u}).obj U) (hz : vset z ⊆ ivSet k a d) :
    ∃ w, (ivMap.{u} k a d h).app U w = z := by
  have hm : ∀ s, a ≤ ((objEquiv z).toOrderHom s).val ∧ ((objEquiv z).toOrderHom s).val ≤ a + d :=
    fun s => (mem_ivSet _).1 (hz (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
  let g : ⦋U.unop.len⦌ ⟶ ⦋d⦌ := SimplexCategory.mkHom
    ⟨fun s => ⟨((objEquiv z).toOrderHom s).val - a, by have := hm s; omega⟩, fun s s' hss' => by
      change ((objEquiv z).toOrderHom s).val - a ≤ ((objEquiv z).toOrderHom s').val - a
      have := (objEquiv z).toOrderHom.monotone hss'
      have : ((objEquiv z).toOrderHom s).val ≤ ((objEquiv z).toOrderHom s').val := this
      omega⟩
  refine ⟨objEquiv.symm g, objEquiv.injective ?_⟩
  rw [objEquiv_map_app, Equiv.apply_symm_apply]
  ext s : 3
  apply Fin.ext
  change a + (((objEquiv z).toOrderHom s).val - a) = ((objEquiv z).toOrderHom s).val
  have := hm s
  omega

/-- **The image of `Δ[d]` is the face on `V`.** -/
lemma range_ivMap {a d : ℕ} (h : a + d ≤ k + 1) :
    Subcomplex.range (ivMap.{u} k a d h) = face (ivSet k a d) := by
  ext U z
  constructor
  · rintro ⟨w, rfl⟩
    change vset _ ⊆ _
    intro v hv
    obtain ⟨t, -, hvt⟩ := (vset_ivMap_val h w v).1 hv
    rw [mem_ivSet, hvt]
    have := t.isLt
    omega
  · intro hz
    obtain ⟨w, hw⟩ := lift_iv h z hz
    exact ⟨w, hw⟩

/-- **The image of the spine `Sp[d]` is `Sp[k + 1] ∩ [V]`.** -/
lemma image_Sp_ivMap {a d : ℕ} (hd : 1 ≤ d) (h : a + d ≤ k + 1) :
    (Sp.{u} d).image (ivMap.{u} k a d h) = Sp.{u} (k + 1) ⊓ face (ivSet k a d) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  ext U z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi⟩ := (mem_Sp w).1 hw
    refine ⟨(mem_Sp _).2 ⟨⟨a + i.val, by omega⟩, fun v hv => ?_⟩, ?_⟩
    · obtain ⟨t, ht, hvt⟩ := (vset_ivMap_val h w v).1 hv
      have := hi ht
      simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with e | e
      · left; apply Fin.ext; rw [hvt, e]; rfl
      · right; apply Fin.ext; rw [hvt, e]; simp; omega
    · rw [← range_ivMap h]
      exact ⟨w, rfl⟩
  · rintro ⟨hS, hF⟩
    obtain ⟨I, hI⟩ := (mem_Sp z).1 hS
    obtain ⟨w, rfl⟩ := lift_iv h z hF
    refine ⟨w, (mem_Sp w).2 ⟨⟨min (I.val - a) d, by omega⟩, fun t ht => ?_⟩, rfl⟩
    have hv : (⟨a + t.val, by have := t.isLt; omega⟩ : Fin (k + 2)) ∈
        vset ((ivMap.{u} k a (d + 1) h).app U w) :=
      (vset_ivMap_val h w _).2 ⟨t, ht, rfl⟩
    have h1 := hI hv
    have h2 := (mem_ivSet _).1 (hF hv)
    simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ] at h1 ⊢
    have := t.isLt
    omega

/-- **Attaching an interval face along its spine is inner anodyne.** -/
theorem attach_bead {a d : ℕ} (hd : 1 ≤ d) (h : a + d ≤ k + 1) (K : (Δ[k + 1] : SSet.{u}).Subcomplex)
    (hK : K ⊓ face (ivSet k a d) = Sp.{u} (k + 1) ⊓ face (ivSet k a d)) :
    innerAnodyneExtensions (Subcomplex.homOfLE (le_sup_left : K ≤ K ⊔ face (ivSet k a d))) := by
  let E := ivMap.{u} k a d h
  let H := Sp.{u} d
  let sq : Subcomplex.BicartSq (K ⊓ face (ivSet k a d)) K (face (ivSet k a d))
      (K ⊔ face (ivSet k a d)) := { sup_eq := rfl, inf_eq := rfl }
  have h2 : K ⊓ face (ivSet k a d) = H.image E := by rw [hK, image_Sp_ivMap hd h]
  have h3 : face (ivSet k a d) = Subcomplex.range E := (range_ivMap h).symm
  have hcell : innerAnodyneExtensions (Subcomplex.homOfLE sq.le₁₃) := by
    rw [homOfLE_congr innerAnodyneExtensions h2 h3 sq.le₁₃ (by rw [← h2, ← h3]; exact sq.le₁₃)]
    have : Mono (H.toImage E) := mono_of_mono_fac (H.toImage_ι E)
    have : IsIso (H.toImage E) := isIso_of_mono_of_epi _
    let e : CategoryTheory.Arrow.mk H.ι ≅ CategoryTheory.Arrow.mk (Subcomplex.homOfLE
        (by rw [← h2, ← h3]; exact sq.le₁₃ : H.image E ≤ Subcomplex.range E)) :=
      CategoryTheory.Arrow.isoMk (asIso (H.toImage E)) (asIso (Subcomplex.toRange E)) (by
        rw [← cancel_mono (Subcomplex.range E).ι]
        rfl)
    exact (innerAnodyneExtensions.arrow_mk_iso_iff e).1 (SpineAnodyne.spine_innerAnodyne d)
  exact MorphismProperty.of_isPushout (P := innerAnodyneExtensions) sq.isPushout hcell

end StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement
