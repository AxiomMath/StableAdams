module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.MappingCylinder
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One stage of the degreewise fat/thin comparison

A family `U_k : Y_k ⊗ (MC k ⊗ L) ⟶ E` packages, at each horizontal degree `k`, a thin value
on `Δ[k]` (the base of the cylinder `MC k`) together with a homotopy on the fat simplex
`‖Δ[k]‖` ending at it. Below a degree `k` the family is required to be

* natural along all maps of `SimplexCategory` (`NatBelow`),
* thin on `K` (`KBelow`), and
* equal to the fat evaluation of `f` at the bottom of the cylinder (`BotBelow`).

This file proves that values defined from such a family by horizontal degeneracies (the
latching formula) do not depend on the chosen decomposition (`latch_indep`, by the
Eilenberg–Zilber lemma in each vertical degree), and likewise for boundary values
(`bd_indep`, by uniqueness of epi-mono factorizations).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace FatReal

open Fat

variable {Y : SimplicialObject SSet.{u}} {L E : SSet.{u}}

/-- Families of stage maps. -/
abbrev UFam (Y : SimplicialObject SSet.{u}) (L E : SSet.{u}) : Type u :=
  ∀ k : ℕ, Y.obj (op ⦋k⦌) ⊗ (MC.{u} k ⊗ L) ⟶ E

/-- The horizontal simplicial set in vertical degree `n`. -/
abbrev Yh (Y : SimplicialObject SSet.{u}) (n : SimplexCategoryᵒᵖ) : SSet.{u} :=
  Y ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj n

lemma Ymap_comp_apply {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) {n : SimplexCategoryᵒᵖ}
    (x : (Y.obj (op c)).obj n) :
    (Y.map (f ≫ g).op).app n x = (Y.map f.op).app n ((Y.map g.op).app n x) := by
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- **Naturality below `k`** along all maps of `SimplexCategory`. -/
def NatBelow (U : UFam Y L E) (k : ℕ) : Prop :=
  ∀ {j j' : ℕ} (α : ⦋j⦌ ⟶ ⦋j'⦌), j < k → j' < k →
    (Y.map α.op ▷ (MC.{u} j ⊗ L)) ≫ U j = (Y.obj (op ⦋j'⦌) ◁ (mcMap α ▷ L)) ≫ U j'

lemma NatBelow.apply {U : UFam Y L E} {k : ℕ} (h : NatBelow U k) {j j' : ℕ} (α : ⦋j⦌ ⟶ ⦋j'⦌)
    (hj : j < k) (hj' : j' < k) {n : SimplexCategoryᵒᵖ} (z : (Y.obj (op ⦋j'⦌)).obj n)
    (c : (MC.{u} j).obj n) (l : L.obj n) :
    (U j).app n ((Y.map α.op).app n z, (c, l)) = (U j').app n (z, ((mcMap α).app n c, l)) := by
  let w : (Y.obj (op ⦋j'⦌) ⊗ (MC.{u} j ⊗ L)).obj n := (z, (c, l))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h α hj hj') n) w

/-! ### Independence of the latching formula -/

lemma latch_canon {U : UFam Y L E} {k : ℕ} (h : NatBelow U k) {k' j : ℕ} (hj : j < k)
    (ε : ⦋k'⦌ ⟶ ⦋j⦌) {n : SimplexCategoryᵒᵖ} (z : (Y.obj (op ⦋j⦌)).obj n) (c : (MC.{u} k').obj n)
    (l : L.obj n) :
    ∃ (m₂ : ℕ) (ε₀ : ⦋k'⦌ ⟶ ⦋m₂⦌) (_ : Epi ε₀) (v : (Yh Y n).nonDegenerate m₂),
      (Y.map ε.op).app n z = (Y.map ε₀.op).app n v.1 ∧ m₂ < k ∧
      (U j).app n (z, ((mcMap ε).app n c, l)) = (U m₂).app n (v.1, ((mcMap ε₀).app n c, l)) := by
  obtain ⟨m₁, β₁, hβ₁, w₁, hw₁⟩ := (Yh Y n).exists_nonDegenerate z
  have hm₁ : m₁ ≤ j := by simpa using SimplexCategory.len_le_of_epi β₁
  let g := ε ≫ β₁
  obtain ⟨m₂, γ, hγ, v, hv⟩ := (Yh Y n).exists_nonDegenerate ((Y.map (image.ι g).op).app n w₁.1)
  have ha : (image g).len ≤ m₁ := SimplexCategory.len_le_of_mono (f := image.ι g)
  have hm₂ : m₂ ≤ (image g).len := SimplexCategory.len_le_of_epi (f := γ)
  have hfac : ε ≫ β₁ = factorThruImage g ≫ image.ι g := (image.fac g).symm
  refine ⟨m₂, factorThruImage g ≫ γ, inferInstance, v, ?_, by omega, ?_⟩
  · change (Y.map ε.op).app n z = _
    rw [hw₁]
    change (Y.map ε.op).app n ((Y.map β₁.op).app n w₁.1) = _
    rw [← Ymap_comp_apply, hfac, Ymap_comp_apply]
    rw [hv, Ymap_comp_apply]
    rfl
  · have e₁ := h.apply β₁ hj (by omega) w₁.1 ((mcMap ε).app n c) l
    have e₂ := h.apply (j := (image g).len) (image.ι g) (by omega) (by omega) w₁.1
      ((mcMap (factorThruImage g)).app n c) l
    have e₃ := h.apply (j := (image g).len) γ (by omega) (by omega) v.1
      ((mcMap (factorThruImage g)).app n c) l
    have hg' : mcMap.{u} g = mcMap (factorThruImage g ≫ image.ι g) := by rw [image.fac]
    rw [hw₁]
    change (U j).app n ((Y.map β₁.op).app n w₁.1, ((mcMap ε).app n c, l)) = _
    rw [e₁, mcMap_comp_apply]
    change (U m₁).app n (w₁.1, ((mcMap g).app n c, l)) = _
    rw [hg', ← mcMap_comp_apply, ← e₂]
    rw [hv]
    change (U (image g).len).app n ((Y.map γ.op).app n v.1, _) = _
    rw [e₃, mcMap_comp_apply]

/-- **The latching formula is independent of the decomposition.** -/
lemma latch_indep {U : UFam Y L E} {k : ℕ} (h : NatBelow U k) {k' j₁ j₂ : ℕ} (hj₁ : j₁ < k)
    (hj₂ : j₂ < k) (ε₁ : ⦋k'⦌ ⟶ ⦋j₁⦌) (ε₂ : ⦋k'⦌ ⟶ ⦋j₂⦌) {n : SimplexCategoryᵒᵖ}
    (z₁ : (Y.obj (op ⦋j₁⦌)).obj n) (z₂ : (Y.obj (op ⦋j₂⦌)).obj n)
    (hz : (Y.map ε₁.op).app n z₁ = (Y.map ε₂.op).app n z₂) (c : (MC.{u} k').obj n) (l : L.obj n) :
    (U j₁).app n (z₁, ((mcMap ε₁).app n c, l)) = (U j₂).app n (z₂, ((mcMap ε₂).app n c, l)) := by
  obtain ⟨m, ε₀, hε₀, v, hv, -, e⟩ := latch_canon h hj₁ ε₁ z₁ c l
  obtain ⟨m', ε₀', hε₀', v', hv', -, e'⟩ := latch_canon h hj₂ ε₂ z₂ c l
  have h₁ : (Y.map ε₁.op).app n z₁ = (Yh Y n).map ε₀.op v.1 := hv
  have h₂ : (Y.map ε₁.op).app n z₁ = (Yh Y n).map ε₀'.op v'.1 := hz.trans hv'
  have hm : m = m' := (Yh Y n).unique_nonDegenerate_dim _ ε₀ v h₁ ε₀' v' h₂
  subst hm
  have hvv := (Yh Y n).unique_nonDegenerate_simplex _ ε₀ v h₁ ε₀' v' h₂
  have hεε := (Yh Y n).unique_nonDegenerate_map _ ε₀ v h₁ ε₀' v' h₂
  rw [e, e', hvv, hεε]

/-! ### Independence of the boundary formula -/

lemma FS.mk'_fac {k i : ℕ} {m : SimplexCategory} (θ : ⦋i⦌ ⟶ ⦋k⦌) (s : m ⟶ ⦋i⦌) [Epi s] :
    FS.mk' (factorThruImage θ ≫ image.ι θ) s = FS.mk' θ s := by
  rw [image.fac]

/-- The value of a stage family at a factorization of a fat face `θ = e ≫ μ`. -/
def fInl (U : UFam Y L E) {k : ℕ} {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) {i : ℕ}
    (s : n.unop ⟶ ⦋i⦌) [Epi s] (t : (Δ[1] : SSet.{u}).obj n) (ht : ¬ IsOne t) (l : L.obj n)
    (q : ℕ) (e : ⦋i⦌ ⟶ ⦋q⦌) (μ : ⦋q⦌ ⟶ ⦋k⦌) : E.obj n :=
  (U q).app n ((Y.map μ.op).app n y,
    ((Sum.inl ⟨(ULift.up (FS.mk' e s), t), ht⟩ : CylObj (fatπ q) n), l))

/-- The value of a stage family at a factorization of a thin face `g = e ≫ μ`. -/
def fInr (U : UFam Y L E) {k : ℕ} {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n)
    (l : L.obj n) (q : ℕ) (e : n.unop ⟶ ⦋q⦌) (μ : ⦋q⦌ ⟶ ⦋k⦌) : E.obj n :=
  (U q).app n ((Y.map μ.op).app n y,
    ((Sum.inr (stdSimplex.objEquiv.symm e) : CylObj (fatπ q) n), l))

/-- **The canonical boundary value**, through the image factorization. -/
def bdCanon (U : UFam Y L E) {k : ℕ} {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n)
    (c : (MC.{u} k).obj n) (l : L.obj n) : E.obj n :=
  match c with
  | Sum.inl z => fInl U y z.1.1.down.s z.1.2 z.2 l (image z.1.1.down.θ).len
      (factorThruImage z.1.1.down.θ) (image.ι z.1.1.down.θ)
  | Sum.inr r => fInr U y l (image (stdSimplex.objEquiv r)).len
      (factorThruImage (stdSimplex.objEquiv r)) (image.ι (stdSimplex.objEquiv r))

/-- **The boundary formula is independent of the factorization.** -/
lemma bd_indep {U : UFam Y L E} {k : ℕ} (h : NatBelow U k) {q : ℕ} (hq : q < k)
    (α : ⦋q⦌ ⟶ ⦋k⦌) {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) (c' : (MC.{u} q).obj n)
    (l : L.obj n) :
    (U q).app n ((Y.map α.op).app n y, (c', l)) = bdCanon U y ((mcMap α).app n c') l := by
  rcases c' with ⟨⟨⟨x'⟩, t⟩, ht⟩ | r
  · obtain ⟨β, hβ⟩ : ∃ β, β = image.ι x'.θ ≫ α := ⟨_, rfl⟩
    have ha : (image x'.θ).len ≤ q := SimplexCategory.len_le_of_mono (f := image.ι x'.θ)
    have hb : (image β).len ≤ (image x'.θ).len := SimplexCategory.len_le_of_epi (f := factorThruImage β)
    let c₂ : (MC.{u} (image x'.θ).len).obj n :=
      Sum.inl ⟨(ULift.up (FS.mk' (factorThruImage x'.θ) x'.s), t), ht⟩
    have hc : (Sum.inl ⟨(ULift.up x', t), ht⟩ : CylObj (fatπ q) n) =
        (mcMap (image.ι x'.θ)).app n c₂ := by
      change _ = (Sum.inl ⟨(ULift.up (FS.mk' (factorThruImage x'.θ ≫ image.ι x'.θ) x'.s), t), ht⟩ :
        CylObj (fatπ q) n)
      rw [FS.mk'_fac]
      rfl
    have e₁ := h.apply (j := (image x'.θ).len) (image.ι x'.θ) (by omega) hq ((Y.map α.op).app n y)
      c₂ l
    have e₂ := h.apply (j := (image x'.θ).len) (j' := (image β).len) (factorThruImage β) (by omega)
      (by omega) ((Y.map (image.ι β).op).app n y) c₂ l
    calc (U q).app n ((Y.map α.op).app n y, (Sum.inl ⟨(ULift.up x', t), ht⟩, l))
        = (U q).app n ((Y.map α.op).app n y, ((mcMap (image.ι x'.θ)).app n c₂, l)) := by rw [← hc]
      _ = (U (image x'.θ).len).app n ((Y.map (image.ι x'.θ).op).app n ((Y.map α.op).app n y),
            (c₂, l)) := e₁.symm
      _ = (U (image x'.θ).len).app n ((Y.map (factorThruImage β).op).app n
            ((Y.map (image.ι β).op).app n y), (c₂, l)) := by
          rw [← Ymap_comp_apply, ← Ymap_comp_apply, image.fac, hβ]
      _ = (U (image β).len).app n ((Y.map (image.ι β).op).app n y,
            ((mcMap (factorThruImage β)).app n c₂, l)) := e₂
      _ = fInl U y x'.s t ht l (image β).len (factorThruImage x'.θ ≫ factorThruImage β)
            (image.ι β) := rfl
      _ = fInl U y x'.s t ht l (image (x'.θ ≫ α)).len (factorThruImage (x'.θ ≫ α))
            (image.ι (x'.θ ≫ α)) :=
          Fat.fac_indep (fun q e μ => fInl U y x'.s t ht l q e μ) _ _ _ _
            (by rw [Category.assoc, image.fac, hβ, ← Category.assoc, image.fac, image.fac])
      _ = _ := rfl
  · obtain ⟨β, hβ⟩ : ∃ β, β = image.ι (stdSimplex.objEquiv r) ≫ α := ⟨_, rfl⟩
    have ha : (image (stdSimplex.objEquiv r)).len ≤ q :=
      SimplexCategory.len_le_of_mono (f := image.ι (stdSimplex.objEquiv r))
    have hb : (image β).len ≤ (image (stdSimplex.objEquiv r)).len :=
      SimplexCategory.len_le_of_epi (f := factorThruImage β)
    let c₂ : (MC.{u} (image (stdSimplex.objEquiv r)).len).obj n :=
      Sum.inr (stdSimplex.objEquiv.symm (factorThruImage (stdSimplex.objEquiv r)))
    have hc : (Sum.inr r : CylObj (fatπ q) n) = (mcMap (image.ι (stdSimplex.objEquiv r))).app n c₂ := by
      change _ = (Sum.inr (stdSimplex.objEquiv.symm
        (factorThruImage (stdSimplex.objEquiv r) ≫ image.ι (stdSimplex.objEquiv r))) :
          CylObj (fatπ q) n)
      rw [image.fac]
      rfl
    have e₁ := h.apply (j := (image (stdSimplex.objEquiv r)).len) (image.ι (stdSimplex.objEquiv r))
      (by omega) hq ((Y.map α.op).app n y) c₂ l
    have e₂ := h.apply (j := (image (stdSimplex.objEquiv r)).len) (j' := (image β).len)
      (factorThruImage β) (by omega) (by omega) ((Y.map (image.ι β).op).app n y) c₂ l
    calc (U q).app n ((Y.map α.op).app n y, (Sum.inr r, l))
        = (U q).app n ((Y.map α.op).app n y,
            ((mcMap (image.ι (stdSimplex.objEquiv r))).app n c₂, l)) := by rw [← hc]
      _ = (U (image (stdSimplex.objEquiv r)).len).app n
            ((Y.map (image.ι (stdSimplex.objEquiv r)).op).app n ((Y.map α.op).app n y), (c₂, l)) :=
          e₁.symm
      _ = (U (image (stdSimplex.objEquiv r)).len).app n ((Y.map (factorThruImage β).op).app n
            ((Y.map (image.ι β).op).app n y), (c₂, l)) := by
          rw [← Ymap_comp_apply, ← Ymap_comp_apply, image.fac, hβ]
      _ = (U (image β).len).app n ((Y.map (image.ι β).op).app n y,
            ((mcMap (factorThruImage β)).app n c₂, l)) := e₂
      _ = fInr U y l (image β).len (factorThruImage (stdSimplex.objEquiv r) ≫ factorThruImage β)
            (image.ι β) := rfl
      _ = fInr U y l (image (stdSimplex.objEquiv r ≫ α)).len
            (factorThruImage (stdSimplex.objEquiv r ≫ α)) (image.ι (stdSimplex.objEquiv r ≫ α)) :=
          Fat.fac_indep (fun q e μ => fInr U y l q e μ) _ _ _ _
            (by rw [Category.assoc, image.fac, hβ, ← Category.assoc, image.fac, image.fac])
      _ = _ := rfl

end FatReal

end StableAdams.EtaleHomotopyType
