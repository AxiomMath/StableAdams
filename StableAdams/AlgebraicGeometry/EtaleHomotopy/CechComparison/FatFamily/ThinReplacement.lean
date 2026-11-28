module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.StageInduction
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extracting the thin replacement and the fat homotopy

* `thinOfCompat`: a fat family compatible along *all* maps of `SimplexCategory` is the
  restriction of a thin map (`thinFam_thinOfCompat`);
* **`fatThinRel_data`**: if every stage subcomplex inclusion is anodyne, a fully compatible fat
  family that is thin on a subcomplex has the thin map and the fat homotopy required by the
  relative fat/thin comparison `FatThinRel Y E`: the limiting stage family gives the thin map on
  its base and the fat homotopy on its cylinder.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace FatReal

open Fat

variable {Y : SimplicialObject SSet.{u}} {L E : SSet.{u}}

/-! ### Thin maps are the fully compatible families -/

section ThinOfCompat

variable (gf : FatFam Y L E)
  (hc : ∀ {j j' : ℕ} (α : ⦋j⦌ ⟶ ⦋j'⦌),
    (Y.map α.op ▷ (Δ[j] ⊗ L)) ≫ gf j = (Y.obj (op ⦋j'⦌) ◁ (SSet.stdSimplex.map α ▷ L)) ≫ gf j')

include hc in
lemma compat_apply {j j' : ℕ} (α : ⦋j⦌ ⟶ ⦋j'⦌) {n : SimplexCategoryᵒᵖ}
    (z : (Y.obj (op ⦋j'⦌)).obj n) (r : (Δ[j] : SSet.{u}).obj n) (l : L.obj n) :
    (gf j).app n ((Y.map α.op).app n z, (r, l)) =
      (gf j').app n (z, ((SSet.stdSimplex.map α).app n r, l)) := by
  let w : (Y.obj (op ⦋j'⦌) ⊗ (Δ[j] ⊗ L)).obj n := (z, (r, l))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hc α) n) w

/-- The identity simplex in degree `n`. -/
abbrev idSimp (n : SimplexCategoryᵒᵖ) : (Δ[n.unop.len] : SSet.{u}).obj n :=
  stdSimplex.objEquiv.symm (𝟙 n.unop)

lemma map_idSimp {n : SimplexCategoryᵒᵖ} {k : ℕ} (g : n.unop ⟶ ⦋k⦌) :
    (SSet.stdSimplex.map g).app n (idSimp n) = stdSimplex.objEquiv.symm g :=
  (stdSimplex.objEquiv_symm_comp (𝟙 _) g).symm.trans (by rw [Category.id_comp])

/-- The value of the thin map. -/
def thinOfCompatApp {n : SimplexCategoryᵒᵖ} (y : (Fat.diag Y).obj n) (l : L.obj n) : E.obj n :=
  (gf n.unop.len).app n (y, (idSimp n, l))

include hc in
lemma thinOfCompatApp_natural {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (y : (Fat.diag Y).obj n)
    (l : L.obj n) :
    thinOfCompatApp gf ((Fat.diag Y).map φ y) (L.map φ l) = E.map φ (thinOfCompatApp gf y l) := by
  let w : (Y.obj (op ⦋n.unop.len⦌) ⊗ (Δ[n.unop.len] ⊗ L)).obj n := (y, (idSimp n, l))
  unfold thinOfCompatApp
  rw [← NatTrans.naturality_apply (gf n.unop.len) φ w]
  change _ = (gf n.unop.len).app n' ((Y.obj n).map φ y,
    (stdSimplex.objEquiv.symm (φ.unop ≫ 𝟙 n.unop), L.map φ l))
  rw [Category.comp_id, ← map_idSimp (n := n') φ.unop,
    ← compat_apply gf hc φ.unop ((Y.obj n).map φ y) (idSimp n') (L.map φ l)]
  congr 1
  refine Prod.ext ?_ rfl
  exact (NatTrans.naturality_apply (Y.map φ) φ y).symm

/-- **The thin map of a fully compatible family.** -/
def thinOfCompat : Fat.diag Y ⊗ L ⟶ E where
  app n := TypeCat.ofHom fun x => thinOfCompatApp gf x.1 x.2
  naturality n n' φ := by
    ext ⟨y, l⟩
    exact thinOfCompatApp_natural gf hc φ y l

include hc in
lemma thinFam_thinOfCompat : thinFam Y (thinOfCompat gf hc) = gf := by
  funext k
  ext n ⟨y, r, l⟩
  change thinOfCompatApp gf ((Y.map (stdSimplex.objEquiv r).op).app n y) l = (gf k).app n (y, (r, l))
  unfold thinOfCompatApp
  rw [compat_apply gf hc, map_idSimp, Equiv.symm_apply_apply]

end ThinOfCompat

/-! ### The cylinder parametrization of the fat homotopy -/

lemma thinVal_apply {K : L.Subcomplex} (gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E) {k : ℕ}
    {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) (r : (Δ[k] : SSet.{u}).obj n)
    (l : L.obj n) (hl : l ∈ K.obj n) :
    thinVal K gK y r l hl = gK.app n ((Y.map (stdSimplex.objEquiv r).op).app n y, ⟨l, hl⟩) := rfl

lemma fatσ_fatMap {k k' : ℕ} (θ : ⦋k⦌ ⟶ ⦋k'⦌) [Mono θ] {n : SimplexCategoryᵒᵖ}
    (r : (Δ[k] : SSet.{u}).obj n) :
    (fatMap θ).app n ((fatσ k).app n r) = (fatσ k').app n ((SSet.stdSimplex.map θ).app n r) := by
  refine ULift.ext ?_
  change FS.post θ (FS.nf (𝟙 _) (stdSimplex.objEquiv r)) =
    FS.nf (𝟙 _) (stdSimplex.objEquiv r ≫ θ)
  rw [FS.post_nf, FS.nf_comp_mono, Category.id_comp, Category.comp_id]

lemma fatπ_fatσ_apply {k : ℕ} {n : SimplexCategoryᵒᵖ} (r : (Δ[k] : SSet.{u}).obj n) :
    (fatπ k).app n ((fatσ k).app n r) = r := by
  change stdSimplex.objEquiv.symm (factorThruImage _ ≫ image.ι _ ≫ 𝟙 _) = r
  rw [Category.comp_id, image.fac]
  rfl

lemma cylQApp_fatσ_one {k : ℕ} {n : SimplexCategoryᵒᵖ} (r : (Δ[k] : SSet.{u}).obj n)
    {t : (Δ[1] : SSet.{u}).obj n} (ht : IsOne t) :
    cylQApp (fatπ k) ((fatσ k).app n r) t = Sum.inr r := by
  rw [cylQApp_of_isOne _ _ ht, fatπ_fatσ_apply]

lemma cylRApp_cylQApp {k : ℕ} {n : SimplexCategoryᵒᵖ} (x : (fatΔ.{u} k).obj n)
    (t : (Δ[1] : SSet.{u}).obj n) :
    cylRApp (fatπ k) n (cylQApp (fatπ k) x t) = (fatπ k).app n x := by
  by_cases ht : IsOne t
  · rw [cylQApp_of_isOne _ _ ht]
    rfl
  · rw [cylQApp_of_not_isOne _ _ ht]
    rfl

lemma mcMap_cylQApp {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) {n : SimplexCategoryᵒᵖ} (x : (fatΔ.{u} k).obj n)
    (t : (Δ[1] : SSet.{u}).obj n) :
    (mcMap α).app n (cylQApp (fatπ k) x t) = cylQApp (fatπ k') ((fatMap α).app n x) t := by
  let w : (fatΔ.{u} k ⊗ Δ[1]).obj n := (x, t)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (cylQ_cylFun _ _ (fatMap_fatπ α)) n) w

variable (L) in
/-- The parametrization `Δ[k] ⊗ (L ⊗ Δ[1]) ⟶ MC k ⊗ L`, `(r, l, t) ↦ (q(σ r, t), l)`. -/
def gmap (k : ℕ) : Δ[k] ⊗ (L ⊗ Δ[1]) ⟶ MC.{u} k ⊗ L where
  app n := TypeCat.ofHom fun x => (cylQApp (fatπ k) ((fatσ k).app n x.1) x.2.2, x.2.1)
  naturality n n' φ := by
    ext ⟨r, l, t⟩
    refine Prod.ext ?_ rfl
    change cylQApp (fatπ k) ((fatσ k).app n' ((Δ[k] : SSet.{u}).map φ r)) ((Δ[1] : SSet.{u}).map φ t) =
      cylMap (fatπ k) φ (cylQApp (fatπ k) ((fatσ k).app n r) t)
    rw [← cylQApp_map, ← NatTrans.naturality_apply (fatσ k) φ r]

/-! ### The relative fat/thin comparison -/

section Main

variable {K : L.Subcomplex} {f : FatFam Y L E} {gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E}
  (hf : CompatAll f) (hfK : par K.ι f = thinFam Y gK) [KanComplex E]
  (hT : ∀ k, anodyneExtensions (stageSub Y K k).ι)

/-- The thin family on the bases of the limiting stage family. -/
def baseFam : FatFam Y L E := fun k =>
  (Y.obj (op ⦋k⦌) ◁ (cylIn (fatπ k) ▷ L)) ≫ stagesInf hf hfK hT k

lemma baseFam_compat {j j' : ℕ} (α : ⦋j⦌ ⟶ ⦋j'⦌) :
    (Y.map α.op ▷ (Δ[j] ⊗ L)) ≫ baseFam hf hfK hT j =
      (Y.obj (op ⦋j'⦌) ◁ (SSet.stdSimplex.map α ▷ L)) ≫ baseFam hf hfK hT j' := by
  ext n ⟨z, r, l⟩
  exact NatBelow.apply (natBelow_stagesInf hf hfK hT (max j j' + 1)) α
    (Nat.lt_succ_of_le (le_max_left _ _)) (Nat.lt_succ_of_le (le_max_right _ _)) z (Sum.inr r) l

/-- The fat homotopy on the cylinders of the limiting stage family. -/
def cylFam : FatFam Y (L ⊗ Δ[1]) E := fun k =>
  (Y.obj (op ⦋k⦌) ◁ gmap L k) ≫ stagesInf hf hfK hT k

include hf hfK hT in
/-- **The relative fat/thin comparison from anodyne stages.** -/
theorem fatThinRel_data :
    ∃ (g : Fat.diag Y ⊗ L ⟶ E) (G : FatFam Y (L ⊗ Δ[1]) E),
      (Fat.diag Y ◁ K.ι) ≫ g = gK ∧ CompatAll G ∧ par ι₀ G = f ∧ par ι₁ G = thinFam Y g ∧
      par (K.ι ▷ Δ[1]) G = thinFam Y ((Fat.diag Y ◁ CartesianMonoidalCategory.fst _ _) ≫ gK) := by
  have hN := natBelow_stagesInf hf hfK hT
  have hK := kBelow_stagesInf hf hfK hT
  have hB := botBelow_stagesInf hf hfK hT
  refine ⟨thinOfCompat (baseFam hf hfK hT) (baseFam_compat hf hfK hT), cylFam hf hfK hT,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext n ⟨y, l, hl⟩
    change (stagesInf hf hfK hT n.unop.len).app n (y, (Sum.inr (idSimp n), l)) = gK.app n (y, ⟨l, hl⟩)
    refine (hK (n.unop.len + 1) n.unop.len (Nat.lt_succ_self _)
      (show (Y.obj (op ⦋n.unop.len⦌)).obj n from y) (Sum.inr (idSimp n)) l hl).trans ?_
    change gK.app n ((Y.map (stdSimplex.objEquiv (idSimp n)).op).app n y, ⟨l, hl⟩) = _
    rw [show stdSimplex.objEquiv (idSimp.{u} n) = 𝟙 _ from Equiv.apply_symm_apply _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  · intro p q' q θ _ _
    ext n ⟨z, r, l, t⟩
    change (stagesInf hf hfK hT q').app n ((Y.map θ.op).app n z,
        (cylQApp (fatπ q') ((fatσ q').app n r) t, l)) =
      (stagesInf hf hfK hT q).app n (z, (cylQApp (fatπ q) ((fatσ q).app n
        ((SSet.stdSimplex.map θ).app n r)) t, l))
    refine (NatBelow.apply (hN (max q' q + 1)) θ (Nat.lt_succ_of_le (le_max_left _ _))
      (Nat.lt_succ_of_le (le_max_right _ _)) z (cylQApp (fatπ q') ((fatσ q').app n r) t) l).trans ?_
    rw [mcMap_cylQApp, fatσ_fatMap]
  · funext q
    ext n ⟨z, r, l⟩
    change (stagesInf hf hfK hT q).app n (z, (cylQApp (fatπ q) ((fatσ q).app n r)
      (ι₀.app n l).2, l)) = (f q).app n (z, (r, l))
    rw [cylQApp_of_not_isOne _ _ (isZero_ι₀ l).not_isOne]
    refine (hB (q + 1) q (Nat.lt_succ_self q) z ((fatσ q).app n r) _ (isZero_ι₀ l) l).trans ?_
    change (f (image (stdSimplex.objEquiv r)).len).app n
        ((Y.map (image.ι (stdSimplex.objEquiv r) ≫ 𝟙 _).op).app n z,
          (stdSimplex.objEquiv.symm (factorThruImage (stdSimplex.objEquiv r)), l)) = _
    refine (fatEvalApp_mono f hf z (𝟙 _) (image.ι _) (factorThruImage _) l).symm.trans ?_
    rw [image.fac, op_id, CategoryTheory.Functor.map_id]
    rfl
  · rw [thinFam_thinOfCompat]
    funext q
    ext n ⟨z, r, l⟩
    change (stagesInf hf hfK hT q).app n (z, (cylQApp (fatπ q) ((fatσ q).app n r)
      (ι₁.app n l).2, l)) = (stagesInf hf hfK hT q).app n (z, (Sum.inr r, l))
    rw [cylQApp_fatσ_one r (isOne_ι₁ l)]
  · funext q
    ext n ⟨z, r, ⟨l, hl⟩, t⟩
    change (stagesInf hf hfK hT q).app n (z, (cylQApp (fatπ q) ((fatσ q).app n r) t, l)) =
      gK.app n ((Y.map (stdSimplex.objEquiv r).op).app n z, ⟨l, hl⟩)
    refine (hK (q + 1) q (Nat.lt_succ_self q) z (cylQApp (fatπ q) ((fatσ q).app n r) t) l hl).trans ?_
    rw [thinVal_apply, cylRApp_cylQApp, fatπ_fatσ_apply]

end Main

end FatReal

end StableAdams.EtaleHomotopyType
