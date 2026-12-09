module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.StageFamily
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The prescribed map of a stage

Given a stage family `U` satisfying the invariants below `k`, the values on the stage subcomplex
`stageSub Y K k` are prescribed by four formulas:

* on `K`: the thin value of `gK` (`kVal`);
* on the latching object: the value of a lower stage through a horizontal degeneracy (`latchVal`);
* on the fat and thin boundary of `MC k`: the value of a lower stage through a face (`bdCanon`);
* on the bottom `‖Δ[k]‖ ⊗ {0}`: the fat evaluation of `f` (`fVal`).

The formulas agree on overlaps, so `stageApp` defines a natural map (`stageMap`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace FatReal

open Fat

variable {Y : SimplicialObject SSet.{u}} {L E : SSet.{u}} (K : L.Subcomplex)

/-! ### The four value formulas -/

/-- The thin value of `gK`. -/
def thinVal (gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E) {k : ℕ} {n : SimplexCategoryᵒᵖ}
    (y : (Y.obj (op ⦋k⦌)).obj n) (r : (Δ[k] : SSet.{u}).obj n) (l : L.obj n) (hl : l ∈ K.obj n) :
    E.obj n :=
  (thinFam Y gK k).app n (y, (r, ⟨l, hl⟩))

variable {K}

lemma thinVal_compat (gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E) {j j' : ℕ} (α : ⦋j⦌ ⟶ ⦋j'⦌)
    {n : SimplexCategoryᵒᵖ} (z : (Y.obj (op ⦋j'⦌)).obj n) (r : (Δ[j] : SSet.{u}).obj n)
    (l : L.obj n) (hl : l ∈ K.obj n) :
    thinVal K gK ((Y.map α.op).app n z) r l hl =
      thinVal K gK z ((SSet.stdSimplex.map α).app n r) l hl := by
  let w : (Y.obj (op ⦋j'⦌) ⊗ (Δ[j] ⊗ (K : SSet.{u}))).obj n := (z, (r, ⟨l, hl⟩))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (δL_compat (Y := Y) (L := (K : SSet.{u})) α) n) w
  exact congrArg (gK.app n) h

lemma thinVal_natural (gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E) {k : ℕ} {n n' : SimplexCategoryᵒᵖ}
    (φ : n ⟶ n') (y : (Y.obj (op ⦋k⦌)).obj n) (r : (Δ[k] : SSet.{u}).obj n)
    (l : L.obj n) (hl : l ∈ K.obj n) :
    thinVal K gK ((Y.obj (op ⦋k⦌)).map φ y) ((Δ[k] : SSet.{u}).map φ r) (L.map φ l) (K.map φ hl) =
      E.map φ (thinVal K gK y r l hl) := by
  let w : (Y.obj (op ⦋k⦌) ⊗ (Δ[k] ⊗ (K : SSet.{u}))).obj n := (y, (r, ⟨l, hl⟩))
  have h := NatTrans.naturality_apply (thinFam Y gK k) φ w
  unfold thinVal
  rw [← h]
  rfl

/-- The bottom formula: the fat evaluation of `f`. -/
def fVal (f : FatFam Y L E) {k : ℕ} {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n)
    (c : (MC.{u} k).obj n) (l : L.obj n) : E.obj n :=
  match c with
  | Sum.inl z => fatEvalApp f k y z.1.1.down l
  | Sum.inr r => (f k).app n (y, (r, l))

/-- The latching formula, through a chosen decomposition. -/
def latchVal (U : UFam Y L E) {k : ℕ} {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n)
    (hy : y ∈ (latch Y k).obj n) (c : (MC.{u} k).obj n) (l : L.obj n) : E.obj n :=
  (U hy.choose).app n (hy.choose_spec.choose_spec.choose_spec.choose,
    ((mcMap hy.choose_spec.choose_spec.choose).app n c, l))

lemma latchVal_eq {U : UFam Y L E} {k : ℕ} (h : NatBelow U k) {n : SimplexCategoryᵒᵖ}
    {y : (Y.obj (op ⦋k⦌)).obj n} (hy : y ∈ (latch Y k).obj n) {j : ℕ} (hj : j < k)
    (ε : ⦋k⦌ ⟶ ⦋j⦌) (z : (Y.obj (op ⦋j⦌)).obj n) (hz : y = (Y.map ε.op).app n z)
    (c : (MC.{u} k).obj n) (l : L.obj n) :
    latchVal U y hy c l = (U j).app n (z, ((mcMap ε).app n c, l)) :=
  latch_indep h hy.choose_spec.choose hj _ ε _ z
    (hy.choose_spec.choose_spec.choose_spec.choose_spec.symm.trans hz) c l

/-! ### The invariants of thinness and of the bottom -/

/-- A simplex of the cylinder part of `MC k`. -/
def mcInl {k : ℕ} {n : SimplexCategoryᵒᵖ} (x : (fatΔ.{u} k).obj n) (t : (Δ[1] : SSet.{u}).obj n)
    (ht : ¬ IsOne t) : (MC.{u} k).obj n :=
  Sum.inl ⟨(x, t), ht⟩

lemma mcMap_mcInl {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) {n : SimplexCategoryᵒᵖ} (x : (fatΔ.{u} k).obj n)
    (t : (Δ[1] : SSet.{u}).obj n) (ht : ¬ IsOne t) :
    (mcMap α).app n (mcInl x t ht) = mcInl ((fatMap α).app n x) t ht := rfl

lemma map_mcInl {k : ℕ} {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (x : (fatΔ.{u} k).obj n)
    (t : (Δ[1] : SSet.{u}).obj n) (ht : IsZero t) :
    (MC.{u} k).map φ (mcInl x t ht.not_isOne) =
      mcInl ((fatΔ.{u} k).map φ x) ((Δ[1] : SSet.{u}).map φ t) (IsZero.map ht φ).not_isOne :=
  cylMap_inl_of_not_isOne _ φ _ (IsZero.map ht φ).not_isOne

variable (K) in
/-- **Thinness on `K` below `k`.** -/
def KBelow (U : UFam Y L E) (gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E) (k : ℕ) : Prop :=
  ∀ j < k, ∀ {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋j⦌)).obj n) (c : (MC.{u} j).obj n)
    (l : L.obj n) (hl : l ∈ K.obj n),
    (U j).app n (y, (c, l)) = thinVal K gK y (cylRApp (fatπ j) n c) l hl

/-- **The bottom invariant below `k`.** -/
def BotBelow (U : UFam Y L E) (f : FatFam Y L E) (k : ℕ) : Prop :=
  ∀ j < k, ∀ {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋j⦌)).obj n) (x : (fatΔ.{u} j).obj n)
    (t : (Δ[1] : SSet.{u}).obj n) (ht : IsZero t) (l : L.obj n),
    (U j).app n (y, (mcInl x t ht.not_isOne, l)) = fatEvalApp f j y x.down l

/-! ### Boundary decompositions -/

/-- The cylinder over the boundary of `Δ[k]`. -/
abbrev mcBd (k : ℕ) : (MC.{u} k).Subcomplex := cylSub (fatπ k) (fatBd k) (∂Δ[k]) le_rfl

lemma exists_bd_dec {k : ℕ} {n : SimplexCategoryᵒᵖ} {c : (MC.{u} k).obj n}
    (hc : c ∈ (mcBd k).obj n) :
    ∃ (q : ℕ) (_ : q < k) (μ : ⦋q⦌ ⟶ ⦋k⦌) (c₀ : (MC.{u} q).obj n), c = (mcMap μ).app n c₀ := by
  rcases c with ⟨⟨⟨x⟩, t⟩, ht⟩ | r
  · have hx : ¬ Function.Surjective x.θ.toOrderHom := (mem_fatBd_iff ⟨x⟩).1 hc
    refine ⟨(image x.θ).len, lt_of_boundary (factorThruImage x.θ) (image.ι x.θ)
      (by rw [image.fac]; exact hx), image.ι x.θ,
      Sum.inl ⟨(ULift.up (FS.mk' (factorThruImage x.θ) x.s), t), ht⟩, ?_⟩
    change _ = (Sum.inl ⟨(ULift.up (FS.mk' (factorThruImage x.θ ≫ image.ι x.θ) x.s), t), ht⟩ :
      CylObj (fatπ k) n)
    rw [FS.mk'_fac]
    rfl
  · have hr : ¬ Function.Surjective (stdSimplex.objEquiv r).toOrderHom := hc
    refine ⟨(image (stdSimplex.objEquiv r)).len, lt_of_boundary (factorThruImage _) (image.ι _)
      (by rw [image.fac]; exact hr), image.ι (stdSimplex.objEquiv r),
      Sum.inr (stdSimplex.objEquiv.symm (factorThruImage (stdSimplex.objEquiv r))), ?_⟩
    change _ = (Sum.inr (stdSimplex.objEquiv.symm
      (factorThruImage (stdSimplex.objEquiv r) ≫ image.ι (stdSimplex.objEquiv r))) :
        CylObj (fatπ k) n)
    rw [image.fac]
    rfl

lemma cylRApp_mcMap {k k' : ℕ} (α : ⦋k⦌ ⟶ ⦋k'⦌) {n : SimplexCategoryᵒᵖ} (c : (MC.{u} k).obj n) :
    cylRApp (fatπ k') n ((mcMap α).app n c) =
      (SSet.stdSimplex.map α).app n (cylRApp (fatπ k) n c) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (mcMap_cylR α) n) c

/-! ### Agreement of the formulas on overlaps -/

section Overlaps

variable {U : UFam Y L E} {f : FatFam Y L E} {gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E} {k : ℕ}

lemma f_eq_thin (hfK : par K.ι f = thinFam Y gK) {i : ℕ} {n : SimplexCategoryᵒᵖ}
    (w : (Y.obj (op ⦋i⦌)).obj n) (r : (Δ[i] : SSet.{u}).obj n) (l : L.obj n) (hl : l ∈ K.obj n) :
    (f i).app n (w, (r, l)) = thinVal K gK w r l hl := by
  let z : (Y.obj (op ⦋i⦌) ⊗ (Δ[i] ⊗ (K : SSet.{u}))).obj n := (w, (r, ⟨l, hl⟩))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congr_fun hfK i) n) z

lemma fVal_K (hfK : par K.ι f = thinFam Y gK) {n : SimplexCategoryᵒᵖ}
    (y : (Y.obj (op ⦋k⦌)).obj n) (c : (MC.{u} k).obj n) (l : L.obj n) (hl : l ∈ K.obj n) :
    fVal f y c l = thinVal K gK y (cylRApp (fatπ k) n c) l hl := by
  rcases c with ⟨⟨⟨x⟩, t⟩, ht⟩ | r
  · change (f x.i).app n ((Y.map x.θ.op).app n y, (stdSimplex.objEquiv.symm x.s, l)) = _
    rw [f_eq_thin hfK _ _ _ hl, thinVal_compat]
    rfl
  · exact f_eq_thin hfK y r l hl

lemma latchVal_K (hN : NatBelow U k) (hK : KBelow K U gK k) {n : SimplexCategoryᵒᵖ}
    {y : (Y.obj (op ⦋k⦌)).obj n} (hy : y ∈ (latch Y k).obj n) (c : (MC.{u} k).obj n)
    (l : L.obj n) (hl : l ∈ K.obj n) :
    latchVal U y hy c l = thinVal K gK y (cylRApp (fatπ k) n c) l hl := by
  obtain ⟨j, hj, ε, z, hz⟩ := id hy
  rw [latchVal_eq hN hy hj ε z hz, hK j hj, cylRApp_mcMap, ← thinVal_compat, ← hz]

lemma bdCanon_K (hK : KBelow K U gK k) (hN : NatBelow U k) {n : SimplexCategoryᵒᵖ}
    (y : (Y.obj (op ⦋k⦌)).obj n) {c : (MC.{u} k).obj n} (hc : c ∈ (mcBd k).obj n)
    (l : L.obj n) (hl : l ∈ K.obj n) :
    bdCanon U y c l = thinVal K gK y (cylRApp (fatπ k) n c) l hl := by
  obtain ⟨q, hq, μ, c₀, rfl⟩ := exists_bd_dec hc
  rw [← bd_indep hN hq, hK q hq, thinVal_compat, cylRApp_mcMap]

lemma latchVal_bd (hN : NatBelow U k) {n : SimplexCategoryᵒᵖ} {y : (Y.obj (op ⦋k⦌)).obj n}
    (hy : y ∈ (latch Y k).obj n) {c : (MC.{u} k).obj n} (hc : c ∈ (mcBd k).obj n) (l : L.obj n) :
    latchVal U y hy c l = bdCanon U y c l := by
  obtain ⟨q, hq, μ, c₀, rfl⟩ := exists_bd_dec hc
  obtain ⟨j, hj, ε, z, hz⟩ := id hy
  rw [latchVal_eq hN hy hj ε z hz, mcMap_comp_apply, ← hN.apply (μ ≫ ε) hq hj, Ymap_comp_apply,
    ← hz, bd_indep hN hq]

lemma latchVal_bot (hN : NatBelow U k) (hB : BotBelow U f k) {n : SimplexCategoryᵒᵖ}
    {y : (Y.obj (op ⦋k⦌)).obj n} (hy : y ∈ (latch Y k).obj n) (x : (fatΔ.{u} k).obj n)
    (t : (Δ[1] : SSet.{u}).obj n) (ht : IsZero t) (l : L.obj n) :
    latchVal U y hy (mcInl x t ht.not_isOne) l = fatEvalApp f k y x.down l := by
  obtain ⟨j, hj, ε, z, hz⟩ := id hy
  refine (latchVal_eq hN hy hj ε z hz _ _).trans ?_
  refine (hB j hj z ((fatMap ε).app n x) t ht l).trans ?_
  change (f x.down.i).app n ((Y.map (x.down.θ ≫ ε).op).app n z, _) =
    (f x.down.i).app n ((Y.map x.down.θ.op).app n y, _)
  rw [Ymap_comp_apply, ← hz]
  rfl

lemma bdCanon_bot (hB : BotBelow U f k) {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n)
    (x : (fatΔ.{u} k).obj n) (hx : x ∈ (fatBd k).obj n) (t : (Δ[1] : SSet.{u}).obj n)
    (ht : IsZero t) (l : L.obj n) :
    bdCanon U y (mcInl x t ht.not_isOne) l = fatEvalApp f k y x.down l := by
  have hb : (image x.down.θ).len < k := lt_of_boundary (factorThruImage x.down.θ)
    (image.ι x.down.θ) (by rw [image.fac]; exact (mem_fatBd_iff x).1 hx)
  refine (hB _ hb ((Y.map (image.ι x.down.θ).op).app n y)
    ⟨FS.mk' (factorThruImage x.down.θ) x.down.s⟩ t ht l).trans ?_
  change (f x.down.i).app n ((Y.map (factorThruImage x.down.θ).op).app n
      ((Y.map (image.ι x.down.θ).op).app n y), _) =
    (f x.down.i).app n ((Y.map x.down.θ.op).app n y, _)
  rw [← Ymap_comp_apply, image.fac]
  rfl

end Overlaps

/-! ### The stage map -/

section Stage

variable (U : UFam Y L E) (f : FatFam Y L E) (gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E) {k : ℕ}

open Classical in
variable (K) in
/-- **The prescribed values of a stage.** -/
def stageApp {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) (c : (MC.{u} k).obj n)
    (l : L.obj n) : E.obj n :=
  if hl : l ∈ K.obj n then thinVal K gK y (cylRApp (fatπ k) n c) l hl
  else if hy : y ∈ (latch Y k).obj n then latchVal U y hy c l
  else if c ∈ (mcBd k).obj n then bdCanon U y c l
  else fVal f y c l

variable {U f gK}

lemma stageApp_K {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) (c : (MC.{u} k).obj n)
    {l : L.obj n} (hl : l ∈ K.obj n) :
    stageApp K U f gK y c l = thinVal K gK y (cylRApp (fatπ k) n c) l hl := dite_eq_left hl

lemma stageApp_L (hN : NatBelow U k) (hK : KBelow K U gK k) {n : SimplexCategoryᵒᵖ}
    {y : (Y.obj (op ⦋k⦌)).obj n} (hy : y ∈ (latch Y k).obj n) (c : (MC.{u} k).obj n)
    (l : L.obj n) :
    stageApp K U f gK y c l = latchVal U y hy c l := by
  by_cases hl : l ∈ K.obj n
  · rw [stageApp_K _ _ hl, latchVal_K hN hK hy _ _ hl]
  · rw [stageApp, dite_eq_right hl, dite_eq_left hy]

lemma stageApp_B (hN : NatBelow U k) (hK : KBelow K U gK k) {n : SimplexCategoryᵒᵖ}
    (y : (Y.obj (op ⦋k⦌)).obj n) {c : (MC.{u} k).obj n} (hc : c ∈ (mcBd k).obj n) (l : L.obj n) :
    stageApp K U f gK y c l = bdCanon U y c l := by
  by_cases hl : l ∈ K.obj n
  · rw [stageApp_K _ _ hl, bdCanon_K hK hN _ hc _ hl]
  · by_cases hy : y ∈ (latch Y k).obj n
    · rw [stageApp_L hN hK hy, latchVal_bd hN hy hc]
    · rw [stageApp, dite_eq_right hl, dite_eq_right hy, ite_eq_left hc]

lemma stageApp_F (hN : NatBelow U k) (hK : KBelow K U gK k) (hB : BotBelow U f k)
    (hfK : par K.ι f = thinFam Y gK) {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n)
    (x : (fatΔ.{u} k).obj n) (t : (Δ[1] : SSet.{u}).obj n) (ht : IsZero t) (l : L.obj n) :
    stageApp K U f gK y (mcInl x t ht.not_isOne) l = fatEvalApp f k y x.down l := by
  by_cases hl : l ∈ K.obj n
  · rw [stageApp_K _ _ hl]
    exact (fVal_K hfK y _ l hl).symm
  · by_cases hy : y ∈ (latch Y k).obj n
    · rw [stageApp_L hN hK hy]
      exact latchVal_bot hN hB hy x t ht l
    · by_cases hc : x ∈ (fatBd k).obj n
      · rw [stageApp_B hN hK y (c := mcInl x t ht.not_isOne) hc]
        exact bdCanon_bot hB y x hc t ht l
      · rw [stageApp, dite_eq_right hl, dite_eq_right hy,
          ite_eq_right (show ¬ (mcInl x t ht.not_isOne ∈ (mcBd k).obj n) from hc)]
        rfl

/-! #### Naturality of the four formulas -/

lemma cylRApp_map' {k : ℕ} {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n') (c : (MC.{u} k).obj n) :
    cylRApp (fatπ k) n' ((MC.{u} k).map φ c) = (Δ[k] : SSet.{u}).map φ (cylRApp (fatπ k) n c) :=
  cylRApp_map _ φ c

lemma latchVal_natural (hN : NatBelow U k) {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n')
    {y : (Y.obj (op ⦋k⦌)).obj n} (hy : y ∈ (latch Y k).obj n)
    (hy' : (Y.obj (op ⦋k⦌)).map φ y ∈ (latch Y k).obj n') (c : (MC.{u} k).obj n) (l : L.obj n) :
    latchVal U ((Y.obj (op ⦋k⦌)).map φ y) hy' ((MC.{u} k).map φ c) (L.map φ l) =
      E.map φ (latchVal U y hy c l) := by
  obtain ⟨j, hj, ε, z, hz⟩ := id hy
  rw [latchVal_eq hN hy hj ε z hz,
    latchVal_eq hN hy' hj ε ((Y.obj (op ⦋j⦌)).map φ z)
      (by rw [hz]; exact (NatTrans.naturality_apply (Y.map ε.op) φ z).symm)]
  let w : (Y.obj (op ⦋j⦌) ⊗ (MC.{u} j ⊗ L)).obj n := (z, ((mcMap ε).app n c, l))
  rw [← NatTrans.naturality_apply (U j) φ w]
  change _ = (U j).app n' ((Y.obj (op ⦋j⦌)).map φ z, ((MC.{u} j).map φ ((mcMap ε).app n c), L.map φ l))
  rw [← NatTrans.naturality_apply (mcMap ε) φ c]

lemma bdCanon_natural (hN : NatBelow U k) {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n')
    (y : (Y.obj (op ⦋k⦌)).obj n) {c : (MC.{u} k).obj n} (hc : c ∈ (mcBd k).obj n) (l : L.obj n) :
    bdCanon U ((Y.obj (op ⦋k⦌)).map φ y) ((MC.{u} k).map φ c) (L.map φ l) =
      E.map φ (bdCanon U y c l) := by
  obtain ⟨q, hq, μ, c₀, rfl⟩ := exists_bd_dec hc
  rw [← bd_indep hN hq, ← NatTrans.naturality_apply (mcMap μ) φ c₀, ← bd_indep hN hq]
  let w : (Y.obj (op ⦋q⦌) ⊗ (MC.{u} q ⊗ L)).obj n := ((Y.map μ.op).app n y, (c₀, l))
  rw [← NatTrans.naturality_apply (U q) φ w]
  change _ = (U q).app n' ((Y.obj (op ⦋q⦌)).map φ ((Y.map μ.op).app n y), _)
  rw [← NatTrans.naturality_apply (Y.map μ.op) φ y]
  rfl

end Stage

/-! ### The stage map and the extension step -/

section Step

variable {U : UFam Y L E} {f : FatFam Y L E} {gK : Fat.diag Y ⊗ (K : SSet.{u}) ⟶ E} {k : ℕ}
  (hN : NatBelow U k) (hK : KBelow K U gK k) (hB : BotBelow U f k) (hf : CompatAll f)
  (hfK : par K.ι f = thinFam Y gK)

lemma mem_stage_K {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) (c : (MC.{u} k).obj n)
    {l : L.obj n} (hl : l ∈ K.obj n) :
    ((y, (c, l)) : (Y.obj (op ⦋k⦌) ⊗ (MC.{u} k ⊗ L)).obj n) ∈ (stageSub Y K k).obj n :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hl)))

lemma mem_stage_L {n : SimplexCategoryᵒᵖ} {y : (Y.obj (op ⦋k⦌)).obj n} (hy : y ∈ (latch Y k).obj n)
    (c : (MC.{u} k).obj n) (l : L.obj n) :
    ((y, (c, l)) : (Y.obj (op ⦋k⦌) ⊗ (MC.{u} k ⊗ L)).obj n) ∈ (stageSub Y K k).obj n :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hy)

lemma mem_stage_B {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) {c : (MC.{u} k).obj n}
    (hc : c ∈ (mcBd k).obj n) (l : L.obj n) :
    ((y, (c, l)) : (Y.obj (op ⦋k⦌) ⊗ (MC.{u} k ⊗ L)).obj n) ∈ (stageSub Y K k).obj n :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inr (Or.inl hc))))

lemma mem_stage_F {n : SimplexCategoryᵒᵖ} (y : (Y.obj (op ⦋k⦌)).obj n) {c : (MC.{u} k).obj n}
    (hc : c ∈ (cylBot (fatπ k)).obj n) (l : L.obj n) :
    ((y, (c, l)) : (Y.obj (op ⦋k⦌) ⊗ (MC.{u} k ⊗ L)).obj n) ∈ (stageSub Y K k).obj n :=
  (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inr (Or.inr hc))))

include hN hK hB hf hfK in
/-- **The stage map** on the stage subcomplex. -/
def stageMap : (stageSub Y K k : SSet.{u}) ⟶ E where
  app n := TypeCat.ofHom fun w => stageApp K U f gK w.1.1 w.1.2.1 w.1.2.2
  naturality n n' φ := by
    ext ⟨⟨y, c, l⟩, hw⟩
    change stageApp K U f gK ((Y.obj (op ⦋k⦌)).map φ y) ((MC.{u} k).map φ c) (L.map φ l) =
      E.map φ (stageApp K U f gK y c l)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hw with h1 | hy
    · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h1 with hl | hc
      · rw [stageApp_K _ _ (K.map φ hl), stageApp_K _ _ hl, cylRApp_map', thinVal_natural]
      · rcases hc with hb | hb
        · rw [stageApp_B hN hK _ ((mcBd k).map φ hb), stageApp_B hN hK _ hb,
            bdCanon_natural hN φ y hb]
        · rcases c with ⟨⟨x, t⟩, ht⟩ | r
          · have hz : IsZero t := hb
            change stageApp K U f gK _ ((MC.{u} k).map φ (mcInl x t hz.not_isOne)) _ =
              E.map φ (stageApp K U f gK y (mcInl x t hz.not_isOne) l)
            rw [map_mcInl φ x t hz, stageApp_F hN hK hB hfK _ _ _ (IsZero.map hz φ),
              stageApp_F hN hK hB hfK _ _ _ hz]
            exact fatEvalApp_natural f hf φ y x.down l
          · exact (hb : False).elim
    · rw [stageApp_L hN hK ((latch Y k).map φ hy), stageApp_L hN hK hy, latchVal_natural hN φ hy]

end Step

end FatReal

end StableAdams.EtaleHomotopyType
