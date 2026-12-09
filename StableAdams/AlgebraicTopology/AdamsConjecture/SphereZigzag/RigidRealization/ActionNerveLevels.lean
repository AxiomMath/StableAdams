module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.LabelGroup
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite nerve degrees of the analytic action nerve, realized

For a block presentation over `Spec ℂ`, a grading `I` and a nerve degree `r`:

* `piFinProdIso`, `levelPtHomeo`. Points of an action-nerve level `X ⊗ G^r` are pairs `(x, g)`.
  `levelPtHomeo_apply` matches `nervePts`. `levelPtHomeo_nerveMap` gives faces and degeneracies on
  points: `(x · P_{α 0}, (P_{α k}⁻¹ P_{α(k+1)})_k)`, `nervePts_nerveMap`.
* `rowSimp r`: the degree-`r` row `s ↦ O_I(s) ⊗ K_I^r` of `actionBisimplicial`.
  `rowBlockHomeo`, `rowBlockIso`: its split-cone block presentation with constant factor
  `rowK = H_I(ℂ) × K_I(ℂ)^r`, natural in `s` (the analogue of `oiBlockIso`).
* **`rowReal r : Qk(anSO(O_I ⊗ K_I^r)) ≃ₜ |O_I| × K_I(ℂ)^r`**: `canonHomeo` (through `realProd`), the block
  presentation and `oIReal`. `tailHomeo` performs the k-product rearrangement, which is ordinary because
  `K_I(ℂ)^r` is locally compact Hausdorff. Generator formula **`rowReal_mk`**: `[s, (o, g), t] ↦ ([s, o, t], g)`.
* `realNerveAct`: the realized right action of `K_I(ℂ)` on `|O_I|` (`actQ` through `kiPt`; `rfl`-equal
  to `actM` along `ptLabHomeo`, `realNerveAct_act`).
* **`rowReal_nerveMap`**: for every simplicial operator `α`, on every point,
  `rowReal ∘ Qk(α^*) = α^*_{real} ∘ rowReal`. This covers all faces and degeneracies, with successive source
  states evaluated by the realized action.

This is a degreewise statement for the structured rows. It is not a diagonal-versus-iterated realization
theorem.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat MonObj StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

/-- `∏ᶜ` over `Fin r` is the ordered finite product. -/
def piFinProdIso {C : Type*} [Category C] [CartesianMonoidalCategory C] [HasFiniteProducts C] (r : ℕ) (G : C) :
    (∏ᶜ fun _ : Fin r => G) ≅ finProd r (fun _ => G) where
  hom := finLift _ fun k => Pi.π _ k
  inv := Pi.lift fun k => finπ _ k
  hom_inv_id := Pi.hom_ext _ _ fun k => by simp [finLift_π]
  inv_hom_id := finProd_ext _ fun k => by simp [finLift_π]

theorem prodPt_fst {X Y : Over SpecC} (p : Pt (X ⊗ Y).hom) :
    (prodPtHomeomorph X.hom Y.hom p).1 = (ptE X).symm (ptE _ p ≫ fst X Y) := rfl

theorem prodPt_snd {X Y : Over SpecC} (p : Pt (X ⊗ Y).hom) :
    (prodPtHomeomorph X.hom Y.hom p).2 = (ptE Y).symm (ptE _ p ≫ snd X Y) := rfl

/-- Points of an action-nerve level `X ⊗ G^r` are pairs `(x, g)`. -/
def levelPtHomeo (X G : Over SpecC) (r : ℕ) : Pt (nerveObj X G r).hom ≃ₜ Pt X.hom × (Fin r → Pt G.hom) :=
  (prodPtHomeomorph X.hom _).trans ((Homeomorph.refl _).prodCongr
    ((TopCat.homeoOfIso (ptFunctor.mapIso (piFinProdIso r G))).trans (finProdPtHomeo _)))

theorem levelPtHomeo_apply (X G : Over SpecC) (r : ℕ) (p : Pt (nerveObj X G r).hom) :
    levelPtHomeo X G r p = ((ptE X).symm (nervePts _ (ptE _ p)).1, fun k => (ptE G).symm ((nervePts _ (ptE _ p)).2 k)) := by
  refine Prod.ext rfl (funext fun k => ?_)
  refine (finProdPtHomeo_apply (fun _ : Fin r => G) _ k).trans ?_
  congr 1
  change (ptE _ p ≫ snd _ _ ≫ finLift _ fun k => Pi.π _ k) ≫ finπ _ k = ptE _ p ≫ snd _ _ ≫ Pi.π _ k
  rw [Category.assoc, Category.assoc, finLift_π]

theorem ptE_inv' {G : Over SpecC} [CategoryTheory.GrpObj G] (a : Pt G.hom) : ptE G a⁻¹ = (ptE G a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← ptHomEquiv_mul, inv_mul_cancel, ptHomEquiv_one]

theorem ptE_prefixProd' {G : Over SpecC} [CategoryTheory.GrpObj G] {r : ℕ} (g : Fin r → Pt G.hom) (m : Fin (r + 1)) :
    ptE G (prefixProd g m) = prefixProd (fun k => ptE G (g k)) m := by
  induction m using Fin.induction with
  | zero => rw [prefixProd_zero, prefixProd_zero, ptHomEquiv_one]
  | succ k ih => rw [prefixProd_succ, prefixProd_succ, ptHomEquiv_mul, ih]

/-- **Faces and degeneracies on points**: for an internal right action `A` over `ℂ` and a point
`(x, g)` of `X ⊗ G^r`, the operator `α^*` gives `(x · P_{α 0}, (P_{α k}⁻¹ P_{α(k+1)})_k)`. -/
theorem levelPtHomeo_nerveMap {X G : Over SpecC} [CategoryTheory.GrpObj G] (A : InternalRightAct X G) {q r : ℕ}
    (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r) (x : Pt (nerveObj X G r).hom) :
    levelPtHomeo X G q (ptFunctor.map (StableAdams.AlgebraicPermutativeCategories.nerveMap A α) x) =
      ((ptE X).symm (lift (ptE X (levelPtHomeo X G r x).1)
          (ptE G (prefixProd (levelPtHomeo X G r x).2 (α.toOrderHom 0))) ≫ A.act),
        fun k => (prefixProd (levelPtHomeo X G r x).2 (α.toOrderHom k.castSucc))⁻¹ *
          prefixProd (levelPtHomeo X G r x).2 (α.toOrderHom k.succ)) := by
  have hm : ptE _ (ptFunctor.map (StableAdams.AlgebraicPermutativeCategories.nerveMap A α) x) = ptE _ x ≫ StableAdams.AlgebraicPermutativeCategories.nerveMap A α := rfl
  have hx := levelPtHomeo_apply X G r x
  have hy := levelPtHomeo_apply X G q (ptFunctor.map (StableAdams.AlgebraicPermutativeCategories.nerveMap A α) x)
  rw [hm, nervePts_nerveMap] at hy
  have h1 : ptE X (levelPtHomeo X G r x).1 = (nervePts _ (ptE _ x)).1 := by
    rw [hx]; exact Equiv.apply_symm_apply _ _
  have h2 : ∀ j, ptE G ((levelPtHomeo X G r x).2 j) = (nervePts _ (ptE _ x)).2 j := fun j => by
    rw [hx]; exact Equiv.apply_symm_apply _ _
  have hpre : ∀ m, ptE G (prefixProd (levelPtHomeo X G r x).2 m) = prefixProd (nervePts _ (ptE _ x)).2 m :=
    fun m => by rw [ptE_prefixProd']; congr 1; funext j; exact h2 j
  rw [hy]
  refine Prod.ext ?_ (funext fun k => ?_)
  · rw [h1, hpre]; rfl
  · apply (ptE G).injective
    rw [Equiv.apply_symm_apply, ptHomEquiv_mul, ptE_inv', hpre, hpre]
    rfl

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

variable (P) in
/-- The degree-`r` row `s ↦ O_I(s) ⊗ K_I^r` of the bisimplicial action nerve. -/
abbrev rowSimp (r : ℕ) : SimplicialObject (Over SpecC) :=
  (actionBisimplicial (actSimp P I Finset.univ)).flip.obj (Opposite.op (SimplexCategory.mk r))

variable (P) in
/-- The constant factor of the degree-`r` row: comparison coordinates and `r` labels. -/
abbrev rowK (r : ℕ) : Type := KH (P := P) I × (Fin r → Pt (P.KI I).hom)

instance lc_ptKI : LocallyCompactSpace (Pt (P.KI I).hom) := (kiPt I).isOpenEmbedding.locallyCompactSpace
instance t2_ptKI : T2Space (Pt (P.KI I).hom) := (kiPt I).isEmbedding.t2Space

/-- Degreewise: points of the degree-`r` row as the block product with constant factor `rowK`. -/
def rowBlockHomeo (r : ℕ) (s : SimplexCategoryᵒᵖ) :
    (anSO (rowSimp P I r)).obj s ≃ₜ (B.BP (rI I) (rowK P I r)).obj s :=
  haveI : IsGeneratedBy StableAdams.ArithmeticFractureSquare.CompactTest.tests.{0} (rowK P I r × ∀ k, StableAdams.SimplicialSpaceRealization.DPt (U := B.U (rI I k))
      (A := B.A (rI I k)) s.unop) := StableAdams.ArithmeticFractureSquare.CompactTest.isGeneratedBy_of_locallyCompact _
  (levelPtHomeo _ _ r).trans (((oiPtHomeo I s).prodCongr (Homeomorph.refl _)).trans
    ((((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _))).trans
      (Homeomorph.prodAssoc _ _ _).symm).trans
    (((Homeomorph.refl _).prodCongr
      (Homeomorph.piCongrRight fun k => TopCat.homeoOfIso ((B.e (rI I k)).app s))).trans
    (IsGeneratedBy.homeomorph (X := StableAdams.ArithmeticFractureSquare.CompactTest.tests.{0}) (Y := rowK P I r × ∀ k, StableAdams.SimplicialSpaceRealization.DPt
      (U := B.U (rI I k)) (A := B.A (rI I k)) s.unop)).symm)))

theorem bq_rowBlockHomeo (r : ℕ) (s : SimplexCategoryᵒᵖ) (x : (anSO (rowSimp P I r)).obj s) :
    B.bq (rowBlockHomeo B I r s x) =
      (((oiPtHomeo I s (levelPtHomeo _ _ r x).1).1, (levelPtHomeo _ _ r x).2),
        fun k => (B.e (rI I k)).hom.app s ((oiPtHomeo I s (levelPtHomeo _ _ r x).1).2 k)) := rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem levelPtHomeo_map (r : ℕ) {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') (x : (anSO (rowSimp P I r)).obj s) :
    levelPtHomeo _ _ r ((anSO (rowSimp P I r)).map α x) =
      ((anSO (OIsimp P I Finset.univ)).map α (levelPtHomeo _ _ r x).1, (levelPtHomeo _ _ r x).2) := by
  have h : ptE ((rowSimp P I r).obj s') ((anSO (rowSimp P I r)).map α x) =
      ptE ((rowSimp P I r).obj s) x ≫ (P.OISmap I Finset.univ α ▷ ∏ᶜ fun _ : Fin r => P.KI I) := rfl
  refine Prod.ext ?_ (funext fun k => ?_)
  · apply (ptE _).injective
    change ptE _ ((anSO (rowSimp P I r)).map α x) ≫ fst _ _ = (ptE _ x ≫ fst _ _) ≫ P.OISmap I Finset.univ α
    rw [h]
    exact (Category.assoc _ _ _).trans ((congrArg _ (whiskerRight_fst _ _)).trans (Category.assoc _ _ _).symm)
  · have e1 := levelPtHomeo_apply _ _ r ((anSO (rowSimp P I r)).map α x)
    have e2 := levelPtHomeo_apply _ _ r x
    refine (congrArg (fun p => p.2 k) e1).trans ((congrArg (ptE (P.KI I)).symm ?_).trans
      (congrArg (fun p => p.2 k) e2).symm)
    change ptE _ ((anSO (rowSimp P I r)).map α x) ≫ snd _ _ ≫ Pi.π _ k = ptE _ x ≫ snd _ _ ≫ Pi.π _ k
    rw [h]
    exact (Category.assoc _ _ _).trans (congrArg _ (whiskerRight_snd_assoc _ _ _))

/-- **The block presentation of the degree-`r` row**: `anSO(O_I ⊗ K_I^r) ≅ (H_I × K_I(ℂ)^r) ×ₖ ∏ₜ Z^{i_t}`. -/
def rowBlockIso (r : ℕ) : anSO (rowSimp P I r) ≅ B.BP (rI I) (rowK P I r) :=
  NatIso.ofComponents (fun s => TopCat.isoOfHomeo (rowBlockHomeo B I r s)) fun {s s'} α => by
    ext x
    change B.bq (rowBlockHomeo B I r s' ((anSO (rowSimp P I r)).map α x)) =
      B.bq ((B.BP (rI I) (rowK P I r)).map α (rowBlockHomeo B I r s x))
    rw [bq_rowBlockHomeo, bq_map, bq_rowBlockHomeo, levelPtHomeo_map]
    have hn := oiPtHomeo_natural α (levelPtHomeo _ _ r x).1
    refine Prod.ext_iff.2 ⟨Prod.ext_iff.2 ⟨congrArg (fun p => p.1) hn, rfl⟩, funext fun k => ?_⟩
    exact (congrArg (fun z => (B.e (rI I k)).hom.app s' (z.2 k)) hn).trans
      (ConcreteCategory.congr_hom ((B.e (rI I k)).hom.naturality α) _)

/-- The realized singleton factor `∏ₜ |X^{i_t}|`. -/
abbrev XR : Type := ∀ k, B.Xr (rI I k)

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
/-- Rearranging a k-ified triple product with a locally compact Hausdorff middle factor. -/
def tailHomeo {A K X O : Type} [TopologicalSpace A] [TopologicalSpace K] [TopologicalSpace X] [TopologicalSpace O]
    [LocallyCompactSpace K] [T2Space K] (e : O ≃ₜ kify.{0} (A × X)) : kify.{0} ((A × K) × X) ≃ₜ O × K :=
  (kifyHomeomorph ((((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _))).trans
    (Homeomorph.prodAssoc _ _ _).symm))).trans
  ((kifyHomeomorph (Homeomorph.prodComm _ _)).trans
  ((kProdKifyHomeomorph K (A × X)).symm.trans
  ((kifyHomeomorph (Homeomorph.prodComm _ _)).trans
  ((kProdHomeomorphProd (X := kify.{0} (A × X)) K).trans (e.symm.prodCongr (Homeomorph.refl _))))))

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem tailHomeo_apply {A K X O : Type} [TopologicalSpace A] [TopologicalSpace K] [TopologicalSpace X]
    [TopologicalSpace O] [LocallyCompactSpace K] [T2Space K] (e : O ≃ₜ kify.{0} (A × X)) (a : A) (k : K) (x : X) :
    tailHomeo e (WithGeneratedByTopology.equiv.symm ((a, k), x)) = (e.symm (WithGeneratedByTopology.equiv.symm (a, x)), k) :=
  rfl

/-- **The degree-`r` row, realized**: `Qk(anSO(O_I ⊗ K_I^r)) ≃ₜ |O_I| × K_I(ℂ)^r` (split-cone
`canonHomeo` via `realProd`, the block presentation `rowBlockIso`, `oIReal`; locally compact `K_I(ℂ)^r` makes
the k-product ordinary). -/
def rowReal (r : ℕ) : StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r)) ≃ₜ OIQ P I × (Fin r → Pt (P.KI I).hom) :=
  (kifyHomeomorph (StableAdams.SimplicialSpaceRealization.qIso (rowBlockIso B I r))).trans
    ((B.realProd (rI I) (rowK P I r)).trans (tailHomeo (B.oIReal I)))

/-- **The generator formula**: `[s, (o, g₁, …, g_r), t] ↦ ([s, o, t], (g₁, …, g_r))`. -/
theorem rowReal_mk (r : ℕ) (s : SimplexCategory) (p : (anSO (rowSimp P I r)).obj (Opposite.op s))
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    rowReal B I r (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I r)) s p t)) =
      (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s
        (levelPtHomeo _ _ r p).1 t), (levelPtHomeo _ _ r p).2) := by
  have h0 : kifyHomeomorph (StableAdams.SimplicialSpaceRealization.qIso (rowBlockIso B I r))
      (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I r)) s p t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := B.BP (rI I) (rowK P I r)) s
        (rowBlockHomeo B I r (Opposite.op s) p) t) := rfl
  have h1 := B.realProd_mk (r := rI I) (K := rowK P I r) s (rowBlockHomeo B I r (Opposite.op s) p) t
  have h2 : (B.realProd (rI I) (rowK P I r)) (WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := B.BP (rI I) (rowK P I r)) s (rowBlockHomeo B I r (Opposite.op s) p) t)) =
      WithGeneratedByTopology.equiv.symm ((((oiPtHomeo I (Opposite.op s) (levelPtHomeo _ _ r p).1).1,
        (levelPtHomeo _ _ r p).2), fun k => B.mkR s ((oiPtHomeo I (Opposite.op s) (levelPtHomeo _ _ r p).1).2 k) t) :
          kify.{0} (rowK P I r × XR B I)) := by
    rw [h1]
    congr 2
    funext k
    exact congrArg (fun z => B.mkR s z t) (B.e_inv_hom _ _ _)
  have h3 := B.oIReal_mk (I := I) s (levelPtHomeo _ _ r p).1 t
  rw [rowReal, Homeomorph.trans_apply, Homeomorph.trans_apply, h0, h2, tailHomeo_apply, ← h3,
    Homeomorph.symm_apply_apply]

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

section RealizedNerve

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay


namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

include hV in
/-- The realized right action of `K_I(ℂ)` on `|O_I|` (`actQ` through `kiPt`; by `rfl` this is
`actM y (ptLabHomeo g)`). -/
def realNerveAct : RightActData (OIQ P I) (Pt (P.KI I).hom) where
  act y g := actQ B hG y (kiPt I g)
  act_one y := by
    show actQ B hG y (kiPt I 1) = y
    rw [kiPt_one]; exact actQ_one B hG hV y
  act_mul y g h := by
    show actQ B hG (actQ B hG y (kiPt I g)) (kiPt I h) = actQ B hG y (kiPt I (g * h))
    rw [kiPt_mul, actQ_mul B hG hV]

theorem realNerveAct_act (y : OIQ P I) (g : Pt (P.KI I).hom) :
    (realNerveAct B hG I hV).act y g = actM B hG y (ptLabHomeo B hG I g) := rfl

variable (P) in
/-- The nerve-direction operator `α^*` on the degree-`r` rows, as a map of simplicial schemes. -/
abbrev rowMap {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r) : rowSimp P I r ⟶ rowSimp P I q :=
  (actionBisimplicial (actSimp P I Finset.univ)).flip.map α.op

include hV in
/-- **Faces and degeneracies of the realized degree-`r` rows**: on every point,
`rowReal ∘ |α^*| = α^*_{real} ∘ rowReal`, with `α^*_{real}(y, g) = (y · ℓ(P_{α 0}), (P_{α k}⁻¹ P_{α (k+1)})_k)`
for the realized action through the label bridge (successive source states). -/
theorem rowReal_nerveMap {q r : ℕ} (α : SimplexCategory.mk q ⟶ SimplexCategory.mk r)
    (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r))) :
    rowReal B I q (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rowMap P I α) ptFunctor) z) =
      nerveOp (realNerveAct B hG I hV) α (rowReal B I r z) := by
  obtain ⟨s, p, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv z)
  have hz' : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t) := by rw [hz]; rfl
  subst hz'
  have e0 : StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rowMap P I α) ptFunctor)
      (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I r)) s p t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I q)) s
        (ptFunctor.map (StableAdams.AlgebraicPermutativeCategories.nerveMap (P.actIS I (Opposite.op s) Finset.univ) α) p) t) := rfl
  have hL := levelPtHomeo_nerveMap (P.actIS I (Opposite.op s) Finset.univ) α p
  refine (congrArg (rowReal B I q) e0).trans ((rowReal_mk B I q s _ t).trans ?_)
  rw [rowReal_mk]
  refine Prod.ext ?_ ((congrArg Prod.snd hL).trans rfl)
  exact (congrArg (fun z => WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s z t)) (congrArg Prod.fst hL)).trans
    (actQ_mk B hG hV s (levelPtHomeo _ _ r p).1 (prefixProd (levelPtHomeo _ _ r p).2 (α.toOrderHom 0)) t).symm

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

end RealizedNerve
