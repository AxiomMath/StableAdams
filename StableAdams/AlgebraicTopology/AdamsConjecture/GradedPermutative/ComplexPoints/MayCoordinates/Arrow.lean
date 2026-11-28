module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Object
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized fixed-index arrows: the actual `K_I`-action is the May target

* `kiPt : K_I(ℂ) ≃ₜ (∏ₜ G_{i_t}(ℂ)) × H_I(ℂ)` (the actual factor projections);
* `actOI`: the degreewise analytic action of `K_I` on `O_I` (the point map of the actual `actIS`);
  `oiPtHomeo_actOI`: in coordinates it is `(c_T h_T, x_t g_t)`;
* `oIFiber_actOI`: after realization, the coordinates of `[s, o·g, t]` are `(x g, c h)`;
* `oIArrow_src_tgt`: the May arrow with coordinates `(x, c; g, h)` runs from the realized
  class of `o` to the realized class of `o·g` — the realized actual action is the
  action-category target map, with every singleton and comparison label retained.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace BlockPres

open GradedPermCat

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} {I : Fin n → ℕ}

/-- Analytic points of `K_I = G^I × H_I`. -/
def kiPt (I : Fin n → ℕ) : Pt (P.KI I).hom ≃ₜ (∀ t : Fin n, P.GP (I t)) × KH (P := P) I :=
  (prodPtHomeomorph _ _).trans (Homeomorph.prodCongr (finProdPtHomeo _) (finProdPtHomeo _))

theorem kiPt_fst (g : Pt (P.KI I).hom) (t : Fin n) :
    (kiPt I g).1 t = (ptE _).symm (ptE _ g ≫ P.gc I t) := by
  show finProdPtHomeo _ (prodPt _ _ g).1 t = _
  rw [finProdPtHomeo_apply]
  rfl

theorem kiPt_snd (g : Pt (P.KI I).hom) (k) :
    (kiPt I g).2 k = (ptE _).symm (ptE _ g ≫ P.hc I ≫ finπ _ k) := by
  show finProdPtHomeo _ (prodPt _ _ g).2 k = _
  rw [finProdPtHomeo_apply]
  rfl

/-- The degreewise analytic action of `K_I` on `O_I`. -/
def actOI (s : SimplexCategoryᵒᵖ) (o : Pt (P.OIS I s Finset.univ).hom) (g : Pt (P.KI I).hom) :
    Pt (P.OIS I s Finset.univ).hom :=
  (ptE _).symm (lift (ptE _ o) (ptE _ g) ≫ (P.actIS I s Finset.univ).act)

/-- In coordinates the analytic action is `(x_t, c_T)(g_t, h_T) = (x_t g_t, c_T h_T)`. -/
theorem oiPtHomeo_actOI (s : SimplexCategoryᵒᵖ) (o : Pt (P.OIS I s Finset.univ).hom) (g : Pt (P.KI I).hom) :
    oiPtHomeo I s (actOI s o g) = (fun k => (oiPtHomeo I s o).1 k * (kiPt I g).2 k,
      fun k => actAn ((oiPtHomeo I s o).2 k) ((kiPt I g).1 (sEnum Finset.univ k))) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show (oiPtHomeo I s (actOI s o g)).1 k = (oiPtHomeo I s o).1 k * (kiPt I g).2 k
    apply (ptE _).injective
    rw [oiPtHomeo_fst, oiPtHomeo_fst, kiPt_snd, ptE_mul, ptE_symm_apply, ptE_symm_apply, ptE_symm_apply,
      actOI, ptE_symm_apply]
    show lift (ptE _ o) (ptE _ g) ≫ P.actMap I s Finset.univ ≫ P.cc I s Finset.univ ≫ finπ _ k = _
    rw [actMap_cc_assoc, mul_finπ, Category.assoc, Category.assoc]
  · show (oiPtHomeo I s (actOI s o g)).2 k = actAn ((oiPtHomeo I s o).2 k) ((kiPt I g).1 (sEnum Finset.univ k))
    apply (ptE _).injective
    simp only [oiPtHomeo_snd, kiPt_fst, actAn, actOI, ptE_symm_apply]
    show lift (ptE _ o) (ptE _ g) ≫ P.actMap I s Finset.univ ≫ P.xc I s Finset.univ k = _
    rw [actMap_xc]

/-! ### After realization -/

variable [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

theorem oIFiber_mk (s : SimplexCategory) (o : Pt (P.OIS I (op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.oIFiber hG I (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) =
      ((B.singHomeo I fun k => B.mkR s ((oiPtHomeo I (op s) o).2 k) t : KPi _),
        (compHomeo (P := P) hG I (oiPtHomeo I (op s) o).1 : KPi _)) :=
  congrArg (fun z => kprodHomeo (fun t => B.Xr (gradeOf I t))
      (fun T : HigherSubsets n => UnitsV (P.GP (gradeSum (extGrade (gradeOf I)) T.1)))
      (B.singHomeo I) (compHomeo (P := P) hG I) ((kspaceKify _).symm z)) (B.oIReal_mk s o t)

/-- The singleton group coordinate in the nonzero slots. -/
def gSlot (g : Pt (P.KI I).hom) (t : {t : Fin (n + 1) // t ≠ 0}) : P.GP (gradeOf I t) :=
  (kiPt I g).1 ((slotEquiv n).symm t)

lemma cast_actR {a b : ℕ} (h : a = b) (x : B.Xr a) (g : P.GP a) :
    cast (congrArg B.Xr h) (B.actR a x g) = B.actR b (cast (congrArg B.Xr h) x) (cast (congrArg P.GP h) g) := by
  subst h; rfl

lemma cast_mulG {a b : ℕ} (h : a = b) (x y : P.GP a) :
    cast (congrArg P.GP h) (x * y) = cast (congrArg P.GP h) x * cast (congrArg P.GP h) y := by
  subst h; rfl

lemma sEnum_blockSlot (t : {t : Fin (n + 1) // t ≠ 0}) :
    sEnum Finset.univ ((blockSlot n).symm t) = (slotEquiv n).symm t := by
  rw [sEnum_univ]; ext; rfl

/-- **Realized action in coordinates**: `[s, o·g, t]` has coordinates `(x g, c h)`. -/
theorem oIFiber_actOI (s : SimplexCategory) (o : Pt (P.OIS I (op s) Finset.univ).hom) (g : Pt (P.KI I).hom)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.oIFiber hG I (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s (actOI (op s) o g) t)) =
      ((fun t' => B.actR _ ((B.singHomeo I fun k => B.mkR s ((oiPtHomeo I (op s) o).2 k) t) t') (gSlot g t') :
          KPi fun t => B.Xr (gradeOf I t)),
        (fun T => compHomeo (P := P) hG I (oiPtHomeo I (op s) o).1 T * compHomeo (P := P) hG I (kiPt I g).2 T :
          GPlus P.GP (extGrade (gradeOf I)))) := by
  rw [B.oIFiber_mk hG s (actOI (op s) o g) t, oiPtHomeo_actOI]
  refine Prod.ext (funext fun t' => ?_) (funext fun T => ?_)
  · show castHomeo B.Xr (rI_slot I t') (B.mkR s (actAn ((oiPtHomeo I (op s) o).2 ((blockSlot n).symm t'))
        ((kiPt I g).1 (sEnum Finset.univ ((blockSlot n).symm t')))) t) =
      B.actR _ (castHomeo B.Xr (rI_slot I t') (B.mkR s ((oiPtHomeo I (op s) o).2 ((blockSlot n).symm t')) t))
        (gSlot g t')
    rw [← actR_mk, castHomeo_apply, castHomeo_apply, B.cast_actR (rI_slot I t')]
    exact congrArg _ (cast_dep P.GP I (kiPt I g).1 (sEnum_blockSlot t') _)
  · haveI := hG.t2; haveI := hG.lc
    show unitsVHomeo _ (castHomeo P.GP (muI_slot I T) ((oiPtHomeo I (op s) o).1 ((compHigher n).symm T) *
        (kiPt I g).2 ((compHigher n).symm T))) =
      unitsVHomeo _ (castHomeo P.GP (muI_slot I T) ((oiPtHomeo I (op s) o).1 ((compHigher n).symm T))) *
        unitsVHomeo _ (castHomeo P.GP (muI_slot I T) ((kiPt I g).2 ((compHigher n).symm T)))
    rw [castHomeo_apply, castHomeo_apply, castHomeo_apply, cast_mulG (P := P) (muI_slot I T)]
    exact map_mul (toUnits : P.GP _ ≃* (P.GP _)ˣ) _ _

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
  ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

/-- **Bridge (arrows)**: the May arrow with coordinates `(x, c; g, h)` — `(x, c)` the
realized coordinates of the class of `o`, `(g, h)` the coordinates of `g ∈ K_I(ℂ)` — runs from the
realized class of `o` to the realized class of the actual `o·g`. -/
theorem oIArrow_src_tgt (s : SimplexCategory) (o : Pt (P.OIS I (op s) Finset.univ).hom) (g : Pt (P.KI I).hom)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    let y := WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)
    let f : MayArr (B.RR hG).toPermCat (Fin (n + 1)) 0 := ((B.RR hG).gradedMorHomeomorph n hV).symm
      ⟨gradeOf I, (B.oIFiber hG I y, ((gSlot g : KPi fun t => P.GP (gradeOf I t)),
        (compHomeo (P := P) hG I (kiPt I g).2 : GPlus P.GP (extGrade (gradeOf I)))))⟩
    f.src = B.oIToMay hG I hV y ∧
      f.tgt = B.oIToMay hG I hV (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s (actOI (op s) o g) t)) := by
  intro y f
  obtain ⟨hs, ht, -, -⟩ := (B.RR hG).gradedMay_actionCategory_iso (n := n) hV
  constructor
  · apply ((B.RR hG).gradedObHomeomorph n hV).injective
    rw [hs, Homeomorph.apply_symm_apply, oIToMay, Homeomorph.apply_symm_apply]
    rfl
  · apply ((B.RR hG).gradedObHomeomorph n hV).injective
    rw [ht, Homeomorph.apply_symm_apply, oIToMay, Homeomorph.apply_symm_apply]
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [B.oIFiber_actOI hG s o g t, B.oIFiber_mk hG s o t]
    rfl

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
