module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.Comparison
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.ArithmeticFracture
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped Topology

/-!
# The first pointed leg `𝒫_p → P_M` on strict squares

* `cpf_vertexV`, `sLfV`, `sLfCV`, `rM_natV`, `lM_natV`, `PMmapV`, `cmpNM_naturalV`: the `P_M` model and the
  naturality of `cmpNM : 𝒫_p K → P_M` for pointed maps with an explicit target vertex (reducing to
  `cmpNM_natural` by `subst`);
* `realPtHom'_square`, `sLV_square`, **`PMmapV_square`**, `PUMap_square`: a strict square of pointed Kan complexes
  induces strict squares of the literal `PUMap`s and of the `P_M` maps.
-/

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

section Leg

variable (p : ℕ) [hp : Fact p.Prime]

section V

variable {K K' : SSet.{u}} [KanComplex K] [KanComplex K'] [KanComplex (completion p K)]
  [KanComplex (completion p K')] (f : K ⟶ K') (x : K _⦋0⦌) {v' : K' _⦋0⦌}

omit [KanComplex (completion p K)] [KanComplex (completion p K')] in
omit [KanComplex (completion p K)] [KanComplex (completion p K')] in
lemma cpf_vertexV (h : f.app _ x = v') : (cpf p f).app _ (xCp p K x) = xCp p K' v' := by subst h; exact cpf_vertex p f x

/-- `Sing L_ℚ |f|` with an explicit target vertex. -/
abbrev sLfV (h : f.app _ x = v') : TopCat.toSSet.obj (LQZ K x) ⟶ TopCat.toSSet.obj (LQZ K' v') :=
  TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (realPtHom' f h)))

/-- `Sing L_ℚ |C_p f|` with an explicit target vertex. -/
abbrev sLfCV (h : f.app _ x = v') : TopCat.toSSet.obj (LQZ (completion p K) (xCp p K x)) ⟶
    TopCat.toSSet.obj (LQZ (completion p K') (xCp p K' v')) :=
  TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (realPtHom' (cpf p f) (cpf_vertexV p f x h))))

theorem rM_natV (h : f.app _ x = v') : (rM p K' v').comp (SSet.toTop.map (ratCompletionFunctor.map (sLfV f x h))).hom =
    (SSet.toTop.map (ratCompletionFunctor.map (sLfCV p f x h))).hom.comp (rM p K x) := by
  subst h; exact rM_nat p f x

theorem lM_natV (h : f.app _ x = v') : (lM p K' v').comp (SSet.toTop.map (cpf p f)).hom =
    (SSet.toTop.map (ratCompletionFunctor.map (sLfCV p f x h))).hom.comp (lM p K x) := by
  subst h; exact lM_nat p f x

/-- `P_M` on a pointed map, with an explicit target vertex. -/
def PMmapV (h : f.app _ x = v') : C(hoPullback (rM p K x) (lM p K x), hoPullback (rM p K' v') (lM p K' v')) :=
  hoPbMap (SSet.toTop.map (ratCompletionFunctor.map (sLfV f x h))).hom
    (SSet.toTop.map (ratCompletionFunctor.map (sLfCV p f x h))).hom (SSet.toTop.map (cpf p f)).hom
    (rM_natV p f x h) (lM_natV p f x h)

/-- **Naturality of `𝒫_p K → P_M`**, with an explicit target vertex. -/
theorem cmpNM_naturalV (h : f.app _ x = v') :
    (cmpNM p K' v').comp (PUMap p f).hom = (PMmapV p f x h).comp (cmpNM p K x) := by
  subst h; exact cmpNM_natural p f x

end V

section Square

variable {K L K' L' : SSet.{u}} [KanComplex K] [KanComplex L] [KanComplex K'] [KanComplex L']
  [KanComplex (completion p K)] [KanComplex (completion p L)] [KanComplex (completion p K')]
  [KanComplex (completion p L')] (q : K ⟶ L) (q' : K' ⟶ L') (bE : K ⟶ K') (bB : L ⟶ L')
  (e : q ≫ bB = bE ≫ q') (x : K _⦋0⦌) {v : L' _⦋0⦌}

theorem realPtHom'_square {X Y X' Y' : SSet.{u}} [KanComplex X] [KanComplex Y] [KanComplex X'] [KanComplex Y']
    (q : X ⟶ Y) (q' : X' ⟶ Y') (bE : X ⟶ X') (bB : Y ⟶ Y') (e : q ≫ bB = bE ≫ q') {x : X _⦋0⦌} {x' : X' _⦋0⦌}
    {y : Y _⦋0⦌} {v : Y' _⦋0⦌} (hb : bE.app _ x = x') (h1 : q'.app _ x' = v) (hq : q.app _ x = y)
    (h2 : bB.app _ y = v) :
    PtHom.comp (realPtHom' q' h1) (realPtHom' bE hb) = PtHom.comp (realPtHom' bB h2) (realPtHom' q hq) :=
  PtHom.ext ((toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom) e.symm).trans
    (toTop_map_comp_hom _ _)))

theorem sLV_square {X Y X' Y' : SSet.{u}} [KanComplex X] [KanComplex Y] [KanComplex X'] [KanComplex Y']
    (q : X ⟶ Y) (q' : X' ⟶ Y') (bE : X ⟶ X') (bB : Y ⟶ Y') (e : q ≫ bB = bE ≫ q') {x : X _⦋0⦌} {x' : X' _⦋0⦌}
    {y : Y _⦋0⦌} {v : Y' _⦋0⦌} (hb : bE.app _ x = x') (h1 : q'.app _ x' = v) (hq : q.app _ x = y)
    (h2 : bB.app _ y = v) :
    TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (realPtHom' bE hb))) ≫
        TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (realPtHom' q' h1))) =
      TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (realPtHom' q hq))) ≫
        TopCat.toSSet.map (TopCat.ofHom (lsMap.{u} SQ (realPtHom' bB h2))) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply TopCat.hom_ext
  change (lsMap.{u} SQ (realPtHom' q' h1)).comp (lsMap.{u} SQ (realPtHom' bE hb)) =
    (lsMap.{u} SQ (realPtHom' bB h2)).comp (lsMap.{u} SQ (realPtHom' q hq))
  rw [← lsMap_comp, ← lsMap_comp, realPtHom'_square q q' bE bB e hb h1 hq h2]

include e in
/-- **The induced `P_M` maps of a strict square commute.** -/
theorem PMmapV_square (h1 : q'.app _ (bE.app _ x) = v) (h2 : bB.app _ (q.app _ x) = v) :
    (PMmapV p q' (bE.app _ x) h1).comp (PMmapV p bE x rfl) =
      (PMmapV p bB (q.app _ x) h2).comp (PMmapV p q x rfl) := by
  have ec : cpf p q ≫ cpf p bB = cpf p bE ≫ cpf p q' :=
    ((completionFunctor p).map_comp q bB).symm.trans ((congrArg (completionFunctor p).map e).trans
      ((completionFunctor p).map_comp bE q'))
  have E3 : (SSet.toTop.map (cpf p q')).hom.comp (SSet.toTop.map (cpf p bE)).hom =
      (SSet.toTop.map (cpf p bB)).hom.comp (SSet.toTop.map (cpf p q)).hom :=
    (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom) ec.symm).trans
      (toTop_map_comp_hom _ _))
  have E1 : (SSet.toTop.map (ratCompletionFunctor.map (sLfV q' (bE.app _ x) h1))).hom.comp
        (SSet.toTop.map (ratCompletionFunctor.map (sLfV bE x rfl))).hom =
      (SSet.toTop.map (ratCompletionFunctor.map (sLfV bB (q.app _ x) h2))).hom.comp
        (SSet.toTop.map (ratCompletionFunctor.map (sLfV q x rfl))).hom :=
    (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
      ((ratCompletionFunctor.map_comp _ _).symm.trans ((congrArg ratCompletionFunctor.map
        (sLV_square q q' bE bB e rfl h1 rfl h2)).trans (ratCompletionFunctor.map_comp _ _)))).trans
      (toTop_map_comp_hom _ _))
  have E2 : (SSet.toTop.map (ratCompletionFunctor.map (sLfCV p q' (bE.app _ x) h1))).hom.comp
        (SSet.toTop.map (ratCompletionFunctor.map (sLfCV p bE x rfl))).hom =
      (SSet.toTop.map (ratCompletionFunctor.map (sLfCV p bB (q.app _ x) h2))).hom.comp
        (SSet.toTop.map (ratCompletionFunctor.map (sLfCV p q x rfl))).hom :=
    (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
      ((ratCompletionFunctor.map_comp _ _).symm.trans ((congrArg ratCompletionFunctor.map
        (sLV_square (cpf p q) (cpf p q') (cpf p bE) (cpf p bB) ec _ _ _ _)).trans
          (ratCompletionFunctor.map_comp _ _)))).trans (toTop_map_comp_hom _ _))
  exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext (DFunLike.congr_fun E3 z.1.1) (mappingPath_ext
    (DFunLike.congr_fun E1 z.1.2.1.1) fun s => DFunLike.congr_fun E2 (z.1.2.1.2 s)))

omit [KanComplex K] [KanComplex L] [KanComplex K'] [KanComplex L'] [KanComplex (completion p K)]
  [KanComplex (completion p L)] [KanComplex (completion p K')] [KanComplex (completion p L')] in
include e in
theorem PUMap_square : (PUMap p q').hom.comp (PUMap p bE).hom = (PUMap p bB).hom.comp (PUMap p q).hom :=
  (congrArg TopCat.Hom.hom (PUMap_comp p bE q')).symm.trans ((congrArg (fun φ => (PUMap p φ).hom) e.symm).trans
    (congrArg TopCat.Hom.hom (PUMap_comp p q bB)))

end Square

end Leg

end StableAdams.ArithmeticFractureSquare.ModP
