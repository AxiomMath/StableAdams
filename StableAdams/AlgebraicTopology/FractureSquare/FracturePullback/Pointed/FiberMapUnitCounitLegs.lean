module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapRationalizingLeg
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.ArithmeticFracture
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open scoped Topology

/-!
# The pointed legs `P_{M'} → P_M` and `P_{M'} → P_O` on strict squares

Continuing the leg `𝒫_p → P_M`:

* `rM'_natV`, `lM'_natV`, `PM'mapV`, `cmpMM_naturalV`, `fK_squareV`, `fracMapV`, `cmpMO_naturalV`: the `P_{M'}` and
  fixed-localization fracture-pullback (`P_O`) maps of pointed maps with explicit target vertices, and the naturality
  of `cmpMM`, `cmpMO` for them (`cmpMM_natural`, `cmpMO_natural`, by `subst`);
* `cpf_square`, **`PM'mapV_square`**, **`fracMapV_square`**: a strict square of pointed Kan complexes induces strict
  squares of the `P_{M'}` and `P_O` maps.
-/

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP

section Leg2

variable (p : ℕ) [hp : Fact p.Prime]

section V

variable {K K' : SSet.{u}} [KanComplex K] [KanComplex K'] [KanComplex (completion p K)]
  [KanComplex (completion p K')] (f : K ⟶ K') (x : K _⦋0⦌) {v' : K' _⦋0⦌}

theorem rM'_natV (h : f.app _ x = v') : (rM' p K' v').comp (SSet.toTop.map (sLfV f x h)).hom =
    (SSet.toTop.map (sLfCV p f x h)).hom.comp (rM' p K x) := by
  subst h; exact rM'_nat p f x

theorem lM'_natV (h : f.app _ x = v') : (lM' p K' v').comp (SSet.toTop.map (cpf p f)).hom =
    (SSet.toTop.map (sLfCV p f x h)).hom.comp (lM' p K x) := by
  subst h; exact lM'_nat p f x

/-- `P_{M'}` on a pointed map, with an explicit target vertex. -/
def PM'mapV (h : f.app _ x = v') :
    C(hoPullback (rM' p K x) (lM' p K x), hoPullback (rM' p K' v') (lM' p K' v')) :=
  hoPbMap (SSet.toTop.map (sLfV f x h)).hom (SSet.toTop.map (sLfCV p f x h)).hom (SSet.toTop.map (cpf p f)).hom
    (rM'_natV p f x h) (lM'_natV p f x h)

/-- Naturality of `P_{M'} → P_M` with an explicit target vertex. -/
theorem cmpMM_naturalV (h : f.app _ x = v') :
    (cmpMM p K' v').comp (PM'mapV p f x h) = (PMmapV p f x h).comp (cmpMM p K x) := by
  subst h; exact cmpMM_natural p f x

theorem fK_squareV (h : f.app _ x = v') :
    PtHom.comp (κK p K' v') (realPtHom' f h) = PtHom.comp (realPtHom' (cpf p f) (cpf_vertexV p f x h)) (κK p K x) := by
  subst h; exact fK_square p f x

/-- The fracture-pullback map of a pointed map, with an explicit target vertex. -/
abbrev fracMapV (h : f.app _ x = v') : C(FracPullback (κK p K x), FracPullback (κK p K' v')) :=
  fracPullbackMap (realPtHom' f h) (realPtHom' (cpf p f) (cpf_vertexV p f x h)) (fK_squareV p f x h)

/-- Naturality of `P_{M'} → P_O` with an explicit target vertex. -/
theorem cmpMO_naturalV (h : f.app _ x = v') :
    (cmpMO p K' v').comp (PM'mapV p f x h) = (fracMapV p f x h).comp (cmpMO p K x) := by
  subst h; exact cmpMO_natural p f x

end V

section Square

variable {K L K' L' : SSet.{u}} [KanComplex K] [KanComplex L] [KanComplex K'] [KanComplex L']
  [KanComplex (completion p K)] [KanComplex (completion p L)] [KanComplex (completion p K')]
  [KanComplex (completion p L')] (q : K ⟶ L) (q' : K' ⟶ L') (bE : K ⟶ K') (bB : L ⟶ L')
  (e : q ≫ bB = bE ≫ q') (x : K _⦋0⦌) {v : L' _⦋0⦌}

omit [KanComplex K] [KanComplex L] [KanComplex K'] [KanComplex L'] [KanComplex (completion p K)]
  [KanComplex (completion p L)] [KanComplex (completion p K')] [KanComplex (completion p L')] in
include e in
theorem cpf_square : cpf p q ≫ cpf p bB = cpf p bE ≫ cpf p q' :=
  ((completionFunctor p).map_comp q bB).symm.trans ((congrArg (completionFunctor p).map e).trans
    ((completionFunctor p).map_comp bE q'))

include e in
/-- **The induced `P_{M'}` maps of a strict square commute.** -/
theorem PM'mapV_square (h1 : q'.app _ (bE.app _ x) = v) (h2 : bB.app _ (q.app _ x) = v) :
    (PM'mapV p q' (bE.app _ x) h1).comp (PM'mapV p bE x rfl) =
      (PM'mapV p bB (q.app _ x) h2).comp (PM'mapV p q x rfl) := by
  have ec := cpf_square p q q' bE bB e
  have E3 : (SSet.toTop.map (cpf p q')).hom.comp (SSet.toTop.map (cpf p bE)).hom =
      (SSet.toTop.map (cpf p bB)).hom.comp (SSet.toTop.map (cpf p q)).hom :=
    (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom) ec.symm).trans
      (toTop_map_comp_hom _ _))
  have E1 : (SSet.toTop.map (sLfV q' (bE.app _ x) h1)).hom.comp (SSet.toTop.map (sLfV bE x rfl)).hom =
      (SSet.toTop.map (sLfV bB (q.app _ x) h2)).hom.comp (SSet.toTop.map (sLfV q x rfl)).hom :=
    (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
      (sLV_square q q' bE bB e rfl h1 rfl h2)).trans (toTop_map_comp_hom _ _))
  have E2 : (SSet.toTop.map (sLfCV p q' (bE.app _ x) h1)).hom.comp (SSet.toTop.map (sLfCV p bE x rfl)).hom =
      (SSet.toTop.map (sLfCV p bB (q.app _ x) h2)).hom.comp (SSet.toTop.map (sLfCV p q x rfl)).hom :=
    (toTop_map_comp_hom _ _).symm.trans ((congrArg (fun ψ => (SSet.toTop.map ψ).hom)
      (sLV_square (cpf p q) (cpf p q') (cpf p bE) (cpf p bB) ec _ _ _ _)).trans (toTop_map_comp_hom _ _))
  exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext (DFunLike.congr_fun E3 z.1.1) (mappingPath_ext
    (DFunLike.congr_fun E1 z.1.2.1.1) fun s => DFunLike.congr_fun E2 (z.1.2.1.2 s)))

include e in
/-- **The induced fracture-pullback maps of a strict square commute.** -/
theorem fracMapV_square (h1 : q'.app _ (bE.app _ x) = v) (h2 : bB.app _ (q.app _ x) = v) :
    (fracMapV p q' (bE.app _ x) h1).comp (fracMapV p bE x rfl) =
      (fracMapV p bB (q.app _ x) h2).comp (fracMapV p q x rfl) := by
  have ec := cpf_square p q q' bE bB e
  have HK := realPtHom'_square q q' bE bB e rfl h1 rfl h2
  have HC := realPtHom'_square (cpf p q) (cpf p q') (cpf p bE) (cpf p bB) ec (cpf_vertexV p bE x rfl)
    (cpf_vertexV p q' (bE.app _ x) h1) (cpf_vertexV p q x rfl) (cpf_vertexV p bB (q.app _ x) h2)
  have E1 : (lsMap.{u} SQ (realPtHom' q' h1)).comp (lsMap.{u} SQ (realPtHom' bE (rfl : bE.app _ x = _))) =
      (lsMap.{u} SQ (realPtHom' bB h2)).comp (lsMap.{u} SQ (realPtHom' q (rfl : q.app _ x = _))) := by
    rw [← lsMap_comp, ← lsMap_comp, HK]
  have E2 : (lsMap.{u} SQ (realPtHom' (cpf p q') (cpf_vertexV p q' (bE.app _ x) h1))).comp
        (lsMap.{u} SQ (realPtHom' (cpf p bE) (cpf_vertexV p bE x rfl))) =
      (lsMap.{u} SQ (realPtHom' (cpf p bB) (cpf_vertexV p bB (q.app _ x) h2))).comp
        (lsMap.{u} SQ (realPtHom' (cpf p q) (cpf_vertexV p q x rfl))) := by
    rw [← lsMap_comp, ← lsMap_comp, HC]
  have E3 := congrArg PtHom.toFun HC
  exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext (DFunLike.congr_fun E3 z.1.1) (mappingPath_ext
    (DFunLike.congr_fun E1 z.1.2.1.1) fun s => DFunLike.congr_fun E2 (z.1.2.1.2 s)))

end Square

end Leg2

end StableAdams.ArithmeticFractureSquare.ModP
