module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.StructureMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The natural map `E → Q E` is a map of spectra

The maps `Eₙ → Sing |Eₙ| → Q Eₙ` commute with the structure maps of `E` and of `Q E`. On simplices this is the identity
`realStruct (|x|(α_* t), ε_c t) = |σ(c ∧ α^* x)|(t)`.
-/

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PtSSet

variable {A B B' K K' : PtSSet.{u}}

lemma curry_comp (f : smash A B ⟶ K) (h : K ⟶ K') :
    curryEquiv (f ≫ h) = curryEquiv f ≫ mapObjMap h := rfl

lemma curry_smashMap_comp (g : B' ⟶ B) (f : smash A B ⟶ K) :
    curryEquiv (smashMap (𝟙 A) g ≫ f) = g ≫ curryEquiv f := by
  refine NatTrans.ext (funext fun m => Pointed.Hom.ext (funext fun b => ?_))
  apply MapFam.ext; funext k α
  apply Pointed.Hom.ext; funext a
  change (f.app k).toFun (PointedSmash.mk a ((g.app k).toFun ((B'.map α.op).toFun b))) =
    (f.app k).toFun (PointedSmash.mk a ((B.map α.op).toFun ((g.app m).toFun b)))
  rw [app_naturality_toFun]

end PtSSet

namespace Spectrum

open RealizationPiZero ProdSimplex PtSSet PtTop LoopComparison

variable (E : Spectrum.{u})

set_option maxHeartbeats 1000000 in
/-- The simplex-level identity behind the unit. -/
lemma realStruct_simplex (n : ℕ) {m k : ℕ} (x : (toSSet.obj (E.E n)) _⦋m⦌) (α : ⦋k⦌ ⟶ ⦋m⦌)
    (c : Fin (k + 1)) (t : stdSimplex ℝ (Fin (k + 1))) :
    E.realStruct n (simplex x (stdSimplex.map α.toOrderHom t), edgeCoord c t) =
      simplex (K := toSSet.obj (E.E (n + 1))) (((E.σ n).app (op ⦋k⦌)).toFun
        (PointedSmash.mk (⟨c⟩ : ULift (Fin (k + 1))) (((E.E n).map α.op).toFun x))) t := by
  let ĉ : (Δ[1] : SSet.{u}) _⦋k⦌ := CircleQuotient.ofMono (K := op ⦋k⦌) (Circle.uncut c)
  have h1 : intervalHomeo (edgeCoord c t) = simplex ĉ t := by
    rw [simplex_stdSimplex]
    change stdSimplexHomeo 1 (stdSimplexHomeomorphUnitInterval.symm
      (stdSimplexHomeomorphUnitInterval (stdSimplex.map (Circle.uncut c) t))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have h2 : simplex x (stdSimplex.map α.toOrderHom t) =
      simplex (((toSSet.obj (E.E n)).map α.op) x) t := (simplex_map α x t).symm
  change SSet.toTop.map (E.structSimplicial n) ((coordEquiv _ _).symm
    (simplex x (stdSimplex.map α.toOrderHom t), intervalHomeo (edgeCoord c t))) = _
  rw [h1, h2]
  let p : (toSSet.obj (E.E n) ⊗ (Δ[1] : SSet.{u})) _⦋k⦌ := ((((toSSet.obj (E.E n)).map α.op) x), ĉ)
  have h3 : (coordEquiv (toSSet.obj (E.E n)) (Δ[1] : SSet.{u})).symm
      (simplex (((toSSet.obj (E.E n)).map α.op) x) t, simplex ĉ t) = simplex p t := by
    rw [Equiv.symm_apply_eq, coordEquiv_apply]
    exact (coord_simplex _ _ p t).symm
  rw [h3]
  refine (simplex_naturality (E.structSimplicial n) p t).trans ?_
  have hq : CircleQuotient.quot.{u}.app (op ⦋k⦌) ĉ = (⟨c⟩ : ULift (Fin (k + 1))) :=
    congrArg ULift.up (Circle.act_uncut c)
  have e : (E.structSimplicial n).app (op ⦋k⦌) p = ((E.σ n).app (op ⦋k⦌)).toFun
      (PointedSmash.mk (⟨c⟩ : ULift (Fin (k + 1))) (((E.E n).map α.op).toFun x)) := by
    change E.structApp n (op ⦋k⦌) p = _
    unfold structApp
    rw [hq]
    rfl
  exact congrArg (fun s => simplex (K := toSSet.obj (E.E (n + 1))) s t) e

/-- The unit square on the first term. -/
lemma unit_square (n : ℕ) :
    PtSSet.curryEquiv (E.σ n) ≫ PtSSet.mapObjMap (E.unitPt (n + 1)) =
      E.unitPt n ≫ E.bTrans n 0 ≫ E.bLoop (n + 1) 0 := by
  refine NatTrans.ext (funext fun K => ?_)
  obtain ⟨⟨m⟩⟩ := K
  apply Pointed.Hom.ext
  funext x
  apply PtSSet.MapFam.ext
  funext k α
  obtain ⟨⟨k⟩⟩ := k
  apply Pointed.Hom.ext
  funext c
  obtain ⟨c⟩ := c
  change (sSetTopAdj.unit.app (toSSet.obj (E.E (n + 1)))).app _ _ =
    (TopCat.toSSetObjEquivSet _ _).symm _
  apply (TopCat.toSSetObjEquivSet _ _).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  ext t
  exact (E.realStruct_simplex n x α c t).symm

lemma qUnit_qStructAdj (n : ℕ) :
    E.qUnit n ≫ E.qStructAdj n = E.unitPt n ≫ E.qLoopTerm n 0 := by
  unfold qUnit
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine congrArg (E.unitPt n ≫ ·) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (eqToHom (E.qTerm_zero n).symm ≫ ·) (E.ι_qStructAdj n 0)) ?_
  exact Category.id_comp _

/-- The natural map `E → Q E` of spectra. -/
noncomputable def qUnitHom : E ⟶ E.qSpectrum where
  f := E.qUnit
  comm n := by
    apply PtSSet.curryEquiv.injective
    change PtSSet.curryEquiv (E.σ n ≫ E.qUnit (n + 1)) =
      PtSSet.curryEquiv (PtSSet.smashMap (𝟙 ptCircle) (E.qUnit n) ≫
        PtSSet.curryEquiv.symm (E.qStructAdj n))
    rw [PtSSet.curry_comp, PtSSet.curry_smashMap_comp, Equiv.apply_symm_apply,
      E.qUnit_qStructAdj]
    have sq := congrArg (· ≫ PtSSet.mapObjMap (colimit.ι (E.qDiagram (n + 1)) 0)) (E.unit_square n)
    refine Eq.trans ?_ (Eq.trans sq ?_)
    · rfl
    · refine Eq.trans (Category.assoc _ _ _) ?_
      refine congrArg (E.unitPt n ≫ ·) ?_
      exact Category.assoc _ _ _

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
