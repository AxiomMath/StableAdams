module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.StructureMap
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of `Q` in the spectrum

For a map of spectra `f : E → E'`, the realized adjoint structure maps are natural
(`alphaHom_naturality`), so `f` induces maps of the diagrams `A_{n,•}` and hence levelwise maps
`Q f : Q Eₙ → Q E'ₙ`, compatible with the units.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Spectrum

open RealizationPiZero ProdSimplex PtSSet PtTop LoopComparison

variable {E E' : Spectrum.{u}} (f : E ⟶ E')

lemma realBase_naturality {X Y : PtSSet.{u}} (g : X ⟶ Y) :
    SSet.toTop.map (toSSet.map g) (realBase X) = realBase Y := by
  have h : basepoint X ≫ toSSet.map g = basepoint Y := by
    ext K x
    exact (g.app K).map_point
  unfold realBase
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, h]

/-- The realized level map `(|Eₙ|, *) → (|E'ₙ|, *)`. -/
noncomputable def realMap (n : ℕ) : E.realPt n ⟶ E'.realPt n where
  f := (SSet.toTop.map (toSSet.map (f.f n))).hom
  map_pt := realBase_naturality (f.f n)

lemma structSimplicial_naturality (n : ℕ) :
    (toSSet.map (f.f n) ▷ (Δ[1] : SSet.{u})) ≫ E'.structSimplicial n =
      E.structSimplicial n ≫ toSSet.map (f.f (n + 1)) := by
  ext K p
  have := congrArg (fun g => (g.app K).toFun (PointedSmash.mk (CircleQuotient.quot.app K p.2) p.1))
    (f.comm n)
  exact this.symm

lemma realStruct_naturality (n : ℕ) (e : |toSSet.obj (E.E n)|) (t : unitInterval) :
    E'.realStruct n (SSet.toTop.map (toSSet.map (f.f n)) e, t) =
      SSet.toTop.map (toSSet.map (f.f (n + 1))) (E.realStruct n (e, t)) := by
  change SSet.toTop.map (E'.structSimplicial n) ((coordEquiv _ _).symm
      (SSet.toTop.map (toSSet.map (f.f n)) e, intervalHomeo t)) =
    SSet.toTop.map (toSSet.map (f.f (n + 1))) (SSet.toTop.map (E.structSimplicial n)
      ((coordEquiv _ _).symm (e, intervalHomeo t)))
  have hc : (coordEquiv _ _).symm (SSet.toTop.map (toSSet.map (f.f n)) e, intervalHomeo t) =
      SSet.toTop.map (toSSet.map (f.f n) ⊗ₘ 𝟙 (Δ[1] : SSet.{u}))
        ((coordEquiv _ _).symm (e, intervalHomeo t)) := by
    rw [Equiv.symm_apply_eq, coordEquiv_apply, coord_naturality, ← coordEquiv_apply,
      Equiv.apply_symm_apply]
    simp
  rw [hc, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, tensorHom_id, structSimplicial_naturality]

/-- Naturality of the adjoint structure maps. -/
lemma alphaHom_naturality (n : ℕ) :
    E.alphaHom n ≫ loopMap (realMap f (n + 1)) = realMap f n ≫ E'.alphaHom n := by
  apply PtTop.hom_ext
  ext e : 1
  apply Path.ext
  funext t
  exact (realStruct_naturality f n e t).symm

/-- The component `Sing Ωⁱ |f_{n+i}| : A_{n,i} → A'_{n,i}`. -/
noncomputable def qTermMap (n i : ℕ) : E.qTerm n i ⟶ E'.qTerm n i :=
  singMap ((iterLoopFunctor i).map (realMap f (n + i)))

lemma qTermMap_naturality (n i : ℕ) :
    E.qTrans n i ≫ qTermMap f n (i + 1) = qTermMap f n i ≫ E'.qTrans n i := by
  exact ((Functor.map_comp singFunctor _ _).symm.trans (congrArg singFunctor.map
    (((iterLoopFunctor i).map_comp _ _).symm.trans ((congrArg (iterLoopFunctor i).map
      (alphaHom_naturality f (n + i))).trans ((iterLoopFunctor i).map_comp _ _))))).trans
    (Functor.map_comp singFunctor _ _)

/-- The map of diagrams `A_{n,•} → A'_{n,•}`. -/
noncomputable def qDiagramMap (n : ℕ) : E.qDiagram n ⟶ E'.qDiagram n :=
  NatTrans.ofSequence (qTermMap f n) (fun i =>
    (congrArg (· ≫ qTermMap f n (i + 1)) (E.qDiagram_map_succ n i)).trans
      ((qTermMap_naturality f n i).trans
        (congrArg (qTermMap f n i ≫ ·) (E'.qDiagram_map_succ n i).symm)))

/-- `Q f : Q Eₙ → Q E'ₙ`. -/
noncomputable def qMap (n : ℕ) : E.qLevel n ⟶ E'.qLevel n := colimMap (qDiagramMap f n)

lemma ι_qMap (n i : ℕ) :
    colimit.ι (E.qDiagram n) i ≫ qMap f n = qTermMap f n i ≫ colimit.ι (E'.qDiagram n) i :=
  ι_colimMap _ _

/-- `Sing Ωⁱ |f_j| : B_{j,i} → B'_{j,i}`. -/
noncomputable def bTermMap (j i : ℕ) : E.bTerm j i ⟶ E'.bTerm j i :=
  singMap ((iterLoopFunctor i).map (realMap f j))

lemma bTermMap_bLoop (j i : ℕ) :
    bTermMap f j (i + 1) ≫ E'.bLoop j i = E.bLoop j i ≫ PtSSet.mapObjMap (bTermMap f j i) := by
  have key := sing_map_congr (iterLoopFunctor_succ'.{u} i) (realMap f j)
  have nat := nu_naturality ((iterLoopFunctor i).map (realMap f j))
  unfold bTermMap bLoop
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ nu ((iterLoopFunctor i).obj (E'.realPt j))) key) ?_
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (eqToHom (congrArg (fun H : PtTop.{u} ⥤ PtTop.{u} =>
    sing (H.obj (E.realPt j))) (iterLoopFunctor_succ' i)) ≫ ·) nat) ?_
  exact (Category.assoc _ _ _).symm

lemma castB_bTermMap {j j' : ℕ} (h : j = j') (i : ℕ) :
    E.castB h i ≫ bTermMap f j' i = bTermMap f j i ≫ E'.castB h i := by
  subst h
  simp [castB]

/-- Compatibility of `Q f` with the adjoint structure maps. -/
lemma qStructAdj_naturality (n : ℕ) :
    E.qStructAdj n ≫ PtSSet.mapObjMap (qMap f (n + 1)) = qMap f n ≫ E'.qStructAdj n := by
  apply colimit.hom_ext
  intro i
  have h1 := ι_qMap f (n + 1) i
  have h2 := ι_qMap f n i
  have nt := qTermMap_naturality f n i
  have bl := bTermMap_bLoop f (n + i + 1) i
  have cb := castB_bTermMap f (by omega : n + i + 1 = n + 1 + i) i
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ PtSSet.mapObjMap (qMap f (n + 1))) (E.ι_qStructAdj n i)) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ E'.qStructAdj n) h2.symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (qTermMap f n i ≫ ·) (E'.ι_qStructAdj n i).symm)
  -- now: qLoopTerm n i ≫ M(qMap) = qTermMap n i ≫ qLoopTerm' n i
  unfold qLoopTerm
  have Z : (E.castB (by omega : n + i + 1 = n + 1 + i) i ≫ colimit.ι (E.qDiagram (n + 1)) i) ≫
      qMap f (n + 1) = bTermMap f (n + i + 1) i ≫
        (E'.castB (by omega : n + i + 1 = n + 1 + i) i ≫ colimit.ι (E'.qDiagram (n + 1)) i) := by
    refine Eq.trans (Category.assoc _ _ _) ?_
    refine Eq.trans (congrArg (E.castB _ i ≫ ·) h1) ?_
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ colimit.ι (E'.qDiagram (n + 1)) i) cb) ?_
    exact Category.assoc _ _ _
  have e1 : PtSSet.mapObjMap (A := ptCircle) (E.castB (by omega : n + i + 1 = n + 1 + i) i ≫
        colimit.ι (E.qDiagram (n + 1)) i) ≫ PtSSet.mapObjMap (A := ptCircle) (qMap f (n + 1)) =
      PtSSet.mapObjMap (A := ptCircle) (bTermMap f (n + i + 1) i) ≫
        PtSSet.mapObjMap (A := ptCircle) (E'.castB (by omega : n + i + 1 = n + 1 + i) i ≫
          colimit.ι (E'.qDiagram (n + 1)) i) :=
    ((PtSSet.mapFunctor ptCircle).map_comp _ _).symm.trans
      ((congrArg (PtSSet.mapFunctor ptCircle).map Z).trans
        ((PtSSet.mapFunctor ptCircle).map_comp _ _))
  refine Eq.trans (Category.assoc _ _ _) ?_
  refine Eq.trans (congrArg (E.bTrans (n + i) i ≫ ·) (Category.assoc _ _ _)) ?_
  refine Eq.trans (congrArg (fun g => E.bTrans (n + i) i ≫ E.bLoop (n + i + 1) i ≫ g) e1) ?_
  refine Eq.trans (congrArg (E.bTrans (n + i) i ≫ ·) (Category.assoc _ _ _).symm) ?_
  refine Eq.trans (congrArg (fun g => E.bTrans (n + i) i ≫ g ≫ PtSSet.mapObjMap (A := ptCircle)
    (E'.castB (by omega : n + i + 1 = n + 1 + i) i ≫ colimit.ι (E'.qDiagram (n + 1)) i))
      bl.symm) ?_
  refine Eq.trans (congrArg (E.bTrans (n + i) i ≫ ·) (Category.assoc _ _ _)) ?_
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine Eq.trans (congrArg (· ≫ E'.bLoop (n + i + 1) i ≫ PtSSet.mapObjMap (A := ptCircle)
    (E'.castB (by omega : n + i + 1 = n + 1 + i) i ≫ colimit.ι (E'.qDiagram (n + 1)) i)) nt) ?_
  exact Category.assoc _ _ _

/-- `Q f : Q E → Q E'` as a map of spectra. -/
noncomputable def qMapHom : E.qSpectrum ⟶ E'.qSpectrum where
  f := qMap f
  comm n := by
    apply PtSSet.curryEquiv.injective
    change PtSSet.curryEquiv (PtSSet.curryEquiv.symm (E.qStructAdj n) ≫ qMap f (n + 1)) =
      PtSSet.curryEquiv (PtSSet.smashMap (𝟙 ptCircle) (qMap f n) ≫
        PtSSet.curryEquiv.symm (E'.qStructAdj n))
    rw [PtSSet.curry_comp, PtSSet.curry_smashMap_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact qStructAdj_naturality f n

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
