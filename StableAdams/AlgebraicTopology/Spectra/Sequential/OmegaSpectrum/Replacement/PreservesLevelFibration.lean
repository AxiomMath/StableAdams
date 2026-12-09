module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Map
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.FilteredColimit
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.KanFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Simplicial
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Q` preserves level Kan fibrations

If `p : E ⟶ F` is a
level Kan fibration then so is `Q p`. The proof:

* `|p_{n+i}|` is a Serre fibration (theorem, `Serre.isSerre_toTop_of_fibration`) and
  `Sing |p_{n+i}|` is a Kan fibration (`Serre.fibration_toSSet_toTop`);
* the pointed mapping object `M(A, -)` preserves Kan fibrations (`rlp_mapObjMap`): the square
  `M(A, E) → Map(A, E)` over `M(A, B) → Map(A, B) ×_{Map(*, B)} Map(*, E)` is a pullback of the
  SM7 Leibniz map for the cofibration `* → A`;
* under the natural isomorphism `Sing Ωⁱ W ≅ Ωₛⁱ Sing W` (`TwoSidedNerveBarComparison.iterSingLoopIso`) the stage map
  `Sing Ωⁱ |p_{n+i}|` is the `i`-fold simplicial loop of `Sing |p_{n+i}|`, hence Kan;
* a filtered colimit of Kan fibrations is a Kan fibration (`rlp_colimMap`).
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra MonoidalCategory
  MonoidalClosed SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement

open PtSSet PtTop Spectrum SSet SSet.modelCategoryQuillen PuncturedCellRetraction

attribute [local instance] KanQuillen.modelCategory

/-! ### The pointed mapping object preserves Kan fibrations -/

section MapObj

variable (A : PtSSet.{u}) {E B : PtSSet.{u}} (p : E ⟶ B)

lemma mapIncl_naturality :
    mapIncl A E ≫ (ihom (toSSet.obj A)).map (toSSet.map p) =
      toSSet.map (mapObjMap (A := A) p) ≫ mapIncl A B := rfl

lemma constPt_comp : constPt E ≫ (ihom ptS.{u}).map (toSSet.map p) = constPt B := by
  ext m x
  apply Functor.HomObj.ext
  funext k α
  ext a
  exact (p.app k).map_point

lemma pre_mapIncl :
    mapIncl A B ≫ (pre (basept A)).app (toSSet.obj B) = isTerminalPtS.from _ ≫ constPt B :=
  (isPullback_mapIncl A B).w

/-- **`M(A, p)` is a Kan fibration for every Kan fibration `p`.** -/
theorem rlp_mapObjMap (hp : J.rlp (toSSet.map p)) : J.rlp (toSSet.map (mapObjMap (A := A) p)) := by
  have : Fibration (toSSet.map p) := (modelCategoryQuillen.fibration_iff _).2 hp
  have := cofibration_basept A
  let sq := Functor.PullbackObjObj.ofHasPullback (sHomFunctor SSet.{u}) (basept A) (toSSet.map p)
  let sq' := SimplicialModelFunctionComplex.toInternalHomSq sq
  have hπ : J.rlp sq'.π := (SimplicialModelFunctionComplex.sm7_sSet (basept A) (toSSet.map p) sq).1
  -- the map `M(A, B) → pt`
  have hcond : (isTerminalPtS.from _ ≫ constPt E) ≫ (ihom ptS.{u}).map (toSSet.map p) =
      mapIncl A B ≫ (pre (basept A)).app (toSSet.obj B) := by
    rw [Category.assoc, constPt_comp, pre_mapIncl]
  let g : toSSet.obj (mapObj A B) ⟶ sq'.pt :=
    sq'.isPullback.lift (isTerminalPtS.from _ ≫ constPt E) (mapIncl A B) hcond
  have g_fst : g ≫ sq'.fst = isTerminalPtS.from _ ≫ constPt E := sq'.isPullback.lift_fst _ _ _
  have g_snd : g ≫ sq'.snd = mapIncl A B := sq'.isPullback.lift_snd _ _ _
  -- the bottom square is a pullback
  have hbot : IsPullback g (isTerminalPtS.from _) sq'.fst (constPt E) := by
    refine IsPullback.of_right (h₁₂ := sq'.snd) (v₁₃ := (pre (basept A)).app (toSSet.obj B))
      (h₂₂ := (ihom ptS.{u}).map (toSSet.map p)) ?_ g_fst sq'.isPullback.flip
    rw [g_snd, constPt_comp]
    exact isPullback_mapIncl A B
  -- the top square
  have hπf : sq'.π ≫ sq'.fst = (pre (basept A)).app (toSSet.obj E) := sq'.π_fst
  have hπs : sq'.π ≫ sq'.snd = (ihom (toSSet.obj A)).map (toSSet.map p) := sq'.π_snd
  have hE := isPullback_mapIncl A E
  have htop_w : mapIncl A E ≫ sq'.π = toSSet.map (mapObjMap (A := A) p) ≫ g := by
    apply sq'.isPullback.hom_ext
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (mapIncl A E ≫ ·) hπf).trans ?_
      refine hE.w.trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (toSSet.map (mapObjMap (A := A) p) ≫ ·) g_fst).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ constPt E) (isTerminalPtS.hom_ext _ _)
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (mapIncl A E ≫ ·) hπs).trans ?_
      refine (mapIncl_naturality A p).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact (congrArg (toSSet.map (mapObjMap (A := A) p) ≫ ·) g_snd).symm
  have htop : IsPullback (mapIncl A E) (toSSet.map (mapObjMap (A := A) p)) sq'.π g := by
    refine IsPullback.of_bot (v₂₁ := isTerminalPtS.from _) (v₂₂ := sq'.fst)
      (h₃₁ := constPt E) ?_ htop_w hbot
    have e1 : toSSet.map (mapObjMap (A := A) p) ≫ isTerminalPtS.from _ =
        isTerminalPtS.from _ := isTerminalPtS.hom_ext _ _
    exact (congrArg (fun v => IsPullback (mapIncl A E) v (sq'.π ≫ sq'.fst) (constPt E)) e1).mpr
      ((congrArg (fun v => IsPullback (mapIncl A E) (isTerminalPtS.from _) v (constPt E))
        hπf).mpr hE)
  exact J.rlp.of_isPullback htop hπ

/-- Iterated simplicial loops preserve Kan fibrations. -/
theorem rlp_iterLoopMap (hp : J.rlp (toSSet.map p)) (i : ℕ) :
    J.rlp (toSSet.map (TwoSidedNerveBarComparison.iterLoopMap p i)) := by
  induction i with
  | zero => exact hp
  | succ i ih => exact rlp_mapObjMap ptCircle _ ih

end MapObj

/-! ### The stage maps of `Q p` -/

lemma rlp_comp_iso {X X' Y Y' : SSet.{u}} (e₁ : X' ⟶ X) (f : X ⟶ Y) (e₂ : Y ⟶ Y') [IsIso e₁]
    [IsIso e₂] (hf : J.rlp f) : J.rlp (e₁ ≫ f ≫ e₂) :=
  J.rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _)
    (J.rlp.comp_mem _ _ hf (MorphismProperty.rlp_of_isIso _ _))

/-- `Sing Ωⁱ g` is a Kan fibration when `Sing g` is. -/
theorem rlp_singMap_iterLoop {W W' : PtTop.{u}} (g : W ⟶ W') (hg : J.rlp (toSSet.map (singMap g)))
    (i : ℕ) : J.rlp (toSSet.map (singMap ((iterLoopFunctor i).map g))) := by
  have h := TwoSidedNerveBarComparison.iterSingLoopIso_naturality g i
  have e : singMap ((iterLoopFunctor i).map g) = (TwoSidedNerveBarComparison.iterSingLoopIso W i).hom ≫
      TwoSidedNerveBarComparison.iterLoopMap (singMap g) i ≫ (TwoSidedNerveBarComparison.iterSingLoopIso W' i).inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e, Functor.map_comp, Functor.map_comp]
  exact rlp_comp_iso _ _ _ (rlp_iterLoopMap _ hg i)

/-- `Sing |f|` is a Kan fibration for a level Kan fibration component `f`. -/
theorem rlp_singMap_realMap {E F : Spectrum.{u}} (p : E ⟶ F) (hp : IsLevelFibration p) (j : ℕ) :
    J.rlp (toSSet.map (singMap (realMap p j))) := by
  have : Fibration (toSSet.map (p.f j)) := (modelCategoryQuillen.fibration_iff _).2 (hp j)
  exact (modelCategoryQuillen.fibration_iff _).1 (Serre.fibration_toSSet_toTop (toSSet.map (p.f j)))

/-- A colimit map of `ℕ`-diagrams of pointed simplicial sets with Kan fibration components is a
Kan fibration. -/
theorem rlp_toSSet_colimMap {X Y : ℕ ⥤ PtSSet.{u}} (α : X ⟶ Y)
    (hα : ∀ j, J.rlp (toSSet.map (α.app j))) : J.rlp (toSSet.map (colimMap α)) := by
  have h := rlp_colimMap (Functor.whiskerRight α toSSet) hα
  have e : toSSet.map (colimMap α) = inv (colimit.post X toSSet) ≫
      colimMap (Functor.whiskerRight α toSSet) ≫ colimit.post Y toSSet := by
    rw [IsIso.eq_inv_comp]
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_post_assoc, ← Functor.map_comp, ι_colimMap, ι_colimMap_assoc, colimit.ι_post,
      Functor.whiskerRight_app, Functor.map_comp]
  rw [e]
  exact rlp_comp_iso _ _ _ h

/-- `Q` sends
level Kan fibrations to level Kan fibrations. -/
theorem isLevelFibration_qMapHom {E F : Spectrum.{u}} (p : E ⟶ F) (hp : IsLevelFibration p) :
    IsLevelFibration (qMapHom p) := by
  intro n
  change J.rlp (toSSet.map (colimMap (qDiagramMap p n)))
  refine rlp_toSSet_colimMap _ fun i => ?_
  change J.rlp (toSSet.map (singMap ((iterLoopFunctor i).map (realMap p (n + i)))))
  exact rlp_singMap_iterLoop _ (rlp_singMap_realMap p hp (n + i)) i

end StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
