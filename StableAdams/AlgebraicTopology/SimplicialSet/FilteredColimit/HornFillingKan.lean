module

public import StableAdams.AlgebraicTopology.SimplicialSet.FilteredColimit.HornFillingFunctor
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.FilteredColimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The horn-filling replacement: anodyne unit, Kan values, weak unit

* `fb_app_anodyne`, `fillσ_app_anodyne`: `fb_X` (a coproduct of horn inclusions) and its cobase change
  `fillσ_X : X ⟶ fillS X` are anodyne;
* `towerAt X = fillTower ⋙ ev_X`, `fillRIso X : fillR X ≅ colim (towerAt X)`, `fillη_app`;
* `hornFill_towerAt`: every horn in `colim (towerAt X)` is filled (stage factorization and the attached
  simplex at the next stage); **`fillR_rlp_J`**: `fillR X` is a Kan complex;
* **`fillη_weak`**: `X ⟶ fillR X` is a weak equivalence (mono-sequence colimit invariance against the
  constant sequence).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.KQFiltered

open SSet SSet.modelCategoryQuillen

/-- `fb_X` is anodyne: a coproduct over horn indices of coproducts of horn inclusions. -/
theorem fb_app_anodyne (X : SSet.{0}) : J.rlp.llp (fb.app X) := by
  have hpiece : ∀ k : HornIdx, J.rlp.llp ((pieceι k).app X) := fun k =>
    MorphismProperty.colimMap _ (fun _ => MorphismProperty.le_llp_rlp _ _ (horn_ι_mem_J _ _))
  refine MorphismProperty.colimitsOfShape_le (J := Discrete HornIdx) _ ?_
  refine colimitsOfShape.mk' (Discrete.functor hornPiece ⋙ (evaluation _ _).obj X)
    (Discrete.functor simpPiece ⋙ (evaluation _ _).obj X)
    ((evaluation _ _).obj X |>.mapCocone (colimit.cocone (Discrete.functor hornPiece)))
    ((evaluation _ _).obj X |>.mapCocone (colimit.cocone (Discrete.functor simpPiece)))
    (isColimitOfPreserves _ (colimit.isColimit _)) (isColimitOfPreserves _ (colimit.isColimit _))
    (Functor.whiskerRight (Discrete.natTrans fun k => pieceι k.as) ((evaluation _ _).obj X))
    (fun k => hpiece k.as) (fb.app X) (fun k => ?_)
  change (Sigma.ι hornPiece k.as).app X ≫ (Limits.Sigma.map pieceι).app X =
    (pieceι k.as).app X ≫ (Sigma.ι simpPiece k.as).app X
  rw [← NatTrans.comp_app, Sigma.ι_map, NatTrans.comp_app]

/-- The evaluated pushout square. -/
lemma fill_isPushout_app (X : SSet.{0}) :
    IsPushout (fa.app X) (fb.app X) (fillσ.app X) (fillτ.app X) :=
  (IsPushout.of_hasPushout fa fb).map ((evaluation _ _).obj X)

/-- `X ⟶ fillS X` is anodyne. -/
theorem fillσ_app_anodyne (X : SSet.{0}) : J.rlp.llp (fillσ.app X) :=
  IsStableUnderCobaseChange.of_isPushout (fill_isPushout_app X) (fb_app_anodyne X)

/-- The tower at `X`. -/
noncomputable abbrev towerAt (X : SSet.{0}) : ℕ ⥤ SSet.{0} := fillTower ⋙ (evaluation _ _).obj X

lemma towerAt_map_succ (X : SSet.{0}) (n : ℕ) :
    (towerAt X).map (homOfLE (Nat.le_succ n)) = fillσ.app ((iterS n).obj X) := by
  exact congrArg (fun α => NatTrans.app α X) (Functor.ofSequence_map_homOfLE_succ
    (fun n => (Functor.whiskerLeft (iterS n) fillσ : iterS n ⟶ iterS (n + 1))) n)

noncomputable def fillRIso (X : SSet.{0}) : fillR.obj X ≅ colimit (towerAt X) :=
  colimitObjIsoColimitCompEvaluation fillTower X

lemma fillη_app (X : SSet.{0}) : fillη.app X = colimit.ι (towerAt X) 0 ≫ (fillRIso X).inv :=
  (colimitObjIsoColimitCompEvaluation_ι_inv fillTower 0 X).symm

instance coyoneda_finite_preserves_nat (K : SSet.{0}) [K.Finite] :
    PreservesColimitsOfShape ℕ (coyoneda.obj (op K)) := inferInstance

/-- **Every horn in `colim (towerAt X)` has a filler.** -/
theorem hornFill_towerAt (X : SSet.{0}) (k : HornIdx) (h : hornK k ⟶ colimit (towerAt X)) :
    ∃ l : simpK k ⟶ colimit (towerAt X), hornι k ≫ l = h := by
  have hc := isColimitOfPreserves (coyoneda.obj (op (hornK k))) (colimit.isColimit (towerAt X))
  obtain ⟨n, h'', hh''⟩ := Types.jointly_surjective_of_isColimit hc h
  let Y := (iterS n).obj X
  let h' : hornK k ⟶ Y := h''
  have hh' : h' ≫ colimit.ι (towerAt X) n = h := hh''
  let cA : hornK k ⟶ fA.obj Y :=
    Sigma.ι (fun _ : (hornK k ⟶ Y) => hornK k) h' ≫ (Sigma.ι hornPiece k).app Y
  let cB : simpK k ⟶ fB.obj Y :=
    Sigma.ι (fun _ : (hornK k ⟶ Y) => simpK k) h' ≫ (Sigma.ι simpPiece k).app Y
  have h1 : (Sigma.ι hornPiece k).app Y ≫ fa.app Y = (pieceEv k).app Y :=
    (NatTrans.comp_app _ _ _).symm.trans
      (congrArg (fun α => NatTrans.app α Y) (Sigma.ι_desc pieceEv k))
  have h1' : Sigma.ι (fun _ : (hornK k ⟶ Y) => hornK k) h' ≫ (pieceEv k).app Y = h' :=
    Sigma.ι_desc (fun s : (hornK k ⟶ Y) => s) h'
  have e1 : cA ≫ fa.app Y = h' :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun x => (Sigma.ι (fun _ : (hornK k ⟶ Y) => hornK k) h' :
        hornK k ⟶ (hornPiece k).obj Y) ≫ x) h1).trans h1')
  have h2 : (Sigma.ι hornPiece k).app Y ≫ fb.app Y =
      (pieceι k).app Y ≫ (Sigma.ι simpPiece k).app Y :=
    (NatTrans.comp_app _ _ _).symm.trans
      ((congrArg (fun α => NatTrans.app α Y) (Sigma.ι_map pieceι k)).trans
        (NatTrans.comp_app _ _ _))
  have h2' : Sigma.ι (fun _ : (hornK k ⟶ Y) => hornK k) h' ≫ (pieceι k).app Y =
      hornι k ≫ Sigma.ι (fun _ : (hornK k ⟶ Y) => simpK k) h' :=
    Sigma.ι_map (fun _ : (hornK k ⟶ Y) => hornι k) h'
  have e2 : cA ≫ fb.app Y = hornι k ≫ cB :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun x => (Sigma.ι (fun _ : (hornK k ⟶ Y) => hornK k) h' :
        hornK k ⟶ (hornPiece k).obj Y) ≫ x) h2).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun x => x ≫ (Sigma.ι simpPiece k).app Y) h2').trans (Category.assoc _ _ _))))
  have e3 : fa.app Y ≫ fillσ.app Y = fb.app Y ≫ fillτ.app Y := (fill_isPushout_app Y).w
  have e4 : fillσ.app Y ≫ colimit.ι (towerAt X) (n + 1) = colimit.ι (towerAt X) n := by
    rw [← towerAt_map_succ]; exact colimit.w (towerAt X) _
  refine ⟨cB ≫ fillτ.app Y ≫ colimit.ι (towerAt X) (n + 1), ?_⟩
  calc hornι k ≫ cB ≫ fillτ.app Y ≫ colimit.ι (towerAt X) (n + 1)
      = (hornι k ≫ cB) ≫ fillτ.app Y ≫ colimit.ι (towerAt X) (n + 1) := (Category.assoc _ _ _).symm
    _ = (cA ≫ fb.app Y) ≫ fillτ.app Y ≫ colimit.ι (towerAt X) (n + 1) := by rw [e2]
    _ = cA ≫ (fb.app Y ≫ fillτ.app Y) ≫ colimit.ι (towerAt X) (n + 1) :=
        (Category.assoc _ _ _).trans (congrArg (cA ≫ ·) (Category.assoc _ _ _).symm)
    _ = cA ≫ (fa.app Y ≫ fillσ.app Y) ≫ colimit.ι (towerAt X) (n + 1) := by rw [e3]
    _ = (cA ≫ fa.app Y) ≫ fillσ.app Y ≫ colimit.ι (towerAt X) (n + 1) :=
        (congrArg (cA ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
    _ = h := by rw [e1, e4, hh']

/-- A simplicial set in which every horn has a filler is a Kan complex (`J`-fibrant). -/
theorem rlp_J_terminal_of_hornFill (W : SSet.{0})
    (hfill : ∀ (k : HornIdx) (h : hornK k ⟶ W), ∃ l : simpK k ⟶ W, hornι k ≫ l = h) :
    J.rlp (terminal.from W) := by
  intro A B g hg
  obtain ⟨n, hg⟩ := (MorphismProperty.iSup_iff _ g).1 hg
  obtain ⟨i⟩ := hg
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨l, hl⟩ := hfill ⟨n, i⟩ t
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := terminal.hom_ext _ _ }⟩⟩

theorem rlp_J_terminal_towerAt (Z : SSet.{0}) : J.rlp (terminal.from (colimit (towerAt Z))) :=
  rlp_J_terminal_of_hornFill _ (hornFill_towerAt Z)

/-- **`fillR X` is a Kan complex.** -/
theorem fillR_rlp_J (X : SSet.{0}) : J.rlp (terminal.from (fillR.obj X)) := by
  have e : terminal.from (fillR.obj X) = (fillRIso X).hom ≫ terminal.from _ := terminal.hom_ext _ _
  rw [e]
  exact J.rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso _ _) (rlp_J_terminal_towerAt X)

/-- A class closed under identities and composition holds for all maps of an `ℕ`-diagram once it holds
for the successor maps (generic). -/
lemma nat_map_mem {C : Type*} [Category C] (F : ℕ ⥤ C) (W : MorphismProperty C) [W.IsMultiplicative]
    (hsucc : ∀ n : ℕ, W (F.map (homOfLE (Nat.le_succ n)))) (i : ℕ) :
    ∀ (j : ℕ) (h : i ≤ j), W (F.map (homOfLE h)) := by
  intro j h
  induction j, h using Nat.le_induction with
  | base => rw [show homOfLE (le_refl i) = 𝟙 i from rfl, F.map_id]; exact W.id_mem _
  | succ j hij ih =>
    rw [show homOfLE (hij.trans (Nat.le_succ j)) = homOfLE hij ≫ homOfLE (Nat.le_succ j) from rfl,
      F.map_comp]
    exact W.comp_mem _ _ ih (hsucc j)

lemma towerAt_succ_anodyne (X : SSet.{0}) (n : ℕ) :
    J.rlp.llp ((towerAt X).map (homOfLE (Nat.le_succ n))) := by
  rw [towerAt_map_succ]; exact fillσ_app_anodyne _

/-- **`X ⟶ fillR X` is a weak equivalence.** -/
theorem fillη_weak (X : SSet.{0}) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fillη.app X) := by
  let G := towerAt X
  let F : ℕ ⥤ SSet.{0} := (Functor.const ℕ).obj (G.obj 0)
  have han : ∀ i, J.rlp.llp (G.map (homOfLE (Nat.zero_le i))) := fun i =>
    nat_map_mem G J.rlp.llp (towerAt_succ_anodyne X) 0 i (Nat.zero_le i)
  let f : F ⟶ G :=
    { app := fun i => G.map (homOfLE (Nat.zero_le i))
      naturality := fun i j g => by
        change 𝟙 _ ≫ G.map (homOfLE (Nat.zero_le j)) = G.map (homOfLE (Nat.zero_le i)) ≫ G.map g
        rw [Category.id_comp, ← G.map_comp]
        rfl }
  have hF : ∀ i, Mono (F.map (homOfLE (Nat.le_succ i))) := fun i => by
    change Mono (𝟙 _); infer_instance
  have hG : ∀ i, Mono (G.map (homOfLE (Nat.le_succ i))) := fun i =>
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_monomorphisms _ (towerAt_succ_anodyne X i)
  have hc := StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_nat hF hG f
    (fun i => StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences _ (han i))
  let e := colimit.isoColimitCocone ⟨_, isColimitConstCocone ℕ (G.obj 0)⟩
  have he : colimit.ι F 0 ≫ e.hom = 𝟙 _ := colimit.isoColimitCocone_ι_hom _ 0
  have : IsIso (colimit.ι F 0) := by
    have : IsIso (colimit.ι F 0 ≫ e.hom) := by rw [he]; exact IsIso.id (F.obj 0)
    exact IsIso.of_isIso_comp_right _ e.hom
  have h1 : colimit.ι G 0 = colimit.ι F 0 ≫ colimMap f := by
    rw [ι_colimMap]
    change colimit.ι G 0 = G.map (homOfLE (Nat.zero_le 0)) ≫ colimit.ι G 0
    rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from rfl, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hι : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (colimit.ι G 0) := by
    rw [h1]; exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp hc
  rw [fillη_app]
  exact hι.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.ConnectiveComplexKTheory.KQFiltered
