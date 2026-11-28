module

public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.PathPullbackHypercover
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.SeparatedRefinement
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Sites.Hypercover.BaseChange
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.RelativeRefinement
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.EtaleHypercovering
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.SeparatedRefinementLift
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Refinement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy equalization after rigid refinement

Let `Ω` be separably closed and receive the residue fields of the locally noetherian scheme `X`.
For a pointed rigid hypercovering `R`, an étale hypercovering `L` of `X` and two maps
`f g : R.W ⟶ L`, there is a pointed rigid hypercovering `R'` with a map `h : R' ⟶ R` in `HRR(X)`
such that `h ≫ f` and `h ≫ g` are simplicially homotopic (`PathPullback.PHomotopy`)
(`RigidHypercover.exists_homotopy_after_refinement`).

Proof: the path pullback `W = R.W ×_{L^{∂Δ[1]}} L^{Δ[1]}` is a relative étale-surjective
hypercovering of `R.W` (`PathPullback.isRelPHyper_pathπ`, for the class `etSurj` of morphisms of
`Sch/X` that are étale and surjective on underlying schemes). Its separated refinement
`Ksep W ⟶ W ⟶ R.W` lifts geometric points relatively, so `RigidHypercover.exists_pointed_over`
gives `R' ⟶ R` factoring through `W`, and the universal homotopy of `W` restricts to `R'`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.PathPullback StableAdams.EtaleHomotopyType.HomRestriction

namespace StableAdams.EtaleHomotopyType

variable {X : Scheme.{u}}

/-! ### The class of étale surjective morphisms of `Sch/X` -/

variable (X) in
/-- Morphisms of `Sch/X` that are étale and surjective on underlying schemes. -/
def etSurj : MorphismProperty (Over X) := fun _ _ f => Etale f.left ∧ Surjective f.left

instance : (etSurj X).IsStableUnderBaseChange where
  of_isPullback {A B B' S f g f' g'} sq hg := by
    have sq' := sq.map (Over.forget X)
    have := hg.1
    have := hg.2
    exact ⟨MorphismProperty.of_isPullback (P := @Etale) sq' hg.1,
      MorphismProperty.of_isPullback (P := @Surjective) sq' hg.2⟩

instance : (etSurj X).IsStableUnderComposition where
  comp_mem f g hf hg := by
    have := hf.1; have := hf.2; have := hg.1; have := hg.2
    change Etale (f.left ≫ g.left) ∧ Surjective (f.left ≫ g.left)
    exact ⟨inferInstance, inferInstance⟩

instance : (etSurj X).ContainsIdentities where
  id_mem A := by
    change Etale (𝟙 A.left) ∧ Surjective (𝟙 A.left)
    exact ⟨inferInstance, inferInstance⟩

instance : (etSurj X).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun f g e hf => by
    have := hf.1; have := hf.2
    have hg : g.hom.left = e.inv.left.left ≫ f.hom.left ≫ e.hom.right.left := by
      rw [← Over.comp_left, ← Over.comp_left]
      congr 1
      have := Arrow.w e.inv
      rw [← Category.assoc, this, Category.assoc, ← Arrow.comp_right, e.inv_hom_id, Arrow.id_right,
        Category.comp_id]
    have : IsIso e.inv.left.left :=
      inferInstanceAs (IsIso ((Over.forget X).map ((Arrow.leftFunc).map e.inv)))
    have : IsIso e.hom.right.left :=
      inferInstanceAs (IsIso ((Over.forget X).map ((Arrow.rightFunc).map e.hom)))
    change Etale g.hom.left ∧ Surjective g.hom.left
    rw [hg]
    exact ⟨inferInstance, inferInstance⟩

/-- A simplicial object of `Sch/X` with étale surjective `K₀ ⟶ X` and matching maps is an
`etSurj`-hypercovering. -/
lemma isPHyper_etSurj (K : SimplicialObject (Over X)) [Etale (K.obj (op ⦋0⦌)).hom]
    [Surjective (K.obj (op ⦋0⦌)).hom] [∀ n, Etale (matchingHom K n)]
    [∀ n, Surjective (matchingHom K n)] : IsPHyper (etSurj X) K := by
  refine ⟨?_, fun k => ⟨(inferInstance : Etale (matchingHom K k)),
    (inferInstance : Surjective (matchingHom K k))⟩⟩
  have h : terminal.from (K.obj (op ⦋0⦌)) =
      (Over.homMk (K.obj (op ⦋0⦌)).hom : K.obj (op ⦋0⦌) ⟶ Over.mk (𝟙 X)) ≫
        (Over.mkIdTerminal.uniqueUpToIso terminalIsTerminal).hom := terminal.hom_ext _ _
  rw [h]
  refine (MorphismProperty.cancel_right_of_respectsIso (etSurj X) _ _).2 ?_
  change Etale (K.obj (op ⦋0⦌)).hom ∧ Surjective (K.obj (op ⦋0⦌)).hom
  exact ⟨inferInstance, inferInstance⟩

lemma etale_zero_of_isPHyper {K : SimplicialObject (Over X)} (hK : IsPHyper (etSurj X) K) :
    Etale (K.obj (op ⦋0⦌)).hom := by
  have h : (K.obj (op ⦋0⦌)).hom = (terminal.from (K.obj (op ⦋0⦌))).left ≫
      (Over.mkIdTerminal.uniqueUpToIso terminalIsTerminal).inv.left := by
    rw [← Over.comp_left]
    exact (Over.w (terminal.from (K.obj (op ⦋0⦌)) ≫
      (Over.mkIdTerminal.uniqueUpToIso terminalIsTerminal).inv)).symm.trans (Category.comp_id _)
  have := hK.1.1
  have : IsIso (Over.mkIdTerminal.uniqueUpToIso (terminalIsTerminal (C := Over X))).inv.left :=
    inferInstanceAs (IsIso ((Over.forget X).map
      (Over.mkIdTerminal.uniqueUpToIso (terminalIsTerminal (C := Over X))).inv))
  rw [h]
  infer_instance

/-! ### Geometric points along relative `etSurj`-hypercoverings -/

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

lemma lift_pt_of_etSurj {A B : Over X} (q : A ⟶ B) (hq : etSurj X q) (r : Spec (.of Ω) ⟶ B.left) :
    ∃ y : Spec (.of Ω) ⟶ A.left, y ≫ q.left = r := by
  have := hq.1
  have := hq.2
  exact exists_lift_of_etale q.left r (q.left.surjective (r (Classical.arbitrary _))).choose
    (q.left.surjective _).choose_spec

/-- **Relative lifting of geometric points** along a relative `etSurj`-hypercovering. -/
lemma lift_rel_of_isRelPHyper {W B : SimplicialObject (Over X)} (w : W ⟶ B)
    (hw : IsRelPHyper w (etSurj X)) (n : ℕ) (a : Spec (.of Ω) ⟶ matchingObj W n)
    (r : Spec (.of Ω) ⟶ (B.obj (op ⦋n + 1⦌)).left)
    (h : a ≫ (((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌)).left = r ≫ matchingHom B n) :
    ∃ y : Spec (.of Ω) ⟶ (W.obj (op ⦋n + 1⦌)).left,
      y ≫ matchingHom W n = a ∧ y ≫ (w.app (op ⦋n + 1⦌)).left = r := by
  let T : Over X := Over.mk (r ≫ (B.obj (op ⦋n + 1⦌)).hom)
  let r' : T ⟶ B.obj (op ⦋n + 1⦌) := Over.homMk r
  have ha : a ≫ (((SimplicialObject.cosk n).obj W).obj (op ⦋n + 1⦌)).hom =
      r ≫ (B.obj (op ⦋n + 1⦌)).hom := by
    rw [← Over.w (((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌)), ← Category.assoc, h,
      Category.assoc]
    erw [Over.w (((SimplicialObject.coskAdj n).unit.app B).app (op ⦋n + 1⦌))]
    rfl
  let a' : T ⟶ ((SimplicialObject.cosk n).obj W).obj (op ⦋n + 1⦌) := Over.homMk a ha
  let s : T ⟶ relObj w n := pullback.lift r' a' (Over.OverMorphism.ext h.symm)
  obtain ⟨y, hy⟩ := lift_pt_of_etSurj (Ω := Ω) (relMatch w n) (hw.2 n) s.left
  refine ⟨y, ?_, ?_⟩
  · have e := congrArg (· ≫ (pullback.snd (unitAt B n) (Mmap w n)).left) hy
    simp only [Category.assoc] at e
    rw [← Over.comp_left, relMatch_snd, ← Over.comp_left, pullback.lift_snd] at e
    exact e
  · have e := congrArg (· ≫ (pullback.fst (unitAt B n) (Mmap w n)).left) hy
    simp only [Category.assoc] at e
    rw [← Over.comp_left, relMatch_fst, ← Over.comp_left, pullback.lift_fst] at e
    exact e

/-! ### Rigid refinement over a relative hypercovering, without separatedness -/

lemma isIso_refinementMap_zero (K : SimplicialObject (Over X)) [∀ n, Etale (matchingHom K n)]
    [Etale (K.obj (op ⦋0⦌)).hom] :
    IsIso ((SeparatedRefine.refinementMap K).app (op ⦋0⦌)) := by
  change IsIso ((SeparatedRefine.kφ K 0).app (op ⟨⦋0⦌, le_rfl⟩))
  rw [SeparatedRefine.kφ, NatTrans.comp_app, eqToHom_app]
  have : (SeparatedRefine.kseq K 0).φ = 𝟙 _ := rfl
  rw [this, NatTrans.id_app]
  erw [Category.comp_id]
  exact (eqToIso (congrArg (fun T => T.obj (op ⟨⦋0⦌, le_rfl⟩)) (SeparatedRefine.kpK K 0).symm)).isIso_hom

/-- **Pointed rigid refinements over a relative `etSurj`-hypercovering.** -/
theorem RigidHypercover.exists_pointed_over_rel [IsLocallyNoetherian X] {R : RigidHypercover Ω X}
    (hR : R.Pointed) {W : SimplicialObject (Over X)} (w : W ⟶ R.W) (hw : IsRelPHyper w (etSurj X))
    (hW : IsPHyper (etSurj X) W) :
    ∃ (R' : RigidHypercover Ω X) (g : R' ⟶ R) (k : R'.W ⟶ W), R'.Pointed ∧ k ≫ w = g.f := by
  have : ∀ n, Etale (matchingHom W n) := fun n => (hW.2 n).1
  have : ∀ n, Surjective (matchingHom W n) := fun n => (hW.2 n).2
  have : Etale (W.obj (op ⦋0⦌)).hom := etale_zero_of_isPHyper hW
  let K := SeparatedRefine.Ksep W
  let ρ := SeparatedRefine.refinementMap W
  have : Etale (K.obj (op ⦋0⦌)).hom := (SeparatedRefine.Ksep_obj_zero W).symm ▸ inferInstance
  have : ∀ n, Etale (matchingHom K n) := SeparatedRefine.etale_matchingHom_Ksep W
  have : ∀ n, IsSeparated (matchingHom K n) := SeparatedRefine.isSeparated_matchingHom_Ksep W
  have h0 : ∀ r : Spec (.of Ω) ⟶ (R.W.obj (op ⦋0⦌)).left,
      ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋0⦌)).left, y ≫ ((ρ ≫ w).app (op ⦋0⦌)).left = r := by
    intro r
    obtain ⟨y, hy⟩ := lift_pt_of_etSurj (Ω := Ω) (w.app (op ⦋0⦌)) hw.1 r
    have := isIso_refinementMap_zero W
    refine ⟨y ≫ (inv (ρ.app (op ⦋0⦌))).left, ?_⟩
    rw [NatTrans.comp_app, Over.comp_left, ← Category.assoc, Category.assoc y, ← Over.comp_left,
      IsIso.inv_hom_id, Over.id_left, Category.comp_id, hy]
  have hrel : ∀ (n : ℕ) (a : Spec (.of Ω) ⟶ matchingObj K n)
      (r : Spec (.of Ω) ⟶ (R.W.obj (op ⦋n + 1⦌)).left),
      a ≫ (((SimplicialObject.cosk n).map (ρ ≫ w)).app (op ⦋n + 1⦌)).left = r ≫ matchingHom R.W n →
        ∃ y : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left,
          y ≫ matchingHom K n = a ∧ y ≫ ((ρ ≫ w).app (op ⦋n + 1⦌)).left = r := by
    intro n a r h
    have hc : (((SimplicialObject.cosk n).map (ρ ≫ w)).app (op ⦋n + 1⦌)).left =
        (((SimplicialObject.cosk n).map ρ).app (op ⦋n + 1⦌)).left ≫
          (((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌)).left := by
      rw [Functor.map_comp, NatTrans.comp_app, Over.comp_left]
    rw [hc, ← Category.assoc] at h
    obtain ⟨y₁, hy₁, hy₁'⟩ := lift_rel_of_isRelPHyper (Ω := Ω) w hw n _ r h
    obtain ⟨z, hz, hz'⟩ := SeparatedRefine.lift_rel (Ω := Ω) W n a y₁ hy₁.symm
    refine ⟨z, hz, ?_⟩
    rw [NatTrans.comp_app, Over.comp_left, ← Category.assoc, hz', hy₁']
  obtain ⟨R', g, k, hR', hk⟩ := RigidHypercover.exists_pointed_over hR (ρ ≫ w) h0 hrel
  exact ⟨R', g, k ≫ ρ, hR', (Category.assoc _ _ _).trans hk⟩

/-! ### Homotopy equalization -/

def PHomotopy.ofEq {W L : SimplicialObject (Over X)} {f f' g g' : W ⟶ L} (h₁ : f = f')
    (h₂ : g = g') (H : PHomotopy f g) : PHomotopy f' g' := by
  subst h₁ h₂
  exact H

/-- **Homotopy equalization after rigid refinement.** For `Ω` separably closed receiving the
residue fields of the locally noetherian scheme `X`, a pointed rigid hypercovering `R`, a
simplicial object `L` of `Sch/X` with étale surjective `L₀ ⟶ X` and matching maps, and two maps
`f g : R.W ⟶ L`, there is a pointed rigid hypercovering `R'` with `h : R' ⟶ R` in `HRR(X)` such
that `h ≫ f` and `h ≫ g` are simplicially homotopic. -/
theorem RigidHypercover.exists_homotopy_after_refinement [IsLocallyNoetherian X]
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)) {R : RigidHypercover Ω X}
    (hR : R.Pointed) (L : SimplicialObject (Over X)) [Etale (L.obj (op ⦋0⦌)).hom]
    [Surjective (L.obj (op ⦋0⦌)).hom] [∀ n, Etale (matchingHom L n)]
    [∀ n, Surjective (matchingHom L n)] (f g : R.W ⟶ L) :
    ∃ (R' : RigidHypercover Ω X) (h : R' ⟶ R), R'.Pointed ∧ Nonempty (PHomotopy (h.f ≫ f) (h.f ≫ g)) := by
  have hRh := R.isHypercoveringAugmentation_of_isSepClosed hΩ₀
  have e₀ := etale_surjective_of_singleton_mem _ hRh.1
  have eₙ := fun n => etale_surjective_of_singleton_mem _
    (singleton_matchingHom_mem_of_isHypercoveringAugmentation _ R.W hRh n)
  have : Etale (R.W.obj (op ⦋0⦌)).hom := e₀.1
  have : Surjective (R.W.obj (op ⦋0⦌)).hom := e₀.2
  have : ∀ n, Etale (matchingHom R.W n) := fun n => (eₙ n).1
  have : ∀ n, Surjective (matchingHom R.W n) := fun n => (eₙ n).2
  have hB := isPHyper_etSurj R.W
  have hL := isPHyper_etSurj L
  obtain ⟨R', h, k, hR', hk⟩ := RigidHypercover.exists_pointed_over_rel (Ω := Ω) hR (pathπ f g)
    (isRelPHyper_pathπ (etSurj X) f g hL) (isPHyper_pathPullback (etSurj X) f g hB hL)
  refine ⟨R', h, hR', ⟨PHomotopy.ofEq ?_ ?_ ((pathHomotopy f g).precomp k)⟩⟩
  · rw [← Category.assoc, hk]
  · rw [← Category.assoc, hk]

end StableAdams.EtaleHomotopyType
