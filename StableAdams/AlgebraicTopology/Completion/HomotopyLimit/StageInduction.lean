module

public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ReducedFreeProIso
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From stage `0` to all stages of the affine resolution

For a coherently pointed diagram `F` of simplicial sets, translation by the iterated basepoint
(`eK`, natural for pointed maps by `eK_natural`) identifies `U (KMod (A^s F j))` with `A^{s+1} F j`,
hence `ΦF (kStageDiag F s) ≅ kStageDiag F (s + 1)` (`stageSuccIso`), compatibly with pointed maps
(`stageSuccIso_comm`). Since `ΦF` preserves uniform pro-isomorphisms (`proZero_ΦF_of_proIso`) and
these transfer along isomorphisms (`proIso_transfer`), stage `0` gives every stage
(`kStage_proIso_of_zero`).
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology AlgebraicGeometry HomotopicalAlgebra
  StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

section transfer

variable {R : Type u} [Ring R] {I : Type u₁} [Category.{v₁} I]

lemma Hm_id (A : SimplicialObject (ModuleCat.{u} R)) (n : ℕ) : Hm (𝟙 A) n = LinearMap.id := by
  rw [Hm, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  rfl

lemma Hm_iso_bijective {A B : SimplicialObject (ModuleCat.{u} R)} (e : A ≅ B) (n : ℕ) :
    Function.Bijective (Hm e.hom n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨Hm e.inv n, fun x => ?_, fun y => ?_⟩
  · rw [← LinearMap.comp_apply, ← Hm_comp, e.hom_inv_id, Hm_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← Hm_comp, e.inv_hom_id, Hm_id, LinearMap.id_apply]

variable {D E D' E' : I ⥤ SimplicialObject (ModuleCat.{u} R)}

/-- **Uniform pro-isomorphisms transfer along isomorphisms of arrows.** -/
theorem proIso_transfer (β : D ⟶ E) (β' : D' ⟶ E') (eD : D ≅ D') (eE : E ≅ E')
    (hsq : β ≫ eE.hom = eD.hom ≫ β') (n : ℕ) (h : ProKerZero β n ∧ ProCokerZero β n) :
    ProKerZero β' n ∧ ProCokerZero β' n := by
  have sq : ∀ j c, Hm (β'.app j) n (Hm (eD.hom.app j) n c) = Hm (eE.hom.app j) n (Hm (β.app j) n c) :=
    fun j c => by
      rw [← LinearMap.comp_apply, ← Hm_comp, ← LinearMap.comp_apply, ← Hm_comp,
        ← NatTrans.comp_app, ← NatTrans.comp_app, hsq]
  have bD := fun j => Hm_iso_bijective (eD.app j) n
  have bE := fun j => Hm_iso_bijective (eE.app j) n
  refine ⟨fun j => ?_, fun j => ?_⟩
  · obtain ⟨j', f, hf⟩ := h.1 j
    refine ⟨j', f, fun c' hc' => ?_⟩
    obtain ⟨c, rfl⟩ := (bD j').2 c'
    change Hm (β'.app j') n (Hm (eD.hom.app j') n c) = 0 at hc'
    rw [sq] at hc'
    have h0 := hf c ((injective_iff_map_eq_zero _).1 (bE j').1 _ hc')
    rw [← LinearMap.comp_apply, ← Hm_comp]
    change Hm (eD.hom.app j' ≫ D'.map f) n c = 0
    rw [← eD.hom.naturality, Hm_comp, LinearMap.comp_apply, h0, map_zero]
  · obtain ⟨j', f, hf⟩ := h.2 j
    refine ⟨j', f, fun d' => ?_⟩
    obtain ⟨d, rfl⟩ := (bE j').2 d'
    obtain ⟨c, hc⟩ := hf d
    refine ⟨Hm (eD.hom.app j) n c, ?_⟩
    change Hm (β'.app j) n (Hm (eD.hom.app j) n c) = Hm (E'.map f) n (Hm (eE.hom.app j') n d)
    have e : Hm (E'.map f) n (Hm (eE.hom.app j') n d) = Hm (eE.hom.app j) n (Hm (E.map f) n d) := by
      rw [← LinearMap.comp_apply, ← Hm_comp, ← eE.hom.naturality, Hm_comp, LinearMap.comp_apply]
    rw [sq, e, hc]

end transfer

section stages

variable {k : Type u} [Field k] {I : Type u₁} [Category.{v₁} I]

/-- `KMod` of an isomorphism of simplicial sets. -/
def KModIso {S S' : SSet.{u}} (e : S ≅ S') : KMod k S ≅ KMod k S' where
  hom := KMap e.hom
  inv := KMap e.inv
  hom_inv_id := by rw [← KMap_comp, e.hom_inv_id, KMap_id]
  inv_hom_id := by rw [← KMap_comp, e.inv_hom_id, KMap_id]

/-- The translation isomorphism at stage `s`, objectwise. -/
abbrev stageE (F : I ⥤ SSet.{u}) (b : CoherentPoint F) (s : ℕ) (j : I) :
    KMod k (pw (simplicialMonad k) s (F.obj j)) ⋙ forget (ModuleCat.{u} k) ≅
      (simplicialMonad k).obj (pw (simplicialMonad k) s (F.obj j)) :=
  eK k (pw (simplicialMonad k) s (F.obj j)) (bp k (F.obj j) (b.pt j) s)
    (bp_map k (F.obj j) (b.pt j) s)

/-- **`ΦF` of the stage `s` is the stage `s + 1`.** -/
def stageSuccIso (F : I ⥤ SSet.{u}) (b : CoherentPoint F) (s : ℕ) :
    kStageDiag (R := k) F s ⋙ ΦF k ≅ kStageDiag (R := k) F (s + 1) :=
  NatIso.ofComponents (fun j => KModIso (stageE F b s j)) fun {j j'} f => by
    change KMap (R := k) (Umap (KMap (pwMap (simplicialMonad k) s (F.map f)))) ≫
        KMap (stageE F b s j').hom =
      KMap (stageE F b s j).hom ≫ KMap ((simplicialMonad k).map (pwMap (simplicialMonad k) s (F.map f)))
    rw [← KMap_comp, ← KMap_comp]
    congr 1
    exact eK_natural k _ _ _ (bp_map k (F.obj j) (b.pt j) s) (bp_map k (F.obj j') (b.pt j') s)
      fun p => bp_natural k (b.pt j) (b.pt j') (F.map f) (b.nat f) s p

lemma stageSuccIso_comm {F G : I ⥤ SSet.{u}} (bF : CoherentPoint F) (bG : CoherentPoint G)
    (α : F ⟶ G) (hα : ∀ i, (α.app i).app _ (bF.pt i) = bG.pt i) (s : ℕ) :
    Functor.whiskerRight (kStageMap (R := k) α s) (ΦF k) ≫ (stageSuccIso G bG s).hom =
      (stageSuccIso F bF s).hom ≫ kStageMap (R := k) α (s + 1) := by
  ext j : 2
  change KMap (R := k) (Umap (KMap (pwMap (simplicialMonad k) s (α.app j)))) ≫
      KMap (stageE G bG s j).hom =
    KMap (stageE F bF s j).hom ≫ KMap ((simplicialMonad k).map (pwMap (simplicialMonad k) s (α.app j)))
  rw [← KMap_comp, ← KMap_comp]
  congr 1
  exact eK_natural k _ _ _ (bp_map k (F.obj j) (bF.pt j) s) (bp_map k (G.obj j) (bG.pt j) s)
    fun p => bp_natural k (bF.pt j) (bG.pt j) (α.app j) (hα j) s p

variable [Quiver.IsThin I] [IsCofiltered I]

/-- **Stage `0` uniform pro-isomorphisms give them at every stage.** -/
theorem kStage_proIso_of_zero {F G : I ⥤ SSet.{u}} (bF : CoherentPoint F) (bG : CoherentPoint G)
    (α : F ⟶ G) (hα : ∀ i, (α.app i).app _ (bF.pt i) = bG.pt i)
    (h0 : ∀ n, ProKerZero (kStageMap (R := k) α 0) n ∧ ProCokerZero (kStageMap (R := k) α 0) n) :
    ∀ s n, ProKerZero (kStageMap (R := k) α s) n ∧ ProCokerZero (kStageMap (R := k) α s) n := by
  intro s
  induction s with
  | zero => exact h0
  | succ s ih =>
    intro n
    exact proIso_transfer _ _ (stageSuccIso F bF s) (stageSuccIso G bG s)
      (stageSuccIso_comm bF bG α hα s) n (proZero_ΦF_of_proIso _ ih n)

end stages

end HolimTot

end StableAdams.EtaleHomotopyType
