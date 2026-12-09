module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CellularComparison
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.HomotopyPushout
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.Rigidification
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.SingleCell
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizationUnit
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.Graph
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.DwyerKanInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `B 𝔖 wJ` is weak: one cell, then coproducts

* `bS_id`, `isIso_bS`: `B 𝔖` is functorial and sends isomorphisms to isomorphisms;
* **`bS_weak_of_tMap`**: for `g : K ⟶ K'` bijective on vertices, if the total localization
  `T(g) = S(𝔖 g)` is homwise weak then `B 𝔖 g` is weak (DK invariance `bS_weak_of_DK` for
  `T(g)`, then the square `B ℓ ≫ B T(g) = B 𝔖 g ≫ B ℓ` with `B ℓ` weak);
* **`bS_ΔJ_weak`**: `B 𝔖 ΔJ : B 𝔖 Δ[1] ⟶ B 𝔖 J` is weak (`tDeltaJ_weak`);
* `chn_fst`, `hom_fst`, `hom_lift`: in `𝔖 (Σ_i P_i)` every bead of an arrow lies in the summand of
  its source, and every arrow between vertices of `P_i` comes from `𝔖 P_i`;
* `nerve_lift`: chains whose objects and consecutive arrows lift along a functor injective on
  objects lift;
* **`isIso_cmpB`**: `Σ_i B 𝔖 P_i ⟶ B 𝔖 (Σ_i P_i)` is an isomorphism;
* **`bS_sigMap_weak`**: `B 𝔖` of a sigma of maps with weak `B 𝔖` is weak;
* **`hJ_weak`**: `B 𝔖 wJ : B 𝔖 ∐_w Δ[1] ⟶ B 𝔖 ∐_w J` is weak — input `hJ` of
  `star_of_graph`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
  StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel

/-! ### Functoriality of `B 𝔖` -/

lemma nerveMapB_id {C : Type u} [Category.{u} C] [SimplicialCategory C] :
    nerveMapB (EnrichedFunctor.id SSet.{u} C) = 𝟙 _ := by
  ext n m x
  rfl

lemma bS_id (K : SSet.{u}) : bS (𝟙 K) = 𝟙 _ := by
  rw [bS, TotalMarkingReduction.rigS_id, nerveMapB_id]
  exact CategoryTheory.Functor.map_id _ _

instance isIso_bS {K K' : SSet.{u}} (e : K ⟶ K') [IsIso e] : IsIso (bS e) :=
  ⟨⟨bS (inv e), by rw [← bS_comp, IsIso.hom_inv_id, bS_id],
    by rw [← bS_comp, IsIso.inv_hom_id, bS_id]⟩⟩

/-! ### One cell -/

lemma rigS_obj_bij {K K' : SSet.{u}} (g : K ⟶ K') (hg : Function.Bijective (g.app (op ⦋0⦌))) :
    Function.Bijective (rigS g).obj := by
  refine ⟨fun X Y h => ?_, fun Y => ?_⟩
  · have h1 : g.app _ (ForgetEnrichment.to SSet.{u} X).as =
        g.app _ (ForgetEnrichment.to SSet.{u} Y).as :=
      congrArg (fun Z : RigS K' => (ForgetEnrichment.to SSet.{u} Z).as) h
    have h2 := hg.1 h1
    exact congrArg (fun v => (ForgetEnrichment.of SSet.{u} (Rig.mk v) : RigS K)) h2
  · obtain ⟨v, hv⟩ := hg.2 (ForgetEnrichment.to SSet.{u} Y).as
    refine ⟨ForgetEnrichment.of SSet.{u} (Rig.mk v), ?_⟩
    change ForgetEnrichment.of SSet.{u} (Rig.mk (g.app _ v)) = Y
    rw [hv]
    rfl

/-- **`B 𝔖 g` is weak when `T(g)` is homwise weak** (`g` bijective on vertices). -/
theorem bS_weak_of_tMap {K K' : SSet.{u}} (g : K ⟶ K')
    (hg : Function.Bijective (g.app (op ⦋0⦌)))
    (h : ∀ a b : SCatM (TotalMarkingReduction.tot K), SSetW.IsWeakEquivalence ((tMap.{u} g).map a b)) :
    SSetW.IsWeakEquivalence (bS g) := by
  have hT : SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB (tMap.{u} g))) :=
    bS_weak_of_DK.{u} (tMap.{u} g) (rigS_obj_bij g hg) h
  have e := congrArg (fun F => Bisimplicial.diag.map (nerveMapB F))
    (SMap_l (rigS g) (TotalMarkingReduction.markF_all (TotalMarkingReduction.tot K) (TotalMarkingReduction.markL_id_all K') (rigS g)))
  simp only [diag_nerveMapB_comp] at e
  have h1 : SSetW.IsWeakEquivalence (bS g ≫
      Bisimplicial.diag.map (nerveMapB (lFun (TotalMarkingReduction.tot K')))) := by
    change SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB (rigS g)) ≫
      Bisimplicial.diag.map (nerveMapB (lFun (TotalMarkingReduction.tot K'))))
    rw [← e]
    exact (diag_nerve_ell_weak K).comp hT
  exact SSetW.IsWeakEquivalence.of_comp_left (diag_nerve_ell_weak K') h1

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat in
lemma ΔJ_bij : Function.Bijective (StableAdams.SectionedFibrationClassification.Core.ΔJ.{u}.app (op ⦋0⦌)) := by
  refine ⟨(mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance _), fun G => ?_⟩
  refine ⟨SSet.stdSimplex.objEquiv.{u}.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (G.obj 0).as.down), ?_⟩
  refine ComposableArrows.ext₀ ?_
  change Codiscrete.mk (ULift.up ((SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ (G.obj 0).as.down))).toOrderHom 0)) = G.obj 0
  rw [Equiv.apply_symm_apply]
  rfl

/-- **One cell**: `B 𝔖 ΔJ : B 𝔖 Δ[1] ⟶ B 𝔖 J` is weak. -/
theorem bS_ΔJ_weak : SSetW.IsWeakEquivalence (bS StableAdams.SectionedFibrationClassification.Core.ΔJ.{u}) :=
  bS_weak_of_tMap _ ΔJ_bij fun a b => TotalMarkingReduction.tDeltaJ_weak a b

/-! ### Coproducts -/

section Coprod

variable {I : Type u} (P : I → SSet.{u})

instance mono_sigI (i : I) : Mono (sigI P i) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ h =>
    eq_of_heq (Sigma.mk.inj h).2

variable {P} {q : ℕ}

lemma chn_fst (l : List (NB (SigS P) q)) : ∀ (x y : (SigS P) _⦋0⦌), Chn x y l →
    (∀ b ∈ l, b.τ.1 = x.1) ∧ y.1 = x.1 := by
  induction l with
  | nil =>
    intro x y h
    exact ⟨fun _ hb => absurd hb List.not_mem_nil, by rw [show x = y from h]⟩
  | cons b l ih =>
    intro x y h
    have hs : b.τ.1 = x.1 := (congrArg Sigma.fst h.1 : _)
    obtain ⟨h1, h2⟩ := ih b.tgt y h.2
    have ht : b.tgt.1 = b.τ.1 := rfl
    refine ⟨fun c hc => ?_, by rw [h2, ht, hs]⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hs
    · rw [h1 c hc, ht, hs]

lemma hom_fst {X Y : Deg (RigS (SigS P)) q} (f : X ⟶ Y) : (dv Y).1 = (dv X).1 := by
  obtain ⟨l', hl⟩ := (nfEquiv q (dv X) (dv Y)).surjective f
  exact (chn_fst l'.1 (dv X) (dv Y) l'.2.2).2

lemma mem_range_sigI {U : SimplexCategoryᵒᵖ} (σ : (SigS P).obj U) {i : I} (h : σ.1 = i) :
    σ ∈ Set.range ((sigI P i).app U) := by
  obtain ⟨j, t⟩ := σ
  change j = i at h
  subst h
  exact ⟨t, rfl⟩

lemma hom_lift (i : I) (X' Y' : Deg (RigS (P i)) q)
    (f : (degFun (rigS (sigI P i)) q).obj X' ⟶ (degFun (rigS (sigI P i)) q).obj Y') :
    ∃ w : X' ⟶ Y', (degFun (rigS (sigI P i)) q).map w = f := by
  obtain ⟨⟨l, hn, h⟩, hl⟩ := (nfEquiv q ((sigI P i).app _ (dv X')) ((sigI P i).app _ (dv Y'))).surjective f
  have hb := (chn_fst l _ _ h).1
  obtain ⟨w, hw⟩ := HomwiseAnodyneRigidification.lift_word (sigI P i) l (dv X') (dv Y') h fun b hbl =>
    mem_range_sigI _ (hb b hbl)
  exact ⟨w, hw.trans hl⟩

end Coprod

section Lift

variable {A B : Type u} [Category.{u} A] [Category.{u} B]

/-- **Lifting chains along a functor**: if the objects of `τ` are `G.obj (a j)` and each
consecutive arrow is the image of an arrow between the chosen objects, `τ` lifts. -/
lemma nerve_lift (G : A ⥤ B) {n : ℕ} (τ : ComposableArrows B n) (a : Fin (n + 1) → A)
    (ha : ∀ j, G.obj (a j) = τ.obj j)
    (hm : ∀ i : Fin n, ∃ f : a i.castSucc ⟶ a i.succ, HEq (G.map f) (τ.map' i.1 (i.1 + 1))) :
    ∃ σ : ComposableArrows A n, σ ⋙ G = τ := by
  choose f hf using hm
  refine ⟨ComposableArrows.mkOfObjOfMapSucc a f, ComposableArrows.ext (fun j => ha j) fun i hi => ?_⟩
  refine (conj_eqToHom_iff_heq _ _ (ha _) (ha _)).2 ?_
  change HEq (G.map ((ComposableArrows.mkOfObjOfMapSucc a f).map' i (i + 1))) _
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ a f i hi]
  exact hf ⟨i, hi⟩

end Lift

section Cmp

variable {I : Type u} (P : I → SSet.{u})

lemma degFun_sigI_obj_dv (i : I) {q : ℕ} (X : Deg (RigS (P i)) q) :
    dv ((degFun (rigS (sigI P i)) q).obj X) = ⟨i, dv X⟩ := rfl

/-- **Chains of `(𝔖 Σ P)_q` come from a single summand.** -/
theorem cmp_bij (q n : ℕ) : Function.Bijective
    (fun z : Σ i, ComposableArrows (Deg (RigS (P i)) q) n =>
      z.2 ⋙ degFun (rigS (sigI P z.1)) q) := by
  refine ⟨fun z z' h => ?_, fun τ => ?_⟩
  · obtain ⟨i, σ⟩ := z
    obtain ⟨j, σ'⟩ := z'
    change σ ⋙ degFun (rigS (sigI P i)) q = σ' ⋙ degFun (rigS (sigI P j)) q at h
    have hij : i = j := congrArg (fun Z : Deg (RigS (SigS P)) q => (dv Z).1)
      (Functor.congr_obj h 0)
    subst hij
    have hm := mono_nerve_rigS (sigI P i) q
    have := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hm (op ⦋n⦌))
    exact Sigma.ext rfl (heq_of_eq (this h))
  · let i := (dv (τ.obj 0)).1
    have hcomp : ∀ j : Fin (n + 1), (dv (τ.obj j)).1 = i := by
      intro j
      obtain ⟨j, hj⟩ := j
      induction j with
      | zero => rfl
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 := hom_fst (P := P) (q := q) (ComposableArrows.map' τ j (j + 1) (by omega) (by omega))
        exact h2.trans h1
    choose x' hx' using fun j => mem_range_sigI (dv (τ.obj j)) (hcomp j)
    let a : Fin (n + 1) → Deg (RigS (P i)) q := fun j =>
      ForgetEnrichment.of SSet.{u} (Rig.mk (x' j))
    have ha : ∀ j, (degFun (rigS (sigI P i)) q).obj (a j) = τ.obj j := by
      intro j
      change ForgetEnrichment.of SSet.{u} (Rig.mk ((sigI P i).app _ (x' j))) = τ.obj j
      rw [hx' j]
      rfl
    obtain ⟨σ, hσ⟩ := nerve_lift (degFun (rigS (sigI P i)) q) τ a ha fun k => by
      obtain ⟨w, hw⟩ := hom_lift (P := P) (q := q) i (a k.castSucc) (a k.succ)
        (eqToHom (ha k.castSucc) ≫ ComposableArrows.map' τ k.1 (k.1 + 1) ≫
          eqToHom (ha k.succ).symm)
      refine ⟨w, ?_⟩
      rw [hw]
      exact (conj_eqToHom_iff_heq _ _ (ha _) (ha _)).1 rfl
    exact ⟨⟨i, σ⟩, hσ⟩

/-- **`Σ_i B 𝔖 P_i ⟶ B 𝔖 (Σ_i P_i)`.** -/
def cmpB : SigS (fun i => Bisimplicial.diag.obj (nerveB (RigS (P i)))) ⟶
    Bisimplicial.diag.obj (nerveB (RigS (SigS P))) :=
  sigDesc fun i => bS (sigI P i)

instance isIso_cmpB : IsIso (cmpB P) := by
  refine isIso_of_bij _ fun U => ?_
  obtain ⟨m, rfl⟩ := RigidificationCubeFiltration.simplex_op U
  exact cmp_bij P m m

variable {P} {P' : I → SSet.{u}}

lemma cmpB_nat (g : ∀ i, P i ⟶ P' i) :
    cmpB P ≫ bS (sigMap g) = sigMap (fun i => bS (g i)) ≫ cmpB P' := by
  refine sig_hom_ext fun i => ?_
  rw [cmpB, sigI_desc_assoc, ← bS_comp]
  change bS (g i ≫ sigI P' i) = _
  rw [bS_comp, sigMap, ← Category.assoc, sigI_desc, Category.assoc, cmpB, sigI_desc]

/-- **`B 𝔖` of a sigma of maps.** -/
theorem bS_sigMap_weak (g : ∀ i, P i ⟶ P' i) (hg : ∀ i, SSetW.IsWeakEquivalence (bS (g i))) :
    SSetW.IsWeakEquivalence (bS (sigMap g)) := by
  have h : SSetW.IsWeakEquivalence (cmpB P ≫ bS (sigMap g)) := by
    rw [cmpB_nat]
    exact (sigMap_weak _ hg).comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) h

end Cmp

/-! ### The categorical coproduct -/

section Cat

variable {I : Type u} {P P' : I → SSet.{u}}

/-- `Σ P ≅ ∐ P`. -/
abbrev sigIso (P : I → SSet.{u}) : SigS P ≅ ∐ P :=
  (sigIsColimit P).coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor P))

lemma sigIso_sq (f : ∀ i, P i ⟶ P' i) :
    sigMap f ≫ (sigIso P').hom = (sigIso P).hom ≫ Limits.Sigma.map f := by
  apply sig_hom_ext
  intro α
  have h1 : sigI P α ≫ (sigIso P).hom = Sigma.ι P α :=
    (sigIsColimit P).comp_coconePointUniqueUpToIso_hom _ ⟨α⟩
  have h2 : sigI P' α ≫ (sigIso P').hom = Sigma.ι P' α :=
    (sigIsColimit P').comp_coconePointUniqueUpToIso_hom _ ⟨α⟩
  have h3 : sigI P α ≫ sigMap f = f α ≫ sigI P' α := rfl
  rw [reassoc_of% h3, h2, reassoc_of% h1, Sigma.ι_map]

/-- **`B 𝔖` of a coproduct of maps.** -/
theorem bS_sigma_map_weak (f : ∀ i, P i ⟶ P' i) (hf : ∀ i, SSetW.IsWeakEquivalence (bS (f i))) :
    SSetW.IsWeakEquivalence (bS (Limits.Sigma.map f)) := by
  have e : Limits.Sigma.map f = (sigIso P).inv ≫ sigMap f ≫ (sigIso P').hom := by
    rw [sigIso_sq, Iso.inv_hom_id_assoc]
  rw [e, bS_comp, bS_comp]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp ((bS_sigMap_weak f hf).comp
    (SSetW.isWeakEquivalence_of_isIso _))

end Cat

variable (X : Cat.{u, u}) (W : MorphismProperty X)

/-- **(D3), input `hJ` of `star_of_graph`: `B 𝔖 wJ` is weak.** -/
theorem hJ_weak : SSetW.IsWeakEquivalence (bS (wJ X W)) :=
  bS_sigma_map_weak _ fun _ => bS_ΔJ_weak

end StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout
