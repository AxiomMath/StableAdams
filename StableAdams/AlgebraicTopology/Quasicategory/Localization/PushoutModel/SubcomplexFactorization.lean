module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.Subcomplex
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ComparisonFactorization
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JClassCoherentNerve
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ComponentsBijective
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `γ_N` factors through `S(𝔖 K_W, 𝔖 L')`

For `X : Cat.{u, u}`, `W` multiplicative, `L' = N W ∪ ⋃ J ⊆ K_W` (`LW`):

* `gammaN_inverts`: `γ_N : 𝔖 K_W ⥤ S(𝔖 N C, 𝔖 N W)` strictly inverts `𝔖 L'` in every degree
  category (letters of `N W`-simplices go to `ℓ` of marked letters; letters of `J`-simplices go
  to degeneracies of composites of `ℓ_0⟨w⟩^{±1}`, `chain_isIso`);
* `gbar = liftS γ_N : S(𝔖 K_W, 𝔖 L') ⥤ S(𝔖 N C, 𝔖 N W)` with **`ell_gbar : ℓ ⋙ gbar = γ_N`**;
* **`skIn_gbar : S(𝔖 kIn) ⋙ gbar = 𝟭`**;
* reductions: `gbar_weak_of_skIn`, **`gammaN_weak_of_skIn_ell`**,
  **`stdLocUniversality_of_skIn_ell`**.

Generic: `isIso_of_heq`, `map_heq_of_heq`, `weak_map_of_eq`, `dl`, `rigS_dl`, `codisc_isIso`,
`chain_isIso` (every letter of `𝔖 J` mapped through the nerve of a functor `𝒥 ⥤ S(C, U)` is an
isomorphism in its degree category).

Nothing uses the hammock or full-localization universal property.
-/

open CategoryTheory Limits Simplicial Opposite SimplicialCategory MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
  StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.SectionedFibrationClassification.QCat

section Generic

lemma isIso_of_heq {D : Type*} [Category D] {a b a' b' : D} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (h : HEq f f') (hf' : IsIso f') : IsIso f := by
  subst ha hb
  rw [eq_of_heq h]
  exact hf'

lemma map_heq_of_heq {D E : Type*} [Category D] [Category E] (F : D ⥤ E) {a b a' b' : D}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (h : HEq f f') :
    HEq (F.map f) (F.map f') := by
  subst ha hb
  rw [eq_of_heq h]

lemma weak_map_of_eq {O P : Type*} [EnrichedCategory SSet.{u} O] [EnrichedCategory SSet.{u} P]
    {F F' : EnrichedFunctor SSet.{u} O P} (h : F = F') (a b : O)
    (hw : SSetW.IsWeakEquivalence (F'.map a b)) : SSetW.IsWeakEquivalence (F.map a b) := by
  subst h
  exact hw

variable {K K' : SSet.{u}}

/-- A letter of `𝔖 K` as a morphism of the degree-`q` category of `RigS K`. -/
abbrev dl {q : ℕ} {x y : K _⦋0⦌} (e : @Quiver.Hom (Q K q) _ x y) :
    (toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk x)) : Deg (RigS K) q) ⟶
      toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk y)) := gen e

lemma rigS_dl (g : K' ⟶ K) {q : ℕ} {x y : K' _⦋0⦌} (e : @Quiver.Hom (Q K' q) _ x y) :
    (degFun (rigS g) q).map (dl e) = dl (pushE g e) := (rigData g).lev_gen q e

/-- The letter of a pushed simplex is the push of the letter. -/
lemma dl_push_heq (g : K' ⟶ K) {q n : ℕ} (σ : K' _⦋n⦌) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) :
    HEq (dl (⟨⟨n, g.app _ σ, a, b, p⟩, rfl, rfl⟩ :
        @Quiver.Hom (Q K q) _ (vtx K (g.app _ σ) a) (vtx K (g.app _ σ) b)))
      ((degFun (rigS g) q).map (dl (⟨⟨n, σ, a, b, p⟩, rfl, rfl⟩ :
        @Quiver.Hom (Q K' q) _ (vtx K' σ a) (vtx K' σ b)))) := by
  rw [rigS_dl]
  exact gen_heq (vtx_push g σ a) (vtx_push g σ b) _ _ _

lemma codisc_isIso {a b : 𝒥.{u}} (f : a ⟶ b) : IsIso f :=
  ⟨⟨⟨⟩, rfl, rfl⟩⟩

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)

/-- An isomorphism of the ordinary category of `S(C, U)` is one of `C_0[U_0⁻¹]`. -/
lemma isIso_loc0 {a b : SCatM M} (g : a ⟶ b) (hg : IsIso g) :
    @IsIso (M.U 0).Localization _ ((M.U 0).Q.obj (toDeg 0 (show C from a)))
      ((M.U 0).Q.obj (toDeg 0 (show C from b))) g :=
  ⟨⟨@inv (SCatM M) _ a b g hg, @IsIso.hom_inv_id (SCatM M) _ a b g hg,
    @IsIso.inv_hom_id (SCatM M) _ a b g hg⟩⟩

/-- The degree-`q` degeneracy of an isomorphism of `S(C, U)` is an isomorphism of `S(C, U)_q`. -/
lemma isIso_eHom {a b : SCatM M} (g : a ⟶ b) (hg : IsIso g) (q : ℕ) (Y : SSet.{u})
    (z : Y.obj (op ⦋q⦌)) :
    IsIso (show (toDeg q a : Deg (SCatM M) q) ⟶ toDeg q b from
      ((CartesianMonoidalCategory.toUnit Y ≫ eHomEquiv SSet.{u} g).app (op ⦋q⦌) z)) := by
  have := isIso_loc0 M g hg
  have h1 : IsIso ((Lop M (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0)).map
      (X := (M.U 0).Q.obj (toDeg 0 (show C from a)))
      (Y := (M.U 0).Q.obj (toDeg 0 (show C from b))) g) := Functor.map_isIso _ _
  have h2 := @isIso_degS C _ _ M q a b _ h1
  have e : (CartesianMonoidalCategory.toUnit Y ≫ eHomEquiv SSet.{u} g).app (op ⦋q⦌) z =
      (Lop M (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0)).map
        (X := (M.U 0).Q.obj (toDeg 0 (show C from a)))
        (Y := (M.U 0).Q.obj (toDeg 0 (show C from b))) g := by
    rw [eHomEquiv_eq, homEquiv'_SCM]
    rfl
  rw [e]
  exact h2

lemma degFun_comp_map {A B D : Type u} [Category.{u} A] [SimplicialCategory A] [Category.{u} B]
    [SimplicialCategory B] [Category.{u} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{u} A B) (G : EnrichedFunctor SSet.{u} B D) (q : ℕ)
    {x y : Deg A q} (f : x ⟶ y) :
    (degFun (F.comp SSet.{u} G) q).map f = (degFun G q).map ((degFun F q).map f) := rfl

/-- **Letters of `𝔖 J` through the nerve of a functor `𝒥 ⥤ S(C, U)` are isomorphisms** in their
degree categories. -/
theorem chain_isIso (F : 𝒥.{u} ⥤ SCatM M) {n : ℕ} (σ : J.{u} _⦋n⦌) (α β : T.{u} n) (q : ℕ)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) α β).obj (op ⦋q⦌)) :
    IsIso (show (toDeg q (((jNerve F ≫ MappingComplexComponents.nerveToCoherent (SCatM M)).app (op ⦋n⦌) σ).obj α) :
        Deg (SCatM M) q) ⟶
        toDeg q (((jNerve F ≫ MappingComplexComponents.nerveToCoherent (SCatM M)).app (op ⦋n⦌) σ).obj β) from
      ((((jNerve F ≫ MappingComplexComponents.nerveToCoherent (SCatM M)).app (op ⦋n⦌) σ).map α β).app
        (op ⦋q⦌) p)) := by
  by_cases h : α.as ≤ β.as
  · have hF : ∀ {a b : 𝒥.{u}} (f : a ⟶ b), IsIso (F.map f) := fun f => by
      have := codisc_isIso f
      infer_instance
    have hg : IsIso ((MappingComplexComponents.uliftChain ((F.mapComposableArrows n).obj σ)).map (homOfLE h)) :=
      hF _
    change IsIso (show (toDeg q _ : Deg (SCatM M) q) ⟶ toDeg q _ from
      (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain ((F.mapComposableArrows n).obj σ)) α β).app
        (op ⦋q⦌) p)
    rw [MappingComplexComponents.chainMap_of_le _ h]
    exact isIso_eHom M _ hg q _ p
  · exact (MappingComplexComponents.thickening_hom_empty h _ p).elim

end Generic

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-- On `𝔖 N C`, `γ_N` is `ℓ`. -/
theorem rig_kIn_gammaN : (rigS (kIn X W)).comp SSet.{u} (gammaN X W) = lFun (markN X W) := by
  apply eqS_of_eta
  rw [eta_hcF_rigS, gammaN, gammaM, AdjunctDwyerKanEquivalence.eta_hcF_extS, kappaM, kIn_descKW]
  rfl

/-- On each `𝔖 J`, `γ_N` is the adjunct of the strict inverse. -/
theorem rig_jIn_gammaN (w : WIdx X W) : (rigS (jIn w)).comp SSet.{u} (gammaN X W) =
    AdjunctDwyerKanEquivalence.extS (jM (markN X W) (fun w => markN_eW w) w) := by
  apply eqS_of_eta
  rw [eta_hcF_rigS, gammaN, gammaM, AdjunctDwyerKanEquivalence.eta_hcF_extS, kappaM, jIn_descKW,
    AdjunctDwyerKanEquivalence.eta_hcF_extS]

/-- **Every letter of a simplex of `L'` is inverted by `γ_N`.** -/
theorem gammaN_letter_isIso {q : ℕ} {x y : (KW X W) _⦋0⦌}
    (e : @Quiver.Hom (Q (KW X W) q) _ x y) (he : e.1.σ ∈ (LW X W).obj _) :
    IsIso ((degFun (gammaN X W) q).map (dl e)) := by
  obtain ⟨⟨n, σ, a, b, p⟩, h1, h2⟩ := e
  subst h1 h2
  change σ ∈ (LW X W).obj (op ⦋n⦌) at he
  rcases he with ⟨x0, hx0⟩ | ⟨w, y0, hy0⟩
  · subst hx0
    refine isIso_of_heq (congrArg _ (congrArg _ (congrArg Rig.mk (vtx_push _ _ a))))
      (congrArg _ (congrArg _ (congrArg Rig.mk (vtx_push _ _ b))))
      (map_heq_of_heq (degFun (gammaN X W) q) (congrArg _ (congrArg Rig.mk (vtx_push _ _ a)))
        (congrArg _ (congrArg Rig.mk (vtx_push _ _ b))) (dl_push_heq (kIn X W) _ a b p)) ?_
    have key : IsIso ((degFun ((rigS (kIn X W)).comp SSet.{u} (gammaN X W)) q).map
        (dl (⟨⟨n, (iW X W).app _ x0, a, b, p⟩, rfl, rfl⟩ :
          @Quiver.Hom (Q _ q) _ (vtx _ ((iW X W).app _ x0) a) (vtx _ ((iW X W).app _ x0) b)))) := by
      rw [rig_kIn_gammaN]
      exact lFun_inverts (markN X W) q _ (markLq_gen (i := iW X W) (q := q) x0 a b p ⟨rfl, rfl⟩)
    exact key
  · subst hy0
    refine isIso_of_heq (congrArg _ (congrArg _ (congrArg Rig.mk (vtx_push _ _ a))))
      (congrArg _ (congrArg _ (congrArg Rig.mk (vtx_push _ _ b))))
      (map_heq_of_heq (degFun (gammaN X W) q) (congrArg _ (congrArg Rig.mk (vtx_push _ _ a)))
        (congrArg _ (congrArg Rig.mk (vtx_push _ _ b))) (dl_push_heq (jIn w) _ a b p)) ?_
    have key : IsIso ((degFun ((rigS (jIn w)).comp SSet.{u} (gammaN X W)) q).map
        (dl (⟨⟨n, y0, a, b, p⟩, rfl, rfl⟩ : @Quiver.Hom (Q J.{u} q) _ (vtx _ y0 a) (vtx _ y0 b)))) := by
      rw [rig_jIn_gammaN]
      refine isIso_of_heq (D := Deg (SCatM (markN X W)) q)
        (extObj_vtx (jM (markN X W) (fun w => markN_eW w) w) y0 a)
        (extObj_vtx (jM (markN X W) (fun w => markN_eW w) w) y0 b)
        (fmap_heq_of_eq (iota_comp_ext (jM (markN X W) (fun w => markN_eW w) w) y0) a b
          (m := op ⦋q⦌) p) ?_
      exact chain_isIso (markN X W) _ y0 a b q p
    exact key

lemma rz_isIso {q : ℕ} (l : List (NB (KW X W) q)) :
    ∀ (x y : (KW X W) _⦋0⦌) (hc : Chn x y l), (∀ b ∈ l, InL (iL X W) b) →
    IsIso ((degFun (gammaN X W) q).map
      (show (toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk x)) : Deg (RigS (KW X W)) q) ⟶
        toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk y)) from rz l x y hc)) := by
  induction l with
  | nil =>
    intro x y hc _
    subst hc
    change IsIso ((degFun (gammaN X W) q).map (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  | cons b l ih =>
    intro x y hc hb
    change IsIso ((degFun (gammaN X W) q).map
      (dl (⟨b.lt, hc.1, rfl⟩ : @Quiver.Hom (Q (KW X W) q) _ x b.tgt) ≫
        (show (toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk b.tgt)) : Deg (RigS (KW X W)) q) ⟶
          toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk y)) from rz l b.tgt y hc.2)))
    rw [CategoryTheory.Functor.map_comp]
    have h1 := gammaN_letter_isIso X W (⟨b.lt, hc.1, rfl⟩ : @Quiver.Hom (Q (KW X W) q) _ x b.tgt)
      (by
        obtain ⟨τ', hτ'⟩ := hb b List.mem_cons_self
        change b.τ ∈ (LW X W).obj _
        rw [← hτ']
        exact τ'.2)
    have h2 := ih b.tgt y hc.2 (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb'))
    exact IsIso.comp_isIso

/-- **`γ_N` strictly inverts `𝔖 L'` in every degree.** -/
theorem gammaN_inverts : InvertsDeg (markK X W) (gammaN X W) := by
  intro q x y f hf
  obtain ⟨⟨l, hn, hc⟩, rfl⟩ := (nfEquiv q (dv x) (dv y)).surjective f
  have hl : nfl (rz l (dv x) (dv y) hc) = l := nfF_rz _ _ _ _ hn
  have hb : ∀ b ∈ l, InL (iL X W) b := by
    intro b hb
    have hf' : ∀ b ∈ nfl (rz l (dv x) (dv y) hc), InL (iL X W) b := hf
    rw [hl] at hf'
    exact hf' b hb
  exact rz_isIso X W l (dv x) (dv y) hc hb

/-- **`gbar : S(𝔖 K_W, 𝔖 L') ⥤ S(𝔖 N C, 𝔖 N W)`**, the strict lift of `γ_N`. -/
def gbar : EnrichedFunctor SSet.{u} (SCatM (markK X W)) (SCatM (markN X W)) :=
  liftS (gammaN X W) (gammaN_inverts X W)

/-- **`γ_N = ℓ ⋙ gbar`.** -/
theorem ell_gbar : (lFun (markK X W)).comp SSet.{u} (gbar X W) = gammaN X W :=
  restrict_liftS _ _

lemma comp_assoc' {A B C' D : Type*} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    [EnrichedCategory SSet.{u} C'] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} A B) (G : EnrichedFunctor SSet.{u} B C')
    (H : EnrichedFunctor SSet.{u} C' D) :
    (F.comp SSet.{u} G).comp SSet.{u} H = F.comp SSet.{u} (G.comp SSet.{u} H) := rfl

/-- **`S(𝔖 kIn) ⋙ gbar = 𝟭`.** -/
theorem skIn_gbar :
    (skIn X W).comp SSet.{u} (gbar X W) = EnrichedFunctor.id SSet.{u} (SCatM (markN X W)) := by
  apply restrictS_injective
  change ((lFun (markN X W)).comp SSet.{u} (skIn X W)).comp SSet.{u} (gbar X W) =
    (lFun (markN X W)).comp SSet.{u} (EnrichedFunctor.id SSet.{u} _)
  rw [skIn, SMap_l, comp_assoc', ell_gbar, rig_kIn_gammaN]
  rfl

lemma skIn_obj_surj : Function.Surjective (skIn X W).obj := by
  intro a
  obtain ⟨v, rfl⟩ : ∃ v, a = ForgetEnrichment.of SSet.{u} (Rig.mk v) :=
    ⟨(ForgetEnrichment.to SSet.{u} a).as, rfl⟩
  rcases kw_cases v with ⟨x, rfl⟩ | ⟨w, y, rfl⟩
  · exact ⟨ForgetEnrichment.of SSet.{u} (Rig.mk x), rfl⟩
  · obtain ⟨a, ha⟩ := kw_vertex (W := W) ((jIn w).app _ y)
    rw [ha]
    exact ⟨ForgetEnrichment.of SSet.{u} (Rig.mk (ComposableArrows.mk₀ a)), rfl⟩

/-- **(2a) ⇒ `gbar` homwise weak** (two-out-of-three with `skIn ⋙ gbar = 𝟭`). -/
theorem gbar_weak_of_skIn
    (h2a : ∀ a b : SCatM (markN X W), SSetW.IsWeakEquivalence ((skIn X W).map a b))
    (a b : SCatM (markK X W)) : SSetW.IsWeakEquivalence ((gbar X W).map a b) := by
  obtain ⟨a', rfl⟩ := skIn_obj_surj X W a
  obtain ⟨b', rfl⟩ := skIn_obj_surj X W b
  have hc : SSetW.IsWeakEquivalence (((skIn X W).comp SSet.{u} (gbar X W)).map a' b') :=
    weak_map_of_eq (skIn_gbar X W) a' b' (SSetW.isWeakEquivalence_of_isIso (𝟙 _))
  exact SSetW.IsWeakEquivalence.of_comp_right (h2a a' b') hc

/-- **(2a) and (2b) ⇒ `γ_N` homwise weak.** -/
theorem gammaN_weak_of_skIn_ell
    (h2a : ∀ a b : SCatM (markN X W), SSetW.IsWeakEquivalence ((skIn X W).map a b))
    (h2b : ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((lFun (markK X W)).map a b))
    (a b : RigS (KW X W)) : SSetW.IsWeakEquivalence ((gammaN X W).map a b) := by
  rw [← ell_gbar]
  exact (h2b a b).comp (gbar_weak_of_skIn X W h2a _ _)

/-- **`StdLocUniversality` from (2a) and (2b).** -/
theorem stdLocUniversality_of_skIn_ell
    (h2a : ∀ a b : SCatM (markN X W), SSetW.IsWeakEquivalence ((skIn X W).map a b))
    (h2b : ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((lFun (markK X W)).map a b)) :
    HammockUniversalProperty.StdLocUniversality X W :=
  stdLocUniversality_of_gammaN_weak X W (gammaN_weak_of_skIn_ell X W h2a h2b)

end StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex
