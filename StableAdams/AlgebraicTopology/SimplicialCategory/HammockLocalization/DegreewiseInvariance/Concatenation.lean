module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.EndpointFamily
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.GrothendieckTransfer
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The inductive step of degreewise hammock invariance

For nonempty words `s`, `t`, if the
diagonal fixed-word maps of `s` and of `t` are weak at all endpoints, so is that of the
concatenation `st` (`step_PP`, `step_MM`, `step_PM`, `step_MP` in the four sign cases of the last
sign of `s` and the first sign of `t`; assembled in `step`).

Proof: the exact Grothendieck decompositions `Z_{st}(x, y) ≅ Gr`
(`HammockTwoSidedGrothendieck.HamGr.hammock_word_splitting_*`), compatible with the simplex operators and with the
relative functor (`SkeletalCoendPresentation.HamGrRel.hammock_word_splitting_rel_*`), identify the fixed-word map
with the two-sided Grothendieck map over the marked simplicial categories `U → V`
(reindexed along `eW`), whose diagonal is weak by the two-sided invariance theorem
(`TwoSidedGrothendieckInvariance.FixedObj.simplicial_two_sided_grothendieck_invariance`, via `transfer`); its fibrewise
hypotheses are the induction hypotheses, with products (`weak_diag_prod`) and a terminal factor in
the mixed cases.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamEnd StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.HamGr StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamRel StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.HamGrRel
  StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.TwoSided StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.TwoSided
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.TwoSidedBar StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-! ### Generic tools -/

lemma conj_sq {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']
    (S : A ⥤ B) (T : B ⥤ A) (S' : A' ⥤ B') (T' : B' ⥤ A') (h2 : T ⋙ S = 𝟭 B)
    (h1' : S' ⋙ T' = 𝟭 A') (H : A ⥤ A') (G : B ⥤ B') (hrel : S ⋙ G = H ⋙ S') :
    T ⋙ H = G ⋙ T' :=
  calc T ⋙ H = T ⋙ H ⋙ (S' ⋙ T') := by rw [h1']; rfl
    _ = T ⋙ (H ⋙ S') ⋙ T' := rfl
    _ = T ⋙ (S ⋙ G) ⋙ T' := by rw [hrel]
    _ = (T ⋙ S) ⋙ G ⋙ T' := rfl
    _ = G ⋙ T' := by rw [h2]; rfl

lemma isIso_nerveMap_of_inv {A B : Type u} [Category.{u} A] [Category.{u} B] (T : B ⥤ A)
    (S : A ⥤ B) (h1 : S ⋙ T = 𝟭 A) (h2 : T ⋙ S = 𝟭 B) : IsIso (nerveMap T) := by
  refine ⟨nerveMap S, ?_, ?_⟩
  · change nerveMap (T ⋙ S) = _
    rw [h2]; rfl
  · change nerveMap (S ⋙ T) = _
    rw [h1]; rfl

/-- The `TSData.Hom` of `grMap` for natural actions. -/
def grHom {W₁ W₂ : Type u} [SmallCategory W₁] [SmallCategory W₂]
    {F₁ : W₁ᵒᵖ ⥤ Cat.{u, u}} {G₁ : W₁ ⥤ Cat.{u, u}} {F₂ : W₂ᵒᵖ ⥤ Cat.{u, u}} {G₂ : W₂ ⥤ Cat.{u, u}}
    (Φ : W₁ ⥤ W₂) (α : ∀ w : W₁, F₁.obj (op w) ⥤ F₂.obj (op (Φ.obj w)))
    (hα : ∀ {w w' : W₁} (u : w ⟶ w'),
      (F₁.map u.op).toFunctor ⋙ α w = α w' ⋙ (F₂.map (Φ.map u).op).toFunctor)
    (β : ∀ w : W₁, G₁.obj w ⥤ G₂.obj (Φ.obj w))
    (hβ : ∀ {w w' : W₁} (u : w ⟶ w'),
      (G₁.map u).toFunctor ⋙ β w' = β w ⋙ (G₂.map (Φ.map u)).toFunctor) :
    TSData.Hom ⟨W₁, F₁, G₁⟩ ⟨W₂, F₂, G₂⟩ :=
  ⟨Φ, { app := fun w => (α w.unop).toCatHom, naturality := fun _ _ u => Cat.Hom.ext (hα u.unop) },
    { app := fun w => (β w).toCatHom, naturality := fun _ _ u => Cat.Hom.ext (hβ u) }⟩

/-! ### Case `(+, +)` -/

section Cases

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]
  {D : Type u} [Category.{u} D] [SimplicialCategory D]
  {M : DegMarking C} {M' : DegMarking D} (F : RelSF M M') (hbij : Function.Bijective F.obj)
  (hUV : ∀ a b : C, SSetW.IsWeakEquivalence ((markedSFun F).app a b))
  (s t : SWord) (hs : 0 < s.n) (ht : 0 < t.n) (x y : C)

section PP

variable (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = true)

/-- The level functor `𝒬(F_k, G_k) ⥤ Z_{st}(C_k, U_k; x, y)`. -/
def KPP {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) (k : SimplexCategoryᵒᵖ) :
    Obj (((qcontraFam N t ht hlt y).toF ob).F k) (((pcovFam N s hs hls x).toG ob).G k) ⥤
      Ham (N.U k.unop.len) (cat s t) (toDeg k.unop.len x) (toDeg k.unop.len y) :=
  qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k) (𝟙 _) (𝟙 _) ⋙
    fromGrPP (N.U k.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (N.U k.unop.len) s t _ _

variable {s t hs ht} in
lemma KPP_nat {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    qMap (trF (mSCat N ob) θ) (((qcontraFam N t ht hlt y).toF ob).φ θ)
        (((pcovFam N s hs hls x).toG ob).ψ θ) ⋙ KPP s t hs ht hls hlt N ob x y k' =
      KPP s t hs ht hls hlt N ob x y k ⋙ ((degHam N (cat s t) x y).map θ).toFunctor := by
  have hstar := qMap_comp_eq ((family (mSCat N ob) ((qcontraFam N t ht hlt y).toF ob)
      ((pcovFam N s hs hls x).toG ob)).map θ) (reidx (eW N ob k') _ _) (reidx (eW N ob k) _ _)
    (grHom (wMap (opF θ.unop) (N.compat θ.unop))
      (fun w => hamMap (opF θ.unop) (N.compat θ.unop) t w.obj (toDeg _ y))
      (fun u => contraFFun_hamMap (opF θ.unop) (N.compat θ.unop) ht hlt u.hom)
      (fun w => hamMap (opF θ.unop) (N.compat θ.unop) s (toDeg _ x) w.obj)
      (fun u => covLFun_hamMap (opF θ.unop) (N.compat θ.unop) hs hls u.hom)) rfl
  have hsq := conj_sq _ _ _ _
    (hammock_word_splitting_PP (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
    (hammock_word_splitting_PP (N.U k'.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).1
    _ _ (hammock_word_splitting_rel_PP (opF θ.unop) (N.compat θ.unop) s t (toDeg _ x) (toDeg _ y)
      hs ht hls hlt)
  change (qMap (trF (mSCat N ob) θ) (((qcontraFam N t ht hlt y).toF ob).φ θ)
      (((pcovFam N s hs hls x).toG ob).ψ θ) ⋙
      qMap (F := (eW N ob k').op ⋙ _) (G := eW N ob k' ⋙ _) (eW N ob k') (𝟙 _) (𝟙 _)) ⋙
      (fromGrPP (N.U k'.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (N.U k'.unop.len) s t _ _) = _
  erw [hstar]
  exact congrArg (fun G => qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k)
    (𝟙 _) (𝟙 _) ⋙ G) hsq.symm

/-- The comparison `N 𝒬(F_k, G_k) ⟶ N Z_{st}(C_k, U_k; x, y)`. -/
noncomputable def kappaPP {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) :=
  kappa (degHam N (cat s t) x y) (KPP s t hs ht hls hlt N ob x y) (KPP_nat hls hlt N ob x y)

lemma isIso_kappaPP {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E)
    {O : Type u} (ob : O → E) (hob : Function.Bijective ob) (x y : E) (k : SimplexCategoryᵒᵖ) :
    IsIso ((kappaPP s t hs ht hls hlt N ob x y).app k) := by
  have h1 := isIso_nerveMap_qMap_reidx (eW N ob k) ((qcontraFam N t ht hlt y).Γ k)
    ((pcovFam N s hs hls x).Γ k) (eW_bijective N ob hob k)
  have h2 := isIso_nerveMap_of_inv _ _
    (hammock_word_splitting_PP (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).1
    (hammock_word_splitting_PP (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
  change IsIso (nerveMap (qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k)
    (𝟙 _) (𝟙 _)) ≫ nerveMap (fromGrPP (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt ⋙
      glueF (N.U k.unop.len) s t _ _))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

include hls hlt in
lemma KPP_rel (k : SimplexCategoryᵒᵖ) :
    qMap (levFun (markedSFun F) k) ((qcontraMap F t ht hlt y).toFMap.m k)
        ((pcovMap F s hs hls x).toGMap.m k) ⋙ KPP s t hs ht hls hlt M' F.obj (F.obj x) (F.obj y) k =
      KPP s t hs ht hls hlt M id x y k ⋙ relMap (M'.U k.unop.len) (degF F k.unop.len)
        (degF_rel F _) (cat s t) (toDeg _ x) (toDeg _ y) := by
  have hstar := qMap_comp_eq ((familyHom (markedSFun F) (qcontraMap F t ht hlt y).toFMap
      (pcovMap F s hs hls x).toGMap).app k) (reidx (eW M' F.obj k) _ _) (reidx (eW M id k) _ _)
    (grHom (wF F k)
      (fun w => hamMap (degF F k.unop.len) (degF_rel F _) t w.obj (toDeg _ y))
      (fun u => contraFFun_hamMap (degF F k.unop.len) (degF_rel F _) ht hlt u.hom)
      (fun w => hamMap (degF F k.unop.len) (degF_rel F _) s (toDeg _ x) w.obj)
      (fun u => covLFun_hamMap (degF F k.unop.len) (degF_rel F _) hs hls u.hom)) rfl
  have hsq := conj_sq _ _ _ _
    (hammock_word_splitting_PP (M.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
    (hammock_word_splitting_PP (M'.U k.unop.len) s t hs ht (toDeg _ (F.obj x)) (toDeg _ (F.obj y))
      hls hlt).1
    _ _ (hammock_word_splitting_rel_PP (degF F k.unop.len) (degF_rel F _) s t (toDeg _ x)
      (toDeg _ y) hs ht hls hlt)
  change (qMap (levFun (markedSFun F) k) ((qcontraMap F t ht hlt y).toFMap.m k)
      ((pcovMap F s hs hls x).toGMap.m k) ⋙
      qMap (F := (eW M' F.obj k).op ⋙ _) (G := eW M' F.obj k ⋙ _) (eW M' F.obj k) (𝟙 _) (𝟙 _)) ⋙
      (fromGrPP (M'.U k.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (M'.U k.unop.len) s t _ _) = _
  erw [hstar]
  exact congrArg (fun G => qMap (F := (eW M id k).op ⋙ _) (G := eW M id k ⋙ _) (eW M id k)
    (𝟙 _) (𝟙 _) ⋙ G) hsq.symm

include hbij hUV hls hlt in
/-- **Inductive step, case `(+, +)`.** -/
theorem step_PP
    (IHs : ∀ z, SSetW.IsWeakEquivalence (diag.map (degAMap F s x z)))
    (IHt : ∀ z, SSetW.IsWeakEquivalence (diag.map (degAMap F t z y))) :
    SSetW.IsWeakEquivalence (diag.map (degAMap F (cat s t) x y)) :=
  transfer (markedSFun F) (qcontraMap F t ht hlt y).toFMap (pcovMap F s hs hls x).toGMap
    (degAMap F (cat s t) x y) (kappaPP s t hs ht hls hlt M id x y)
    (kappaPP s t hs ht hls hlt M' F.obj (F.obj x) (F.obj y))
    (isIso_kappaPP s t hs ht hls hlt M id Function.bijective_id x y)
    (isIso_kappaPP s t hs ht hls hlt M' F.obj hbij _ _)
    (NatTrans.ext (funext fun k => (congrArg nerveMap (KPP_rel F s t hs ht x y hls hlt k)).symm))
    hUV IHt IHs

end PP

/-! ### Fibrewise hypotheses in the mixed cases -/

/-- The entrywise map of the degreewise hammock categories, a map of `Cat`-valued simplicial
objects. -/
noncomputable def degHamMap (w : SWord) (x y : C) :
    degHam M w x y ⟶ degHam M' w (F.obj x) (F.obj y) where
  app q := (relMap (M'.U q.unop.len) (degF F q.unop.len) (degF_rel F _) w (toDeg _ x)
    (toDeg _ y)).toCatHom
  naturality {q q'} θ := by
    have h := relMap_congr (M'.U q'.unop.len) (opF_degF F θ.unop)
      (fun _ _ f h => degF_rel F _ _ (M.compat θ.unop f h))
      (fun _ _ f h => M'.compat θ.unop _ (degF_rel F _ f h)) w (toDeg q.unop.len x)
      (toDeg q.unop.len y)
    exact congrArg Functor.toCatHom (eq_of_heq h)

lemma weak_pq_G (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = false) (z : C)
    (h1 : SSetW.IsWeakEquivalence (diag.map (degAMap F s x z)))
    (h2 : SSetW.IsWeakEquivalence (diag.map (degAMap F t z y))) :
    SSetW.IsWeakEquivalence (diag.map (NGmap (pqcovMap F s t hs ht x y hls hlt).toGMap z)) :=
  weak_diag_prod (degHamMap F s x z) (degHamMap F t z y) h1 h2

lemma weak_pq_F (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = true) (z : C)
    (h1 : SSetW.IsWeakEquivalence (diag.map (degAMap F s x z)))
    (h2 : SSetW.IsWeakEquivalence (diag.map (degAMap F t z y))) :
    SSetW.IsWeakEquivalence (diag.map (NFmap (pqcontraMap F s t hs ht x y hls hlt).toFMap z)) :=
  weak_diag_prod (degHamMap F s x z) (degHamMap F t z y) h1 h2

lemma weak_pt_F (z : C) :
    SSetW.IsWeakEquivalence (diag.map (NFmap (ptContraMap F).toFMap z)) := by
  have : diag.map (NFmap (ptContraMap F).toFMap z) = 𝟙 _ := rfl
  rw [this]
  exact SSetW.isWeakEquivalence_id _

lemma weak_pt_G (z : C) :
    SSetW.IsWeakEquivalence (diag.map (NGmap (ptCovMap F).toGMap z)) := by
  have : diag.map (NGmap (ptCovMap F).toGMap z) = 𝟙 _ := rfl
  rw [this]
  exact SSetW.isWeakEquivalence_id _

section MM

variable (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = false)

/-- The level functor `𝒬(F_k, G_k) ⥤ Z_{st}(C_k, U_k; x, y)`. -/
def KMM {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) (k : SimplexCategoryᵒᵖ) :
    Obj (((pcontraFam N s hs hls x).toF ob).F k) (((qcovFam N t ht hlt y).toG ob).G k) ⥤
      Ham (N.U k.unop.len) (cat s t) (toDeg k.unop.len x) (toDeg k.unop.len y) :=
  qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k) (𝟙 _) (𝟙 _) ⋙
    fromGrMM (N.U k.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (N.U k.unop.len) s t _ _

variable {s t hs ht} in
lemma KMM_nat {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    qMap (trF (mSCat N ob) θ) (((pcontraFam N s hs hls x).toF ob).φ θ)
        (((qcovFam N t ht hlt y).toG ob).ψ θ) ⋙ KMM s t hs ht hls hlt N ob x y k' =
      KMM s t hs ht hls hlt N ob x y k ⋙ ((degHam N (cat s t) x y).map θ).toFunctor := by
  have hstar := qMap_comp_eq ((family (mSCat N ob) ((pcontraFam N s hs hls x).toF ob)
      ((qcovFam N t ht hlt y).toG ob)).map θ) (reidx (eW N ob k') _ _) (reidx (eW N ob k) _ _)
    (grHom (wMap (opF θ.unop) (N.compat θ.unop))
      (fun w => hamMap (opF θ.unop) (N.compat θ.unop) s (toDeg _ x) w.obj)
      (fun u => contraLFun_hamMap (opF θ.unop) (N.compat θ.unop) hs hls u.hom u.property)
      (fun w => hamMap (opF θ.unop) (N.compat θ.unop) t w.obj (toDeg _ y))
      (fun u => covFFun_hamMap (opF θ.unop) (N.compat θ.unop) ht hlt u.hom u.property)) rfl
  have hsq := conj_sq _ _ _ _
    (hammock_word_splitting_MM (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
    (hammock_word_splitting_MM (N.U k'.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).1
    _ _ (hammock_word_splitting_rel_MM (opF θ.unop) (N.compat θ.unop) s t (toDeg _ x) (toDeg _ y)
      hs ht hls hlt)
  change (qMap (trF (mSCat N ob) θ) (((pcontraFam N s hs hls x).toF ob).φ θ)
      (((qcovFam N t ht hlt y).toG ob).ψ θ) ⋙
      qMap (F := (eW N ob k').op ⋙ _) (G := eW N ob k' ⋙ _) (eW N ob k') (𝟙 _) (𝟙 _)) ⋙
      (fromGrMM (N.U k'.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (N.U k'.unop.len) s t _ _) = _
  erw [hstar]
  exact congrArg (fun G => qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k)
    (𝟙 _) (𝟙 _) ⋙ G) hsq.symm

/-- The comparison `N 𝒬(F_k, G_k) ⟶ N Z_{st}(C_k, U_k; x, y)`. -/
noncomputable def kappaMM {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) :=
  kappa (degHam N (cat s t) x y) (KMM s t hs ht hls hlt N ob x y) (KMM_nat hls hlt N ob x y)

lemma isIso_kappaMM {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E)
    {O : Type u} (ob : O → E) (hob : Function.Bijective ob) (x y : E) (k : SimplexCategoryᵒᵖ) :
    IsIso ((kappaMM s t hs ht hls hlt N ob x y).app k) := by
  have h1 := isIso_nerveMap_qMap_reidx (eW N ob k) ((pcontraFam N s hs hls x).Γ k)
    ((qcovFam N t ht hlt y).Γ k) (eW_bijective N ob hob k)
  have h2 := isIso_nerveMap_of_inv _ _
    (hammock_word_splitting_MM (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).1
    (hammock_word_splitting_MM (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
  change IsIso (nerveMap (qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k)
    (𝟙 _) (𝟙 _)) ≫ nerveMap (fromGrMM (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt ⋙
      glueF (N.U k.unop.len) s t _ _))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

include hls hlt in
lemma KMM_rel (k : SimplexCategoryᵒᵖ) :
    qMap (levFun (markedSFun F) k) ((pcontraMap F s hs hls x).toFMap.m k)
        ((qcovMap F t ht hlt y).toGMap.m k) ⋙ KMM s t hs ht hls hlt M' F.obj (F.obj x) (F.obj y) k =
      KMM s t hs ht hls hlt M id x y k ⋙ relMap (M'.U k.unop.len) (degF F k.unop.len)
        (degF_rel F _) (cat s t) (toDeg _ x) (toDeg _ y) := by
  have hstar := qMap_comp_eq ((familyHom (markedSFun F) (pcontraMap F s hs hls x).toFMap
      (qcovMap F t ht hlt y).toGMap).app k) (reidx (eW M' F.obj k) _ _) (reidx (eW M id k) _ _)
    (grHom (wF F k)
      (fun w => hamMap (degF F k.unop.len) (degF_rel F _) s (toDeg _ x) w.obj)
      (fun u => contraLFun_hamMap (degF F k.unop.len) (degF_rel F _) hs hls u.hom u.property)
      (fun w => hamMap (degF F k.unop.len) (degF_rel F _) t w.obj (toDeg _ y))
      (fun u => covFFun_hamMap (degF F k.unop.len) (degF_rel F _) ht hlt u.hom u.property)) rfl
  have hsq := conj_sq _ _ _ _
    (hammock_word_splitting_MM (M.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
    (hammock_word_splitting_MM (M'.U k.unop.len) s t hs ht (toDeg _ (F.obj x)) (toDeg _ (F.obj y))
      hls hlt).1
    _ _ (hammock_word_splitting_rel_MM (degF F k.unop.len) (degF_rel F _) s t (toDeg _ x)
      (toDeg _ y) hs ht hls hlt)
  change (qMap (levFun (markedSFun F) k) ((pcontraMap F s hs hls x).toFMap.m k)
      ((qcovMap F t ht hlt y).toGMap.m k) ⋙
      qMap (F := (eW M' F.obj k).op ⋙ _) (G := eW M' F.obj k ⋙ _) (eW M' F.obj k) (𝟙 _) (𝟙 _)) ⋙
      (fromGrMM (M'.U k.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (M'.U k.unop.len) s t _ _) = _
  erw [hstar]
  exact congrArg (fun G => qMap (F := (eW M id k).op ⋙ _) (G := eW M id k ⋙ _) (eW M id k)
    (𝟙 _) (𝟙 _) ⋙ G) hsq.symm

include hbij hUV hls hlt in
/-- **Inductive step, case MM.** -/
theorem step_MM
    (IHs : ∀ z, SSetW.IsWeakEquivalence (diag.map (degAMap F s x z)))
    (IHt : ∀ z, SSetW.IsWeakEquivalence (diag.map (degAMap F t z y))) :
    SSetW.IsWeakEquivalence (diag.map (degAMap F (cat s t) x y)) :=
  transfer (markedSFun F) (pcontraMap F s hs hls x).toFMap (qcovMap F t ht hlt y).toGMap
    (degAMap F (cat s t) x y) (kappaMM s t hs ht hls hlt M id x y)
    (kappaMM s t hs ht hls hlt M' F.obj (F.obj x) (F.obj y))
    (isIso_kappaMM s t hs ht hls hlt M id Function.bijective_id x y)
    (isIso_kappaMM s t hs ht hls hlt M' F.obj hbij _ _)
    (NatTrans.ext (funext fun k => (congrArg nerveMap (KMM_rel F s t hs ht x y hls hlt k)).symm))
    hUV IHs IHt

end MM

section PM

variable (hls : s.s (lp hs) = true) (hlt : t.s (fp ht) = false)

/-- The level functor `𝒬(F_k, G_k) ⥤ Z_{st}(C_k, U_k; x, y)`. -/
def KPM {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) (k : SimplexCategoryᵒᵖ) :
    Obj (((ptContraFam N).toF ob).F k) (((pqcovFam N s t hs ht x y hls hlt).toG ob).G k) ⥤
      Ham (N.U k.unop.len) (cat s t) (toDeg k.unop.len x) (toDeg k.unop.len y) :=
  qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k) (𝟙 _) (𝟙 _) ⋙
    fromGrPM (N.U k.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (N.U k.unop.len) s t _ _

variable {s t hs ht} in
lemma KPM_nat {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    qMap (trF (mSCat N ob) θ) (((ptContraFam N).toF ob).φ θ)
        (((pqcovFam N s t hs ht x y hls hlt).toG ob).ψ θ) ⋙ KPM s t hs ht hls hlt N ob x y k' =
      KPM s t hs ht hls hlt N ob x y k ⋙ ((degHam N (cat s t) x y).map θ).toFunctor := by
  have hstar := qMap_comp_eq ((family (mSCat N ob) ((ptContraFam N).toF ob)
      ((pqcovFam N s t hs ht x y hls hlt).toG ob)).map θ) (reidx (eW N ob k') _ _) (reidx (eW N ob k) _ _)
    (grHom (wMap (opF θ.unop) (N.compat θ.unop))
      (fun _ => ptF)
      (fun _ => rfl)
      ((pqcovFam N s t hs ht x y hls hlt).T θ)
      (fun u => (pqcovFam N s t hs ht x y hls hlt).hT θ u)) rfl
  have hsq := conj_sq _ _ _ _
    (hammock_word_splitting_PM (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
    (hammock_word_splitting_PM (N.U k'.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).1
    _ _ (hammock_word_splitting_rel_PM (opF θ.unop) (N.compat θ.unop) s t (toDeg _ x) (toDeg _ y)
      hs ht hls hlt)
  change (qMap (trF (mSCat N ob) θ) (((ptContraFam N).toF ob).φ θ)
      (((pqcovFam N s t hs ht x y hls hlt).toG ob).ψ θ) ⋙
      qMap (F := (eW N ob k').op ⋙ _) (G := eW N ob k' ⋙ _) (eW N ob k') (𝟙 _) (𝟙 _)) ⋙
      (fromGrPM (N.U k'.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (N.U k'.unop.len) s t _ _) = _
  erw [hstar]
  exact congrArg (fun G => qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k)
    (𝟙 _) (𝟙 _) ⋙ G) hsq.symm

/-- The comparison `N 𝒬(F_k, G_k) ⟶ N Z_{st}(C_k, U_k; x, y)`. -/
noncomputable def kappaPM {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) :=
  kappa (degHam N (cat s t) x y) (KPM s t hs ht hls hlt N ob x y) (KPM_nat hls hlt N ob x y)

lemma isIso_kappaPM {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E)
    {O : Type u} (ob : O → E) (hob : Function.Bijective ob) (x y : E) (k : SimplexCategoryᵒᵖ) :
    IsIso ((kappaPM s t hs ht hls hlt N ob x y).app k) := by
  have h1 := isIso_nerveMap_qMap_reidx (eW N ob k) ((ptContraFam N).Γ k)
    ((pqcovFam N s t hs ht x y hls hlt).Γ k) (eW_bijective N ob hob k)
  have h2 := isIso_nerveMap_of_inv _ _
    (hammock_word_splitting_PM (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).1
    (hammock_word_splitting_PM (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
  change IsIso (nerveMap (qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k)
    (𝟙 _) (𝟙 _)) ≫ nerveMap (fromGrPM (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt ⋙
      glueF (N.U k.unop.len) s t _ _))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

include hls hlt in
lemma KPM_rel (k : SimplexCategoryᵒᵖ) :
    qMap (levFun (markedSFun F) k) ((ptContraMap F).toFMap.m k)
        ((pqcovMap F s t hs ht x y hls hlt).toGMap.m k) ⋙ KPM s t hs ht hls hlt M' F.obj (F.obj x) (F.obj y) k =
      KPM s t hs ht hls hlt M id x y k ⋙ relMap (M'.U k.unop.len) (degF F k.unop.len)
        (degF_rel F _) (cat s t) (toDeg _ x) (toDeg _ y) := by
  have hstar := qMap_comp_eq ((familyHom (markedSFun F) (ptContraMap F).toFMap
      (pqcovMap F s t hs ht x y hls hlt).toGMap).app k) (reidx (eW M' F.obj k) _ _) (reidx (eW M id k) _ _)
    (grHom (wF F k)
      (fun _ => ptF)
      (fun _ => rfl)
      ((pqcovMap F s t hs ht x y hls hlt).μ k)
      (fun u => (pqcovMap F s t hs ht x y hls hlt).hμ k u)) rfl
  have hsq := conj_sq _ _ _ _
    (hammock_word_splitting_PM (M.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
    (hammock_word_splitting_PM (M'.U k.unop.len) s t hs ht (toDeg _ (F.obj x)) (toDeg _ (F.obj y))
      hls hlt).1
    _ _ (hammock_word_splitting_rel_PM (degF F k.unop.len) (degF_rel F _) s t (toDeg _ x)
      (toDeg _ y) hs ht hls hlt)
  change (qMap (levFun (markedSFun F) k) ((ptContraMap F).toFMap.m k)
      ((pqcovMap F s t hs ht x y hls hlt).toGMap.m k) ⋙
      qMap (F := (eW M' F.obj k).op ⋙ _) (G := eW M' F.obj k ⋙ _) (eW M' F.obj k) (𝟙 _) (𝟙 _)) ⋙
      (fromGrPM (M'.U k.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (M'.U k.unop.len) s t _ _) = _
  erw [hstar]
  exact congrArg (fun G => qMap (F := (eW M id k).op ⋙ _) (G := eW M id k ⋙ _) (eW M id k)
    (𝟙 _) (𝟙 _) ⋙ G) hsq.symm

include hbij hUV hls hlt in
/-- **Inductive step, case PM.** -/
theorem step_PM
    (IHs : ∀ z, SSetW.IsWeakEquivalence (diag.map (degAMap F s x z)))
    (IHt : ∀ z, SSetW.IsWeakEquivalence (diag.map (degAMap F t z y))) :
    SSetW.IsWeakEquivalence (diag.map (degAMap F (cat s t) x y)) :=
  transfer (markedSFun F) (ptContraMap F).toFMap (pqcovMap F s t hs ht x y hls hlt).toGMap
    (degAMap F (cat s t) x y) (kappaPM s t hs ht hls hlt M id x y)
    (kappaPM s t hs ht hls hlt M' F.obj (F.obj x) (F.obj y))
    (isIso_kappaPM s t hs ht hls hlt M id Function.bijective_id x y)
    (isIso_kappaPM s t hs ht hls hlt M' F.obj hbij _ _)
    (NatTrans.ext (funext fun k => (congrArg nerveMap (KPM_rel F s t hs ht x y hls hlt k)).symm))
    hUV (fun z => weak_pt_F F z) (fun z => weak_pq_G F s t hs ht x y hls hlt z (IHs z) (IHt z))

end PM

section MP

variable (hls : s.s (lp hs) = false) (hlt : t.s (fp ht) = true)

/-- The level functor `𝒬(F_k, G_k) ⥤ Z_{st}(C_k, U_k; x, y)`. -/
def KMP {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) (k : SimplexCategoryᵒᵖ) :
    Obj (((pqcontraFam N s t hs ht x y hls hlt).toF ob).F k) (((ptCovFam N).toG ob).G k) ⥤
      Ham (N.U k.unop.len) (cat s t) (toDeg k.unop.len x) (toDeg k.unop.len y) :=
  qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k) (𝟙 _) (𝟙 _) ⋙
    fromGrMP (N.U k.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (N.U k.unop.len) s t _ _

variable {s t hs ht} in
lemma KMP_nat {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    qMap (trF (mSCat N ob) θ) (((pqcontraFam N s t hs ht x y hls hlt).toF ob).φ θ)
        (((ptCovFam N).toG ob).ψ θ) ⋙ KMP s t hs ht hls hlt N ob x y k' =
      KMP s t hs ht hls hlt N ob x y k ⋙ ((degHam N (cat s t) x y).map θ).toFunctor := by
  have hstar := qMap_comp_eq ((family (mSCat N ob) ((pqcontraFam N s t hs ht x y hls hlt).toF ob)
      ((ptCovFam N).toG ob)).map θ) (reidx (eW N ob k') _ _) (reidx (eW N ob k) _ _)
    (grHom (wMap (opF θ.unop) (N.compat θ.unop))
      ((pqcontraFam N s t hs ht x y hls hlt).T θ)
      (fun u => (pqcontraFam N s t hs ht x y hls hlt).hT θ u)
      (fun _ => ptF)
      (fun _ => rfl)) rfl
  have hsq := conj_sq _ _ _ _
    (hammock_word_splitting_MP (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
    (hammock_word_splitting_MP (N.U k'.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).1
    _ _ (hammock_word_splitting_rel_MP (opF θ.unop) (N.compat θ.unop) s t (toDeg _ x) (toDeg _ y)
      hs ht hls hlt)
  change (qMap (trF (mSCat N ob) θ) (((pqcontraFam N s t hs ht x y hls hlt).toF ob).φ θ)
      (((ptCovFam N).toG ob).ψ θ) ⋙
      qMap (F := (eW N ob k').op ⋙ _) (G := eW N ob k' ⋙ _) (eW N ob k') (𝟙 _) (𝟙 _)) ⋙
      (fromGrMP (N.U k'.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (N.U k'.unop.len) s t _ _) = _
  erw [hstar]
  exact congrArg (fun G => qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k)
    (𝟙 _) (𝟙 _) ⋙ G) hsq.symm

/-- The comparison `N 𝒬(F_k, G_k) ⟶ N Z_{st}(C_k, U_k; x, y)`. -/
noncomputable def kappaMP {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E) {O : Type u}
    (ob : O → E) (x y : E) :=
  kappa (degHam N (cat s t) x y) (KMP s t hs ht hls hlt N ob x y) (KMP_nat hls hlt N ob x y)

lemma isIso_kappaMP {E : Type u} [Category.{u} E] [SimplicialCategory E] (N : DegMarking E)
    {O : Type u} (ob : O → E) (hob : Function.Bijective ob) (x y : E) (k : SimplexCategoryᵒᵖ) :
    IsIso ((kappaMP s t hs ht hls hlt N ob x y).app k) := by
  have h1 := isIso_nerveMap_qMap_reidx (eW N ob k) ((pqcontraFam N s t hs ht x y hls hlt).Γ k)
    ((ptCovFam N).Γ k) (eW_bijective N ob hob k)
  have h2 := isIso_nerveMap_of_inv _ _
    (hammock_word_splitting_MP (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).1
    (hammock_word_splitting_MP (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
  change IsIso (nerveMap (qMap (F := (eW N ob k).op ⋙ _) (G := eW N ob k ⋙ _) (eW N ob k)
    (𝟙 _) (𝟙 _)) ≫ nerveMap (fromGrMP (N.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt ⋙
      glueF (N.U k.unop.len) s t _ _))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

include hls hlt in
lemma KMP_rel (k : SimplexCategoryᵒᵖ) :
    qMap (levFun (markedSFun F) k) ((pqcontraMap F s t hs ht x y hls hlt).toFMap.m k)
        ((ptCovMap F).toGMap.m k) ⋙ KMP s t hs ht hls hlt M' F.obj (F.obj x) (F.obj y) k =
      KMP s t hs ht hls hlt M id x y k ⋙ relMap (M'.U k.unop.len) (degF F k.unop.len)
        (degF_rel F _) (cat s t) (toDeg _ x) (toDeg _ y) := by
  have hstar := qMap_comp_eq ((familyHom (markedSFun F) (pqcontraMap F s t hs ht x y hls hlt).toFMap
      (ptCovMap F).toGMap).app k) (reidx (eW M' F.obj k) _ _) (reidx (eW M id k) _ _)
    (grHom (wF F k)
      ((pqcontraMap F s t hs ht x y hls hlt).μ k)
      (fun u => (pqcontraMap F s t hs ht x y hls hlt).hμ k u)
      (fun _ => ptF)
      (fun _ => rfl)) rfl
  have hsq := conj_sq _ _ _ _
    (hammock_word_splitting_MP (M.U k.unop.len) s t hs ht (toDeg _ x) (toDeg _ y) hls hlt).2
    (hammock_word_splitting_MP (M'.U k.unop.len) s t hs ht (toDeg _ (F.obj x)) (toDeg _ (F.obj y))
      hls hlt).1
    _ _ (hammock_word_splitting_rel_MP (degF F k.unop.len) (degF_rel F _) s t (toDeg _ x)
      (toDeg _ y) hs ht hls hlt)
  change (qMap (levFun (markedSFun F) k) ((pqcontraMap F s t hs ht x y hls hlt).toFMap.m k)
      ((ptCovMap F).toGMap.m k) ⋙
      qMap (F := (eW M' F.obj k).op ⋙ _) (G := eW M' F.obj k ⋙ _) (eW M' F.obj k) (𝟙 _) (𝟙 _)) ⋙
      (fromGrMP (M'.U k.unop.len) s t hs ht _ _ hls hlt ⋙ glueF (M'.U k.unop.len) s t _ _) = _
  erw [hstar]
  exact congrArg (fun G => qMap (F := (eW M id k).op ⋙ _) (G := eW M id k ⋙ _) (eW M id k)
    (𝟙 _) (𝟙 _) ⋙ G) hsq.symm

include hbij hUV hls hlt in
/-- **Inductive step, case MP.** -/
theorem step_MP
    (IHs : ∀ z, SSetW.IsWeakEquivalence (diag.map (degAMap F s x z)))
    (IHt : ∀ z, SSetW.IsWeakEquivalence (diag.map (degAMap F t z y))) :
    SSetW.IsWeakEquivalence (diag.map (degAMap F (cat s t) x y)) :=
  transfer (markedSFun F) (pqcontraMap F s t hs ht x y hls hlt).toFMap (ptCovMap F).toGMap
    (degAMap F (cat s t) x y) (kappaMP s t hs ht hls hlt M id x y)
    (kappaMP s t hs ht hls hlt M' F.obj (F.obj x) (F.obj y))
    (isIso_kappaMP s t hs ht hls hlt M id Function.bijective_id x y)
    (isIso_kappaMP s t hs ht hls hlt M' F.obj hbij _ _)
    (NatTrans.ext (funext fun k => (congrArg nerveMap (KMP_rel F s t hs ht x y hls hlt k)).symm))
    hUV (fun z => weak_pq_F F s t hs ht x y hls hlt z (IHs z) (IHt z)) (fun z => weak_pt_G F z)

end MP

end Cases

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
