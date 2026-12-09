module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InputDiagram
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CommonPrefixNaturality
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.SplitPrefixMap
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ConstantCotensorPrefix
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CanonicalPrefixFunctoriality
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functorial prefixes of input diagrams

For a functor
`F : 𝒞 ⥤ In` into input diagrams, a *functorial prefix* (`FP`) chooses, naturally and strictly
functorially in `𝒞`, a completed cotensor prefix of every prefix run (`StrongCotensorPrefixRefinement.Prefix.Prefix`):

* `canonFP`: **the canonical strong cotensor prefix** (`ConstantCotensorPrefixCompletion.CotPre.canon`, functorial by
  `DegreewiseStandardLocalization.CanonFun`);
* `splitFP`: when every central backward arrow `w` is an identity (`w = eqToHom`), the
  **section-preserving prefix** of the simultaneous-refinement lemma (`StrongCotensorPrefixRefinement.Prefix.split`) with
  terminal section `c : A_i = B_0 → T`;
* `commonFP`: **the functorial common strong prefix** of two strong functorial prefixes
  (`StrongCotensorPrefixRefinement.Prefix.common`), with the comparisons `commonC1`, `commonC2` (`FPHom`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In
open StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix (Run Prefix split splitMap splitMap_id splitMap_comp common commonMap
  commonMap_id commonMap_comp)
open StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.CotPre (canon canonMap canon_strong)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {r₁ r₂ i j : ℕ} {X Y : M}
  {𝒞 : Type u'} [Category.{v'} 𝒞] (F : 𝒞 ⥤ In M r₁ r₂ i j X Y)

/-! ### Congruence lemmas -/

section Congr

variable {K : SSet.{v}} {R R' R'' : Run D K i}

lemma prefixHom_heq {φ₁ φ₂ : Run.Hom R R'} (hφ : φ₁ = φ₂) {P : Prefix R} {P' : Prefix R'}
    (ψ₁ : Prefix.Hom φ₁ P P') (ψ₂ : Prefix.Hom φ₂ P P') (hc : ∀ l h, ψ₁.c l h = ψ₂.c l h) :
    HEq ψ₁ ψ₂ := by
  subst hφ
  obtain ⟨c₁, _, _, _⟩ := ψ₁
  obtain ⟨c₂, _, _, _⟩ := ψ₂
  have : c₁ = c₂ := funext fun l => funext fun h => hc l h
  subst this
  rfl

lemma canonMap_congr {φ₁ φ₂ : Run.Hom R R'} (hφ : φ₁ = φ₂) (l : ℕ) (h : l ≤ i) :
    (canonMap φ₁).c l h = (canonMap φ₂).c l h := by
  subst hφ; rfl

lemma splitMap_congr {φ₁ φ₂ : Run.Hom R R'} (hφ : φ₁ = φ₂) {s : R.A i ⟶ R.T}
    {s' : R'.A i ⟶ R'.T} (hs : trivialCofibrations M s) (hst : s ≫ R.t = 𝟙 _)
    (hs' : trivialCofibrations M s') (hst' : s' ≫ R'.t = 𝟙 _)
    (h₁ : s ≫ φ₁.αT = φ₁.α i le_rfl ≫ s') (h₂ : s ≫ φ₂.αT = φ₂.α i le_rfl ≫ s') (l : ℕ)
    (h : l ≤ i) :
    (splitMap φ₁ hs hst hs' hst' h₁).m.c l h = (splitMap φ₂ hs hst hs' hst' h₂).m.c l h := by
  subst hφ; rfl

lemma commonMap_congr {φ₁ φ₂ : Run.Hom R R'} (hφ : φ₁ = φ₂) {P1 P2 : Prefix R}
    {Q1 Q2 : Prefix R'} (ψ1 : Prefix.Hom φ₁ P1 Q1) (ψ2 : Prefix.Hom φ₁ P2 Q2)
    (ψ1' : Prefix.Hom φ₂ P1 Q1) (ψ2' : Prefix.Hom φ₂ P2 Q2) (h1 : HEq ψ1 ψ1') (h2 : HEq ψ2 ψ2')
    (s1 : P1.IsStrong) (s2 : P2.IsStrong) (t1 : Q1.IsStrong) (t2 : Q2.IsStrong) (l : ℕ)
    (h : l ≤ i) :
    (commonMap φ₁ ψ1 ψ2 s1 s2 t1 t2).m.c l h = (commonMap φ₂ ψ1' ψ2' s1 s2 t1 t2).m.c l h := by
  subst hφ
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  rfl

end Congr

lemma runHom_map_id (c : 𝒞) : runHom D (F.map (𝟙 c)) = Run.Hom.id (run D (F.obj c)) :=
  (congrArg (runHom D) (F.map_id c)).trans (runHom_id D)

lemma runHom_map_comp {c c' c'' : 𝒞} (φ : c ⟶ c') (ψ : c' ⟶ c'') :
    runHom D (F.map (φ ≫ ψ)) = (runHom D (F.map φ)).comp (runHom D (F.map ψ)) :=
  (congrArg (runHom D) (F.map_comp φ ψ)).trans (runHom_comp D _ _)

/-! ### Functorial prefixes -/

/-- **A functorial prefix** over `F`: a completed prefix of every prefix run, with strictly
functorial maps over the maps of runs. -/
structure FP where
  P : ∀ c, Prefix (run D (F.obj c))
  strong : ∀ c, (P c).IsStrong
  m : ∀ {c c' : 𝒞} (φ : c ⟶ c'), Prefix.Hom (runHom D (F.map φ)) (P c) (P c')
  m_id : ∀ (c : 𝒞) l (h : l ≤ i), (m (𝟙 c)).c l h = 𝟙 _
  m_comp : ∀ {c c' c'' : 𝒞} (φ : c ⟶ c') (ψ : c' ⟶ c'') l (h : l ≤ i),
    (m (φ ≫ ψ)).c l h = (m φ).c l h ≫ (m ψ).c l h

variable {D F} in
/-- Maps of functorial prefixes: maps of prefixes over the identity runs, natural in `𝒞`. -/
structure FPHom (P₁ P₂ : FP D F) where
  η : ∀ c, Prefix.Hom (Run.Hom.id (run D (F.obj c))) (P₁.P c) (P₂.P c)
  nat : ∀ {c c' : 𝒞} (φ : c ⟶ c') l (h : l ≤ i),
    (P₁.m φ).c l h ≫ (η c').c l h = (η c).c l h ≫ (P₂.m φ).c l h

/-- **The canonical strong cotensor prefix**, functorially. -/
abbrev canonFP : FP D F where
  P c := canon (run D (F.obj c))
  strong c := canon_strong _
  m φ := canonMap (runHom D (F.map φ))
  m_id c l h := (canonMap_congr D (runHom_map_id D F c) l h).trans
    (DegreewiseStandardLocalization.CanonFun.canonMap_id_c _ l h)
  m_comp φ ψ l h := (canonMap_congr D (runHom_map_comp D F φ ψ) l h).trans
    (DegreewiseStandardLocalization.CanonFun.canonMap_comp_c _ _ l h)

/-! ### The section-preserving prefix -/

section Split

variable (e : ∀ c, (F.obj c).B 0 = (F.obj c).A i) (hw : ∀ c, (F.obj c).w = eqToHom (e c))

/-- The terminal section `A_i = B_0 → T`. -/
def sec (c : 𝒞) : (F.obj c).A i ⟶ Input.In.T D (F.obj c) :=
  eqToHom (e c).symm ≫ Input.In.c D (F.obj c)

omit [SimplicialCategory M] in
lemma eqToHom_tc {U U' : M} (h : U = U') : trivialCofibrations M (eqToHom h) := by
  subst h; exact (trivialCofibrations M).id_mem _

lemma sec_tc (c : 𝒞) : trivialCofibrations M (sec D F e c) :=
  (trivialCofibrations M).comp_mem _ _ (eqToHom_tc _) (Input.In.c_tc D _)

include hw in
lemma sec_t (c : 𝒞) : sec D F e c ≫ (run D (F.obj c)).t = 𝟙 _ := by
  unfold sec
  dsimp only [run]
  rw [Category.assoc, Input.In.c_p, hw, eqToHom_trans, eqToHom_refl]

include hw in
lemma sec_nat' {c c' : 𝒞} (φ : c ⟶ c') :
    sec D F e c ≫ zMap D (F.map φ) = (F.map φ : In.Hom _ _).αA i le_rfl ≫ sec D F e c' := by
  unfold sec
  rw [Category.assoc, c_zMap]
  have hs := (F.map φ : In.Hom _ _).sw
  rw [hw, hw] at hs
  rw [← cancel_epi (eqToHom (e c))]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% hs]
  simp

include hw in
lemma sec_nat {c c' : 𝒞} (φ : c ⟶ c') :
    sec D F e c ≫ (runHom D (F.map φ)).αT = (runHom D (F.map φ)).α i le_rfl ≫ sec D F e c' :=
  sec_nat' D F e hw φ

/-- **The section-preserving strong prefix** of the simultaneous-refinement lemma. -/
abbrev splitFP : FP D F where
  P c := (split (run D (F.obj c)) (sec D F e c) (sec_tc D F e c) (sec_t D F e hw c)).P
  strong c := (split _ _ _ _).strong
  m φ := (splitMap (runHom D (F.map φ)) (sec_tc D F e _) (sec_t D F e hw _) (sec_tc D F e _)
    (sec_t D F e hw _) (sec_nat D F e hw φ)).m
  m_id c l h := (splitMap_congr D (runHom_map_id D F c) _ _ _ _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm) l h).trans (splitMap_id _ _ l h)
  m_comp φ ψ l h := (splitMap_congr D (runHom_map_comp D F φ ψ) _ _ _ _ _
      (by rw [← runHom_map_comp D F φ ψ]; exact sec_nat D F e hw (φ ≫ ψ)) l h).trans
    (splitMap_comp _ _ _ _ _ _ _ _ (sec_nat D F e hw φ) (sec_nat D F e hw ψ) _ l h)

/-- The sections of the split prefix. -/
abbrev spl (c : 𝒞) := split (run D (F.obj c)) (sec D F e c) (sec_tc D F e c) (sec_t D F e hw c)

lemma splitFP_nsec {c c' : 𝒞} (φ : c ⟶ c') (l : ℕ) (h : l ≤ i) :
    (spl D F e hw c).sec l h ≫ ((splitFP D F e hw).m φ).c l h =
      (F.map φ : In.Hom _ _).αA l h ≫ (spl D F e hw c').sec l h :=
  (splitMap (runHom D (F.map φ)) (sec_tc D F e _) (sec_t D F e hw _) (sec_tc D F e _)
    (sec_t D F e hw _) (sec_nat D F e hw φ)).nsec l h

end Split

/-! ### The common strong prefix -/

section Common

variable {D F} (P1 P2 : FP D F)

/-- **The functorial common strong prefix** of two functorial strong prefixes. -/
abbrev commonFP : FP D F where
  P c := (common (run D (F.obj c)) (P1.P c) (P2.P c) (P1.strong c) (P2.strong c)).P
  strong c := (common _ _ _ _ _).strong
  m φ := (commonMap (runHom D (F.map φ)) (P1.m φ) (P2.m φ) (P1.strong _) (P2.strong _)
    (P1.strong _) (P2.strong _)).m
  m_id c l h := (commonMap_congr D (runHom_map_id D F c) _ _ (Prefix.Hom.id _) (Prefix.Hom.id _)
      (prefixHom_heq D (runHom_map_id D F c) _ _ (P1.m_id c))
      (prefixHom_heq D (runHom_map_id D F c) _ _ (P2.m_id c)) _ _ _ _ l h).trans
    (commonMap_id _ _ _ _ _ l h)
  m_comp φ ψ l h := (commonMap_congr D (runHom_map_comp D F φ ψ) _ _
      ((P1.m φ).comp (P1.m ψ)) ((P2.m φ).comp (P2.m ψ))
      (prefixHom_heq D (runHom_map_comp D F φ ψ) _ _ (P1.m_comp φ ψ))
      (prefixHom_heq D (runHom_map_comp D F φ ψ) _ _ (P2.m_comp φ ψ)) _ _ _ _ l h).trans
    (commonMap_comp _ _ _ _ _ _ _ _ (P1.strong _) (P2.strong _) _ _ l h)

/-- The comparison of the common prefix with the first one. -/
def commonC1 : FPHom (commonFP P1 P2) P1 where
  η c := (common (run D (F.obj c)) (P1.P c) (P2.P c) (P1.strong c) (P2.strong c)).c1
  nat φ l h := (commonMap (runHom D (F.map φ)) (P1.m φ) (P2.m φ) (P1.strong _) (P2.strong _)
    (P1.strong _) (P2.strong _)).n1 l h

/-- The comparison of the common prefix with the second one. -/
def commonC2 : FPHom (commonFP P1 P2) P2 where
  η c := (common (run D (F.obj c)) (P1.P c) (P2.P c) (P1.strong c) (P2.strong c)).c2
  nat φ l h := (commonMap (runHom D (F.map φ)) (P1.m φ) (P2.m φ) (P1.strong _) (P2.strong _)
    (P1.strong _) (P2.strong _)).n2 l h

end Common

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref
