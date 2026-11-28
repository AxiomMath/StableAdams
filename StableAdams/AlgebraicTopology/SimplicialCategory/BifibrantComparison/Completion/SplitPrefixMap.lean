module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.SplitPrefix
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.RefinementStageMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of split strong prefixes

The split prefix construction is
functorial in diagrams preserving the endpoint section. For a map of runs `φ` with
`s ≫ φ_T = φ_i ≫ s'`, `splitMap` is a map of the split prefixes over `φ` compatible with the
sections (`SplitMap.nsec`), strictly functorial (`splitMap_id`, `splitMap_comp`). Each stage map
is the chosen functorial factorization applied to the map of ordinary sections.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

/-! ### Stage maps -/

section SStageMap

variable {A₀ A₁ U B₀ B₁ U' : M} (f : tens D A₀ K ⟶ A₁) (u : U ⟶ A₁) (s : A₁ ⟶ U)
  (hsu : s ≫ u = 𝟙 _) (f' : tens D B₀ K ⟶ B₁) (u' : U' ⟶ B₁) (s' : B₁ ⟶ U')
  (hsu' : s' ≫ u' = 𝟙 _) (α₀ : A₀ ⟶ B₀) (α₁ : A₁ ⟶ B₁) (hf : f ≫ α₁ = tensMap D α₀ K ≫ f')
  (β : U ⟶ U') (hβ : u ≫ α₁ = β ≫ u') (hsβ : s ≫ β = α₁ ≫ s')

include hsβ in
lemma sigma_nat : α₀ ≫ sigma f' u' s' hsu' = sigma f u s hsu ≫ PfMap α₀ α₁ hf u u' β hβ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, PfMap_fst, sigma, pullback.lift_fst_assoc, pullback.lift_fst,
      Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, PfMap_snd, sigma, pullback.lift_snd_assoc, pullback.lift_snd]
    rw [← adj_comp, ← adj_tens, Category.assoc, hsβ, reassoc_of% hf]

/-- The map of sections as a map of arrows. -/
noncomputable def sArrMap : sArr f u s hsu ⟶ sArr f' u' s' hsu' :=
  Arrow.homMk α₀ (PfMap α₀ α₁ hf u u' β hβ) (sigma_nat f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ)

/-- **The stage map** `U₀ ⟶ U₀'`. -/
noncomputable def sMap : sV f u s hsu ⟶ sV f' u' s' hsu' :=
  D.factTrivCof.Z.map (sArrMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ)

lemma sMap_sS : sS f u s hsu ≫ sMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ =
    α₀ ≫ sS f' u' s' hsu' :=
  (D.factTrivCof.i.naturality (sArrMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ)).symm

lemma sMap_sP : sMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ ≫ sP f' u' s' hsu' =
    sP f u s hsu ≫ PfMap α₀ α₁ hf u u' β hβ :=
  D.factTrivCof.p.naturality (sArrMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ)

lemma sMap_sU : sMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ ≫ sU f' u' s' hsu' =
    sU f u s hsu ≫ α₀ := by
  rw [sU, sU, ← Category.assoc, sMap_sP, Category.assoc, PfMap_fst, Category.assoc]

lemma sMap_sG : sG f u s hsu ≫ β =
    tensMap D (sMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ) K ≫ sG f' u' s' hsu' := by
  apply adj_injective
  rw [adj_comp, adj_tens, adj_sG, adj_sG,
    reassoc_of% (sMap_sP f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ), PfMap_snd, Category.assoc]

end SStageMap

/-! ### Maps of split prefixes -/

variable {i : ℕ}

/-- **A map of split prefixes** over a map of runs, compatible with the sections. -/
structure SplitMap {R R' : Run D K i} (φ : Run.Hom R R') {s : R.A i ⟶ R.T} {s' : R'.A i ⟶ R'.T}
    (A : Split R s) (B : Split R' s') where
  m : Prefix.Hom φ A.P B.P
  nsec : ∀ l (h : l ≤ i), A.sec l h ≫ m.c l h = φ.α l h ≫ B.sec l h

/-- Base case. -/
def splitMapZero {R R' : Run D K 0} (φ : Run.Hom R R') {s : R.A 0 ⟶ R.T} {s' : R'.A 0 ⟶ R'.T}
    (hs : trivialCofibrations M s) (hst : s ≫ R.t = 𝟙 _) (hs' : trivialCofibrations M s')
    (hst' : s' ≫ R'.t = 𝟙 _) (hφ : s ≫ φ.αT = φ.α 0 le_rfl ≫ s') :
    SplitMap φ (splitZero R s hs hst) (splitZero R' s' hs' hst') where
  m :=
    { c := fun _ _ => φ.αT
      hu := fun l h => by
        obtain rfl := Nat.le_zero.1 h
        show φ.αT ≫ (R'.t ≫ eqToHom rfl) = (R.t ≫ eqToHom rfl) ≫ φ.α 0 h
        rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, φ.ht]
      hg := fun l h => absurd h (Nat.not_lt_zero l)
      htop := by
        show φ.αT = eqToHom (rfl : R.T = R.T) ≫ φ.αT ≫ eqToHom (rfl : R'.T = R'.T)
        simp }
  nsec l h := by
    obtain rfl := Nat.le_zero.1 h
    show (eqToHom rfl ≫ s) ≫ φ.αT = φ.α 0 h ≫ (eqToHom rfl ≫ s')
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, hφ]

section SSucc

variable {S S' : Run D K (i + 1)} (φ : Run.Hom S S') {s : S.A (i + 1) ⟶ S.T}
  {s' : S'.A (i + 1) ⟶ S'.T} {C : Split S.tail s} {C' : Split S'.tail s'}
  (mt : SplitMap φ.tail C C')

/-- The stage map at level `0`. -/
noncomputable abbrev sMap0 : sV (f0 S) _ _ (hsu0 S C) ⟶ sV (f0 S') _ _ (hsu0 S' C') :=
  sMap (f0 S) _ _ (hsu0 S C) (f0 S') _ _ (hsu0 S' C') (φ.α 0 (Nat.zero_le _))
    (φ.α 1 (Nat.succ_le_succ (Nat.zero_le _))) (φ.hf 0 (Nat.succ_pos i))
    (mt.m.c 0 (Nat.zero_le _)) (mt.m.hu 0 (Nat.zero_le _)).symm (mt.nsec 0 (Nat.zero_le _))

/-- **Inductive step.** -/
noncomputable def splitMapSucc : SplitMap φ (splitSucc S C) (splitSucc S' C') where
  m :=
    { c := fun l h => match l, h with
        | 0, _ => sMap0 φ mt
        | l + 1, h => mt.m.c l (Nat.le_of_succ_le_succ h)
      hu := fun l h => match l, h with
        | 0, _ => sMap_sU _ _ _ _ _ _ _ _ _ _ _ _ _ _
        | l + 1, h => mt.m.hu l (Nat.le_of_succ_le_succ h)
      hg := fun l h => match l, h with
        | 0, _ => sMap_sG _ _ _ _ _ _ _ _ _ _ _ _ _ _
        | l + 1, h => mt.m.hg l (Nat.lt_of_succ_lt_succ h)
      htop := mt.m.htop }
  nsec l h := match l, h with
    | 0, _ => sMap_sS _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | l + 1, h => mt.nsec l (Nat.le_of_succ_le_succ h)

end SSucc

/-- **Maps of split prefixes**, by recursion. -/
noncomputable def splitMapAux (i : ℕ) : ∀ {R R' : Run D K i} (φ : Run.Hom R R')
    {s : R.A i ⟶ R.T} {s' : R'.A i ⟶ R'.T} (hs : trivialCofibrations M s)
    (hst : s ≫ R.t = 𝟙 _) (hs' : trivialCofibrations M s') (hst' : s' ≫ R'.t = 𝟙 _),
    s ≫ φ.αT = φ.α i le_rfl ≫ s' →
      SplitMap φ (splitAux i R s hs hst) (splitAux i R' s' hs' hst') :=
  Nat.rec (motive := fun i => ∀ {R R' : Run D K i} (φ : Run.Hom R R')
      {s : R.A i ⟶ R.T} {s' : R'.A i ⟶ R'.T} (hs : trivialCofibrations M s)
      (hst : s ≫ R.t = 𝟙 _) (hs' : trivialCofibrations M s') (hst' : s' ≫ R'.t = 𝟙 _),
      s ≫ φ.αT = φ.α i le_rfl ≫ s' →
        SplitMap φ (splitAux i R s hs hst) (splitAux i R' s' hs' hst'))
    (fun φ _ _ hs hst hs' hst' hφ => splitMapZero φ hs hst hs' hst' hφ)
    (fun _ ih _ _ φ _ _ hs hst hs' hst' hφ =>
      splitMapSucc φ (ih φ.tail hs hst hs' hst' hφ)) i

/-- **The map of split prefixes** along a map of runs preserving the endpoint sections. -/
noncomputable def splitMap {R R' : Run D K i} (φ : Run.Hom R R') {s : R.A i ⟶ R.T}
    {s' : R'.A i ⟶ R'.T} (hs : trivialCofibrations M s) (hst : s ≫ R.t = 𝟙 _)
    (hs' : trivialCofibrations M s') (hst' : s' ≫ R'.t = 𝟙 _)
    (hφ : s ≫ φ.αT = φ.α i le_rfl ≫ s') :
    SplitMap φ (split R s hs hst) (split R' s' hs' hst') :=
  splitMapAux i φ hs hst hs' hst' hφ

/-! ### Strict functoriality -/

lemma sArrMap_id {A₀ A₁ U : M} (f : tens D A₀ K ⟶ A₁) (u : U ⟶ A₁) (s : A₁ ⟶ U)
    (hsu : s ≫ u = 𝟙 _) (hf) :
    sArrMap f u s hsu f u s hsu (𝟙 _) (𝟙 _) hf (𝟙 _) (by simp) (by simp) = 𝟙 _ := by
  ext
  · rfl
  · exact PfMap_id f u

lemma sArrMap_comp {A₀ A₁ U B₀ B₁ U' C₀ C₁ U'' : M} (f : tens D A₀ K ⟶ A₁) (u : U ⟶ A₁)
    (s : A₁ ⟶ U) (hsu : s ≫ u = 𝟙 _) (f' : tens D B₀ K ⟶ B₁) (u' : U' ⟶ B₁) (s' : B₁ ⟶ U')
    (hsu' : s' ≫ u' = 𝟙 _) (f'' : tens D C₀ K ⟶ C₁) (u'' : U'' ⟶ C₁) (s'' : C₁ ⟶ U'')
    (hsu'' : s'' ≫ u'' = 𝟙 _) (α₀ : A₀ ⟶ B₀) (α₁ : A₁ ⟶ B₁) (hf : f ≫ α₁ = tensMap D α₀ K ≫ f')
    (β : U ⟶ U') (hβ : u ≫ α₁ = β ≫ u') (hsβ : s ≫ β = α₁ ≫ s')
    (α₀' : B₀ ⟶ C₀) (α₁' : B₁ ⟶ C₁) (hf' : f' ≫ α₁' = tensMap D α₀' K ≫ f'') (β' : U' ⟶ U'')
    (hβ' : u' ≫ α₁' = β' ≫ u'') (hsβ' : s' ≫ β' = α₁' ≫ s'') :
    sArrMap f u s hsu f'' u'' s'' hsu'' (α₀ ≫ α₀') (α₁ ≫ α₁')
      (by rw [reassoc_of% hf, hf', ← Category.assoc, ← tensMap_comp']) (β ≫ β')
      (by rw [reassoc_of% hβ, hβ', Category.assoc]) (by rw [reassoc_of% hsβ, hsβ', Category.assoc]) =
      sArrMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ ≫
        sArrMap f' u' s' hsu' f'' u'' s'' hsu'' α₀' α₁' hf' β' hβ' hsβ' := by
  ext
  · rfl
  · exact (PfMap_comp α₀ α₁ hf α₀' α₁' hf' u u' u'' β β' hβ hβ').symm

lemma sArrMap_congr {A₀ A₁ U B₀ B₁ U' : M} (f : tens D A₀ K ⟶ A₁) (u : U ⟶ A₁) (s : A₁ ⟶ U)
    (hsu : s ≫ u = 𝟙 _) (f' : tens D B₀ K ⟶ B₁) (u' : U' ⟶ B₁) (s' : B₁ ⟶ U')
    (hsu' : s' ≫ u' = 𝟙 _) (α₀ : A₀ ⟶ B₀) (α₁ : A₁ ⟶ B₁) (hf) {β β' : U ⟶ U'} (e : β = β')
    (hβ) (hsβ) (hβ') (hsβ') :
    sArrMap f u s hsu f' u' s' hsu' α₀ α₁ hf β hβ hsβ =
      sArrMap f u s hsu f' u' s' hsu' α₀ α₁ hf β' hβ' hsβ' := by
  subst e; rfl

theorem splitMapAux_id (i : ℕ) : ∀ (R : Run D K i) (s : R.A i ⟶ R.T)
    (hs : trivialCofibrations M s) (hst : s ≫ R.t = 𝟙 _) (l : ℕ) (h : l ≤ i),
    (splitMapAux i (Run.Hom.id R) hs hst hs hst (by simp [Run.Hom.id])).m.c l h = 𝟙 _ := by
  induction i with
  | zero => intros; rfl
  | succ j ih =>
    intro R s hs hst l h
    match l, h with
    | 0, _ =>
      change D.factTrivCof.Z.map (sArrMap _ _ _ _ _ _ _ _ _ _ _ _ _ _) = 𝟙 _
      refine Eq.trans (congrArg D.factTrivCof.Z.map
        ((sArrMap_congr _ _ _ _ _ _ _ _ _ _ _ (ih R.tail s hs hst 0 (Nat.zero_le _)) _ _
          _ _).trans (sArrMap_id _ _ _ _ _))) (D.factTrivCof.Z.map_id _)
    | l + 1, h => exact ih R.tail s hs hst l (Nat.le_of_succ_le_succ h)

theorem splitMap_id {R : Run D K i} {s : R.A i ⟶ R.T} (hs : trivialCofibrations M s)
    (hst : s ≫ R.t = 𝟙 _) (l : ℕ) (h : l ≤ i) :
    (splitMap (Run.Hom.id R) hs hst hs hst (by simp [Run.Hom.id])).m.c l h = 𝟙 _ :=
  splitMapAux_id i R s hs hst l h

theorem splitMapAux_comp (i : ℕ) : ∀ {R R' R'' : Run D K i} (φ : Run.Hom R R')
    (φ' : Run.Hom R' R'') {s : R.A i ⟶ R.T} {s' : R'.A i ⟶ R'.T} {s'' : R''.A i ⟶ R''.T}
    (hs : trivialCofibrations M s) (hst : s ≫ R.t = 𝟙 _) (hs' : trivialCofibrations M s')
    (hst' : s' ≫ R'.t = 𝟙 _) (hs'' : trivialCofibrations M s'') (hst'' : s'' ≫ R''.t = 𝟙 _)
    (hφ : s ≫ φ.αT = φ.α i le_rfl ≫ s') (hφ' : s' ≫ φ'.αT = φ'.α i le_rfl ≫ s'')
    (hφφ : s ≫ (φ.comp φ').αT = (φ.comp φ').α i le_rfl ≫ s'') (l : ℕ) (h : l ≤ i),
    (splitMapAux i (φ.comp φ') hs hst hs'' hst'' hφφ).m.c l h =
      (splitMapAux i φ hs hst hs' hst' hφ).m.c l h ≫
        (splitMapAux i φ' hs' hst' hs'' hst'' hφ').m.c l h := by
  induction i with
  | zero => intros; rfl
  | succ j ih =>
    intro R R' R'' φ φ' s s' s'' hs hst hs' hst' hs'' hst'' hφ hφ' hφφ l h
    match l, h with
    | 0, _ =>
      change D.factTrivCof.Z.map (sArrMap _ _ _ _ _ _ _ _ _ _ _ _ _ _) =
        D.factTrivCof.Z.map (sArrMap _ _ _ _ _ _ _ _ _ _ _ _ _ _) ≫
          D.factTrivCof.Z.map (sArrMap _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      rw [← Functor.map_comp]
      exact congrArg D.factTrivCof.Z.map ((sArrMap_congr _ _ _ _ _ _ _ _ _ _ _
        (ih φ.tail φ'.tail hs hst hs' hst' hs'' hst'' hφ hφ' hφφ 0 (Nat.zero_le _)) _ _
          _ _).trans (sArrMap_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    | l + 1, h =>
      exact ih φ.tail φ'.tail hs hst hs' hst' hs'' hst'' hφ hφ' hφφ l (Nat.le_of_succ_le_succ h)

theorem splitMap_comp {R R' R'' : Run D K i} (φ : Run.Hom R R') (φ' : Run.Hom R' R'')
    {s : R.A i ⟶ R.T} {s' : R'.A i ⟶ R'.T} {s'' : R''.A i ⟶ R''.T}
    (hs : trivialCofibrations M s) (hst : s ≫ R.t = 𝟙 _) (hs' : trivialCofibrations M s')
    (hst' : s' ≫ R'.t = 𝟙 _) (hs'' : trivialCofibrations M s'') (hst'' : s'' ≫ R''.t = 𝟙 _)
    (hφ : s ≫ φ.αT = φ.α i le_rfl ≫ s') (hφ' : s' ≫ φ'.αT = φ'.α i le_rfl ≫ s'')
    (hφφ : s ≫ (φ.comp φ').αT = (φ.comp φ').α i le_rfl ≫ s'') (l : ℕ) (h : l ≤ i) :
    (splitMap (φ.comp φ') hs hst hs'' hst'' hφφ).m.c l h =
      (splitMap φ hs hst hs' hst' hφ).m.c l h ≫ (splitMap φ' hs' hst' hs'' hst'' hφ').m.c l h :=
  splitMapAux_comp i φ φ' hs hst hs' hst' hs'' hst'' hφ hφ' hφφ l h

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix
