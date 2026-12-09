module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.UniversalProperty
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.HammockResolution
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of `S`, `D`, `b` and `ℓ` in simplicial functors

Generic part: for a simplicial functor `F : C ⥤ C'` of simplicial categories with degreewise
markings carrying `U_n` into `U'_n` (`MarkF`):

* `SMap F = liftS (F ⋙ ℓ')`: `S(F) : S(C, U) ⥤ S(C', U')` with `ℓ ⋙ S(F) = F ⋙ ℓ'` (`SMap_l`),
  strictly functorial (`SMap_id`, `SMap_comp`);
* `DMap F`: `D(F) : D(C, U) ⥤ D(C', U')`, the degreewise word maps along `F_n` (`dApp`,
  `dApp_natural`), with `D(F) ⋙ b' = b ⋙ S(F)` (`DMap_b`).

For relative categories: a relative functor `G : (C, W) → (C', W')` gives `R(G) = rMap G`, which
carries `R_n W` into `R_n W'` (`rMap_mark`), and evaluation is natural: `ε_n ∘ R_n(G) = G ∘ ε_n`
(`evalH_homAtMap`).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock

section Generic

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] (M : DegMarking C)
  {C' : Type u} [Category.{u} C'] [SimplicialCategory C'] (M' : DegMarking C')
  {C'' : Type u} [Category.{u} C''] [SimplicialCategory C''] (M'' : DegMarking C'')

/-- A simplicial functor **carrying the marking `U_n` into `U'_n`** in every degree. -/
def MarkF (F : EnrichedFunctor SSet.{u} C C') : Prop :=
  ∀ n : ℕ, M.U n ≤ (M'.U n).inverseImage (degFun F n)

variable {M M' M''}

lemma inverts_Fl (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) :
    InvertsDeg M (F.comp SSet (lFun M')) := fun n _ _ f hf =>
  lFun_inverts M' n ((degFun F n).map f) (hF n f hf)

/-! ### `S(F)` -/

/-- **`S(F) : S(C, U) ⥤ S(C', U')`.** -/
def SMap (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) :
    EnrichedFunctor SSet.{u} (SCatM M) (SCatM M') :=
  liftS (F.comp SSet (lFun M')) (inverts_Fl F hF)

/-- **`ℓ ⋙ S(F) = F ⋙ ℓ'`.** -/
theorem SMap_l (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) :
    (lFun M).comp SSet (SMap F hF) = F.comp SSet (lFun M') :=
  restrict_liftS _ _

lemma restrictS_injective {A : Type*} [Category.{u} A] [SimplicialCategory A]
    {F₁ F₂ : EnrichedFunctor SSet.{u} (SCatM M) A} (h : restrictS M F₁ = restrictS M F₂) :
    F₁ = F₂ := by
  rw [← liftS_restrict F₁, ← liftS_restrict F₂]
  congr 1

lemma markF_id : MarkF M M (EnrichedFunctor.id SSet.{u} C) := fun _ _ _ _ h => h

lemma markF_comp {F : EnrichedFunctor SSet.{u} C C'} {G : EnrichedFunctor SSet.{u} C' C''}
    (hF : MarkF M M' F) (hG : MarkF M' M'' G) : MarkF M M'' (F.comp SSet G) :=
  fun n _ _ f hf => hG n _ (hF n f hf)

/-- **`S(1) = 1`.** -/
theorem SMap_id : SMap (EnrichedFunctor.id SSet.{u} C) (markF_id (M := M)) =
    EnrichedFunctor.id SSet (SCatM M) := by
  apply restrictS_injective
  refine (SMap_l _ _).trans ?_
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
    (Category.comp_id _).trans (Category.id_comp _)

/-- **`S(G ∘ F) = S(G) ∘ S(F)`.** -/
theorem SMap_comp (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F)
    (G : EnrichedFunctor SSet.{u} C' C'') (hG : MarkF M' M'' G) :
    SMap (F.comp SSet G) (markF_comp hF hG) = (SMap F hF).comp SSet (SMap G hG) := by
  apply restrictS_injective
  change (lFun M).comp SSet (SMap (F.comp SSet G) _) =
    (lFun M).comp SSet ((SMap F hF).comp SSet (SMap G hG))
  rw [SMap_l, comp_assoc' F G, ← comp_assoc' (lFun M) (SMap F hF), SMap_l, comp_assoc',
    SMap_l]

/-! ### `D(F)` -/

/-- `D(F)` in degree `n`: the word map along `F_n`. -/
def dApp (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) (n : ℕ) {x y : C}
    (w : RWord (M.U n) n (toDeg n x) (toDeg n y)) :
    RWord (M'.U n) n (toDeg n (F.obj x)) (toDeg n (F.obj y)) :=
  w.map (degFun F n) (hF n)

theorem dApp_natural (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) {p q : ℕ}
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {x y : C}
    (w : RWord (M.U q) q (toDeg q x) (toDeg q y)) :
    dApp F hF p (dMapM M θ w) = dMapM M' θ (dApp F hF q w) := by
  unfold dApp dMapM
  have h1 := RWord.map_restrict (degFun F q) (hF q) θ w
  have h2 := RWord.map_map (opF θ) (M.compat θ) (degFun F p) (hF p) (w.restrict θ)
  have h3 := RWord.map_map (degFun F q) (hF q) (opF θ) (M'.compat θ) (w.restrict θ)
  refine h2.symm.trans (Eq.trans ?_ (h3.trans
    (congrArg (fun v => v.map (opF θ) (M'.compat θ)) h1.symm)))
  exact eq_of_heq (map_heq_of_eq (w.restrict θ) (V'' := M'.U p) _ _ (opF_degFun F θ))

/-- **`D(F) : D(C, U) ⥤ D(C', U')`**: degreewise word maps. -/
def DMap (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) :
    EnrichedFunctor SSet.{u} (DCatM M) (DCatM M') where
  obj x := toD M' (F.obj (show C from x))
  map x y :=
    { app n := TypeCat.ofHom fun w => dApp F hF n.unop.len w
      naturality n m θ := by
        ext w
        exact dApp_natural F hF θ.unop w }
  map_id x := by
    ext n t
    exact RWord.map_nil (degFun F n.unop.len) (hF _) (toDeg _ (show C from x))
  map_comp x y z := by
    ext n p
    exact RWord.map_comp (degFun F n.unop.len) (hF _) p.1 p.2

/-- **`D(F) ⋙ b' = b ⋙ S(F)`.** -/
theorem DMap_b (F : EnrichedFunctor SSet.{u} C C') (hF : MarkF M M' F) :
    (DMap F hF).comp SSet (bFun M') = (bFun M).comp SSet (SMap F hF) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun x y =>
    (Category.comp_id _).trans (by
      ext n w
      have key : Ln (F.comp SSet (lFun M')) (inverts_Fl F hF) n.unop.len =
          Localization.Construction.lift (degFun F n.unop.len ⋙ (M'.U n.unop.len).Q)
            (inverts_of_rel _ (hF _)) ⋙ locFun (EnrichedFunctor.id SSet.{u} (SCatM M')) _ := by
        apply Localization.Construction.uniq
        rw [Localization.Construction.fac, ← Functor.assoc, Localization.Construction.fac]
        exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
          erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
      have h2 := Functor.congr_hom key (ReducedFreeAlgebraMonad.HammockPi0.evRow 0 w.1)
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h2
      exact (evRow_rmap (degFun F n.unop.len) (hF _) 0 w).trans h2.symm)

end Generic

/-! ### Relative functors of relative categories -/

section Rel

open StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat

variable {X Y : Cat.{u, u}} (W : MorphismProperty X) [W.IsMultiplicative]
  (W' : MorphismProperty Y) [W'.IsMultiplicative] (G : X ⟶ Y)
  (hG : W ≤ W'.inverseImage G.toFunctor)

include hG in
lemma FpowMap_mark (k : ℕ) : ∀ {a b : Fpow k X} (f : a ⟶ b), mark W k f →
    mark W' k ((FpowMap k G).toFunctor.map f) := by
  induction k with
  | zero => exact fun f hf => hG f hf
  | succ k ih =>
    exact fun f hf => StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat.FMap_mem (FpowMap k G).toFunctor (mark W k)
      (mark W' k) (fun _ _ g hg => ih g hg) f hf

include hG in
/-- **`R(G)` carries `R_n W` into `R_n W'`.** -/
theorem rMap_mark : MarkF (markR X W) (markR Y W') (rMap G) := fun n _ _ f hf =>
  FpowMap_mark W W' G hG (n + 1) f.1.2.2 hf

omit [W.IsMultiplicative] in
lemma heq_conj {D : Type*} [Category D] {a b a' b' : D} (h1 : a' = a) (h2 : b = b') (f : a ⟶ b) :
    HEq (eqToHom h1 ≫ f ≫ eqToHom h2) f := by
  subst h1 h2; simp

lemma heq_map_conj {D E : Type*} [Category D] [Category E] (F : D ⥤ E) {a b a' b' : D}
    (h1 : a' = a) (h2 : b = b') (f : a ⟶ b) :
    HEq (F.map (eqToHom h1 ≫ f ≫ eqToHom h2)) (F.map f) := by
  subst h1 h2; simp

/-- **Evaluation is natural**: `ε_n ∘ R_n(G) = G ∘ ε_n`. -/
lemma evalH_homAtMap {n : ℕ} {x y : X} (f : HomAt X (n + 1) x y) :
    evalH (homAtMap G (n + 1) f) = G.toFunctor.map (evalH f) := by
  obtain ⟨⟨a, b, φ⟩, rfl, rfl⟩ := f
  have e := Functor.congr_hom (congrArg Cat.Hom.toFunctor
    (StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes.FpowMap_opMap G (Fin.elim0 : Fin 0 → Fin (n + 1)))) φ
  apply eq_of_heq
  refine (heq_conj _ _ ((FpowMap (n + 1) G ≫ opMap Y Fin.elim0).toFunctor.map φ)).trans ?_
  refine (heq_of_eq e).trans ((heq_conj _ _ _).trans ?_)
  exact (heq_map_conj (FpowMap 0 G).toFunctor _ _ ((opMap X Fin.elim0).toFunctor.map φ)).symm

end Rel

end StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat
