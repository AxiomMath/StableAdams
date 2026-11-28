module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactor
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.RowEvaluation
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.DegreewiseLocalization
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactorRowEvaluation
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.AugmentationWeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.DegreewiseFree
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Row evaluation is weak for every relative category isomorphic to a free pair

Generic transport of `free_factor_hammock_row_evaluation_weak`: if `(A, U)` is
isomorphic, by mutually inverse relative functors `Ψ, Φ`, to `(Path(M ⊔ E), Path(M))`, then the
actual row evaluation `H(A, U)(x, y) ⟶ A[U⁻¹](x, y)_disc` is weak (`weak_evMap_of_iso`). The
proof is the argument of `FreeDeg.weak_evMap_deg` with the isomorphism as a parameter.
-/

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

variable {A : Type u} [Category.{u} A] (U : MorphismProperty A) [U.IsMultiplicative]
  {V : Type u} {M E : V → V → Type u}
  (Ψ : A ⥤ Cf M E) (Φ : Cf M E ⥤ A) (h1 : Ψ ⋙ Φ = 𝟭 A) (h2 : Φ ⋙ Ψ = 𝟭 _)
  (hΨ : U ≤ (WM M E).inverseImage Ψ) (hΦ : WM M E ≤ U.inverseImage Φ)

omit [U.IsMultiplicative] in
include h1 hΨ hΦ in
lemma Lpsi_Lphi_gen :
    Localization.Construction.lift (Ψ ⋙ (WM M E).Q) (inverts_of_rel _ hΨ) ⋙
      Localization.Construction.lift (Φ ⋙ U.Q) (inverts_of_rel _ hΦ) = 𝟭 _ := by
  apply Localization.Construction.uniq
  rw [← Functor.assoc, Localization.Construction.fac, Functor.assoc,
    Localization.Construction.fac, ← Functor.assoc, h1, Functor.id_comp, Functor.comp_id]

omit [U.IsMultiplicative] in
include h2 hΨ hΦ in
lemma Lphi_Lpsi_gen :
    Localization.Construction.lift (Φ ⋙ U.Q) (inverts_of_rel _ hΦ) ⋙
      Localization.Construction.lift (Ψ ⋙ (WM M E).Q) (inverts_of_rel _ hΨ) = 𝟭 _ := by
  apply Localization.Construction.uniq
  rw [← Functor.assoc, Localization.Construction.fac, Functor.assoc,
    Localization.Construction.fac, ← Functor.assoc, h2, Functor.id_comp, Functor.comp_id]

include h1 h2 hΨ hΦ in
/-- The localization bijection. -/
def locEG (x y : A) :
    (U.Q.obj x ⟶ U.Q.obj y) ≃ ((WM M E).Q.obj (Ψ.obj x) ⟶ (WM M E).Q.obj (Ψ.obj y)) :=
  Equiv.ofBijective _ (FreeResolutionHammockComparison.FreeDeg.map_bijective_of_inv _ _
    (Lpsi_Lphi_gen U Ψ Φ h1 hΨ hΦ) (Lphi_Lpsi_gen U Ψ Φ h2 hΨ hΦ) _ _)

omit [U.IsMultiplicative] in
lemma map_heq_ends {B : Type*} [Category B] {V' : MorphismProperty B} [V'.IsMultiplicative]
    (F : A ⥤ B) (hF : U ≤ V'.inverseImage F) {k : ℕ} {a b a' b' : A} (ha : a = a') (hb : b = b')
    [U.IsMultiplicative] {w : RWord U k a b} {w' : RWord U k a' b'} (h : HEq w w') :
    HEq (w.map F hF) (w'.map F hF) := by
  subst ha hb
  rw [eq_of_heq h]

include h1 h2 hΨ hΦ in
lemma homMap_bijective_gen (x y : A) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((homMap Ψ hΨ x y).app k) := by
  have e1 : ∀ {a b : A} (w : RWord U k.unop.len a b), HEq ((w.map Ψ hΨ).map Φ hΦ) w := fun w =>
    (heq_of_eq (RWord.map_map _ _ _ _ w).symm).trans ((map_heq_of_eq w (V'' := U)
      (F := Ψ ⋙ Φ) (G := 𝟭 _) (fun _ _ _ h => hΦ _ (hΨ _ h)) (fun _ _ _ h => h)
      h1).trans (heq_of_eq (RWord.map_id w)))
  have e2 : ∀ {a b : Cf M E} (w : RWord (WM M E) k.unop.len a b),
      HEq ((w.map Φ hΦ).map Ψ hΨ) w := fun w =>
    (heq_of_eq (RWord.map_map _ _ _ _ w).symm).trans ((map_heq_of_eq w (V'' := WM M E)
      (F := Φ ⋙ Ψ) (G := 𝟭 _) (fun _ _ _ h => hΨ _ (hΦ _ h)) (fun _ _ _ h => h)
      h2).trans (heq_of_eq (RWord.map_id w)))
  constructor
  · intro w w' h
    have := congrArg (fun v : RWord (WM M E) k.unop.len (Ψ.obj x) (Ψ.obj y) => v.map Φ hΦ) h
    exact eq_of_heq ((e1 w).symm.trans ((heq_of_eq this).trans (e1 w')))
  · intro v
    have hx : Φ.obj (Ψ.obj x) = x := Functor.congr_obj h1 x
    have hy : Φ.obj (Ψ.obj y) = y := Functor.congr_obj h1 y
    refine ⟨(cast (by rw [hx, hy]) (v.map Φ hΦ) : RWord U k.unop.len x y), eq_of_heq ?_⟩
    exact (map_heq_ends U Ψ hΨ hx.symm hy.symm (cast_heq _ _)).trans (e2 v)

include h1 h2 hΨ hΦ in
/-- **Row evaluation is weak on every relative category isomorphic to a free pair.** -/
theorem weak_evMap_of_iso (x y : A) : SSetW.IsWeakEquivalence (evMap U x y) := by
  have hsq : evMap U x y ≫ (discIso (locEG U Ψ Φ h1 h2 hΨ hΦ x y)).hom =
      homMap Ψ hΨ x y ≫ evMap (WM M E) (Ψ.obj x) (Ψ.obj y) := by
    ext k w
    exact (evRow_rmap Ψ hΨ 0 w).symm
  have hiso : IsIso (homMap Ψ hΨ x y) :=
    FreeResolutionHammockComparison.AugW.isIso_of_bijective_app _ (homMap_bijective_gen U Ψ Φ h1 h2 hΨ hΦ x y)
  have hw : SSetW.IsWeakEquivalence (evMap (WM M E) (Ψ.obj x) (Ψ.obj y)) :=
    free_factor_hammock_row_evaluation_weak (M := M) (E := E) (Ψ.obj x) (Ψ.obj y)
  have e : evMap U x y = homMap Ψ hΨ x y ≫ evMap (WM M E) (Ψ.obj x) (Ψ.obj y) ≫
      (discIso (locEG U Ψ Φ h1 h2 hΨ hΦ x y)).inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hw.comp (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
