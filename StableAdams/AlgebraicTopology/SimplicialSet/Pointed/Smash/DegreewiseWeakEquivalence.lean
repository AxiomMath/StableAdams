module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smashing with a fixed pointed simplicial set preserves weak equivalences

* `ptSub`, `wedgeSub`, `mem_wedgeSub_iff`: the basepoint subcomplex and the wedge `X ∨ Y = unionProd` in `X × Y`;
* **`isPushout_smash`**: the degreewise smash is the pushout `X × Y ← X ∨ Y → Δ[0]`;
* `ptMap` (an isomorphism), `wedgeMap`, **`wedgeMap_weak`** (gluing along Mathlib's `unionProd.isPushout`);
* **`smashMap_left_weak`**, **`smashMap_right_weak`**: `f ∧ 1` and `1 ∧ g` are weak equivalences whenever `f`, `g`
  are (gluing lemma `StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout` and `ProdWeak.weq_whiskerRight`).
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

namespace StableAdams.SectionedFibrationClassification.Bilinear

universe u

variable (X Y : PtSSet.{u})

/-- The basepoint subcomplex of a pointed simplicial set. -/
abbrev ptSub : (toSSet.obj X).Subcomplex := SSet.Subcomplex.range (basepoint X)

lemma mem_ptSub_iff {K : SimplexCategoryᵒᵖ} (z : (toSSet.obj X).obj K) :
    z ∈ (ptSub X).obj K ↔ z = (X.obj K).point := by
  constructor
  · rintro ⟨a, rfl⟩; rfl
  · intro h
    subst h
    exact ⟨(SSet.stdSimplex.isTerminalObj₀.from (toSSet.obj X)).app K (X.obj K).point, rfl⟩

/-- The wedge `X ∨ Y ⊆ X × Y` as a subcomplex. -/
abbrev wedgeSub : (toSSet.obj X ⊗ toSSet.obj Y).Subcomplex := SSet.Subcomplex.unionProd (ptSub X) (ptSub Y)

lemma mem_wedgeSub_iff {K : SimplexCategoryᵒᵖ} (p : (toSSet.obj X).obj K × (toSSet.obj Y).obj K) :
    p ∈ (wedgeSub X Y).obj K ↔ p.2 = (Y.obj K).point ∨ p.1 = (X.obj K).point :=
  (SSet.Subcomplex.mem_unionProd_iff _ _ p).trans (by rw [mem_ptSub_iff, mem_ptSub_iff])

instance subsingleton_stdSimplex_zero (K : SimplexCategoryᵒᵖ) : Subsingleton (Δ[0].obj K) := by
  obtain ⟨n⟩ := K
  refine ⟨fun a b => SSet.stdSimplex.objEquiv.injective ?_⟩
  ext i
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

lemma wedge_smashQuot : (wedgeSub X Y).ι ≫ smashQuot X Y =
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ basepoint (smash X Y) := by
  ext K ⟨p, hp⟩
  rcases (mem_wedgeSub_iff X Y p).1 hp with h | h
  · change PointedSmash.mk p.1 p.2 = (PointedSmash.obj (X.obj K) (Y.obj K)).point
    rw [h]; exact PointedSmash.mk_point_right _
  · change PointedSmash.mk p.1 p.2 = (PointedSmash.obj (X.obj K) (Y.obj K)).point
    rw [h]; exact PointedSmash.mk_point_left _

variable {X Y} in
lemma cocone_wedge (s : PushoutCocone (wedgeSub X Y).ι (SSet.stdSimplex.isTerminalObj₀.from _))
    {K : SimplexCategoryᵒᵖ} (p : (X.obj K) × (Y.obj K)) (hp : p.2 = (Y.obj K).point ∨ p.1 = (X.obj K).point) :
    s.inl.app K p = s.inr.app K ((SSet.stdSimplex.isTerminalObj₀.from (toSSet.obj X ⊗ toSSet.obj Y)).app K p) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app s.condition K) ⟨p, (mem_wedgeSub_iff X Y p).2 hp⟩

variable {X Y} in
/-- The descended map out of the smash. -/
def smashDesc (s : PushoutCocone (wedgeSub X Y).ι (SSet.stdSimplex.isTerminalObj₀.from _)) :
    toSSet.obj (smash X Y) ⟶ s.pt where
  app K := TypeCat.ofHom (Quot.lift (fun p : (X.obj K) × (Y.obj K) => s.inl.app K p) (by
    rintro p q ⟨hp, hq⟩
    rw [cocone_wedge s p (Or.symm hp), cocone_wedge s q (Or.symm hq)]
    exact congrArg _ (Subsingleton.elim _ _)))
  naturality K L θ := by
    ext z
    induction z using Quot.inductionOn with
    | h p => exact ConcreteCategory.congr_hom (s.inl.naturality θ) p

theorem isPushout_smash : IsPushout (wedgeSub X Y).ι (SSet.stdSimplex.isTerminalObj₀.from _) (smashQuot X Y)
    (basepoint (smash X Y)) :=
  .of_isColimit (PushoutCocone.IsColimit.mk (wedge_smashQuot X Y) (fun s => smashDesc s)
    (fun s => rfl) (fun s => by
      ext K a
      have : a = (SSet.stdSimplex.isTerminalObj₀.from (toSSet.obj X ⊗ toSSet.obj Y)).app K
        ((X.obj K).point, (Y.obj K).point) := Subsingleton.elim _ _
      subst this
      exact cocone_wedge s ((X.obj K).point, (Y.obj K).point) (Or.inl rfl))
    fun s m h₁ _ => by
      ext K z
      induction z using Quot.inductionOn with
      | h p => exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ K) p)

section Map

variable {X X' : PtSSet.{u}} (f : X ⟶ X') (Y : PtSSet.{u})

/-- The map of basepoint subcomplexes. -/
def ptMap : (ptSub X : SSet.{u}) ⟶ (ptSub X' : SSet.{u}) :=
  SSet.Subcomplex.lift ((ptSub X).ι ≫ toSSet.map f) (by
    rintro K _ ⟨⟨z, hz⟩, rfl⟩
    rw [mem_ptSub_iff] at hz ⊢
    change (f.app K).toFun z = _
    rw [hz]; exact (f.app K).map_point)

instance (K : SimplexCategoryᵒᵖ) : Subsingleton ((ptSub X : SSet.{u}).obj K) :=
  ⟨fun a b => Subtype.ext (((mem_ptSub_iff X a.1).1 a.2).trans ((mem_ptSub_iff X b.1).1 b.2).symm)⟩

instance (K : SimplexCategoryᵒᵖ) : IsIso ((ptMap f).app K) := by
  rw [isIso_iff_bijective]
  exact ⟨fun a b _ => Subsingleton.elim a b,
    fun _ => ⟨⟨(X.obj K).point, (mem_ptSub_iff X _).2 rfl⟩, Subsingleton.elim _ _⟩⟩

instance : IsIso (ptMap f) := NatIso.isIso_of_isIso_app _

/-- The induced map of wedges. -/
def wedgeMap : (wedgeSub X Y : SSet.{u}) ⟶ (wedgeSub X' Y : SSet.{u}) :=
  SSet.Subcomplex.lift ((wedgeSub X Y).ι ≫ (toSSet.map f ▷ toSSet.obj Y)) (by
    rintro K _ ⟨⟨p, hp⟩, rfl⟩
    have hp' := (mem_wedgeSub_iff X Y (p : (X.obj K) × (Y.obj K))).1 hp
    refine (mem_wedgeSub_iff X' Y (((f.app K).toFun p.1, p.2) : (X'.obj K) × (Y.obj K))).2 ?_
    rcases hp' with h | h
    · exact Or.inl h
    · right
      change (f.app K).toFun p.1 = _
      rw [h]; exact (f.app K).map_point)

instance mono_whiskerRight_ι_app {A B : SSet.{u}} (S : A.Subcomplex) (K : SimplexCategoryᵒᵖ) :
    Mono ((S.ι ▷ B).app K) := by
  rw [mono_iff_injective]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext h1) h2

instance mono_whiskerRight_ι {A B : SSet.{u}} (S : A.Subcomplex) : Mono (S.ι ▷ B) :=
  NatTrans.mono_of_mono_app _

theorem wedgeMap_weak (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    SSetW.IsWeakEquivalence (wedgeMap f Y) := by
  refine StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout (SSet.Subcomplex.unionProd.isPushout (ptSub X) (ptSub Y))
    (SSet.Subcomplex.unionProd.isPushout (ptSub X') (ptSub Y))
    (ptMap f ▷ _) (toSSet.map f ▷ _) (ptMap f ▷ _) (wedgeMap f Y) ?_ ?_ ?_ ?_
    (SSetW.isWeakEquivalence_of_isIso _) (StableAdams.SectionedFibrationClassification.ProdWeak.weq_whiskerRight _ _ hf)
    (SSetW.isWeakEquivalence_of_isIso _)
  · rw [← comp_whiskerRight, ← comp_whiskerRight]; rfl
  · exact whisker_exchange _ _
  · rw [← cancel_mono (wedgeSub X' Y).ι]; rfl
  · rw [← cancel_mono (wedgeSub X' Y).ι]; rfl

/-- **Smashing with a fixed pointed simplicial set preserves weak equivalences** (left factor). -/
theorem smashMap_left_weak (hf : SSetW.IsWeakEquivalence (toSSet.map f)) :
    SSetW.IsWeakEquivalence (toSSet.map (smashMap f (𝟙 Y))) := by
  refine StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout (isPushout_smash X Y) (isPushout_smash X' Y)
    (wedgeMap f Y) (toSSet.map f ▷ _) (𝟙 _) _ rfl (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
    (wedgeMap_weak f Y hf) (StableAdams.SectionedFibrationClassification.ProdWeak.weq_whiskerRight _ _ hf) (SSetW.isWeakEquivalence_id _)
  · ext K p; rfl
  · ext K a
    change PointedSmash.mk ((f.app K).toFun (X.obj K).point) ((Y.obj K).point) =
      PointedSmash.mk (X'.obj K).point (Y.obj K).point
    rw [(f.app K).map_point]

end Map

section Right

variable (X : PtSSet.{u}) {Y Y' : PtSSet.{u}} (g : Y ⟶ Y')

theorem smashBraid_braid (A B : PtSSet.{u}) : smashBraid A B ≫ smashBraid B A = 𝟙 _ :=
  NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)

instance (A B : PtSSet.{u}) : IsIso (toSSet.map (smashBraid A B)) :=
  ⟨⟨toSSet.map (smashBraid B A), by rw [← Functor.map_comp, smashBraid_braid, CategoryTheory.Functor.map_id],
    by rw [← Functor.map_comp, smashBraid_braid, CategoryTheory.Functor.map_id]⟩⟩

theorem smashMap_right_eq : smashMap (𝟙 X) g = smashBraid X Y ≫ smashMap g (𝟙 X) ≫ smashBraid Y' X :=
  NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)

/-- **Smashing with a fixed pointed simplicial set preserves weak equivalences** (right factor). -/
theorem smashMap_right_weak (hg : SSetW.IsWeakEquivalence (toSSet.map g)) :
    SSetW.IsWeakEquivalence (toSSet.map (smashMap (𝟙 X) g)) := by
  rw [smashMap_right_eq, Functor.map_comp, Functor.map_comp]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp ((smashMap_left_weak g X hg).comp
    (SSetW.isWeakEquivalence_of_isIso _))

end Right

end StableAdams.SectionedFibrationClassification.Bilinear
