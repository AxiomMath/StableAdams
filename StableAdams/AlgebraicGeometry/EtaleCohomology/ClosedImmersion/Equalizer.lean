/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.StalkMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.StalkCriterion

@[expose] public section

/-!
# Equalizer shrinking along closed immersions

Condition (2) of the cofinality criterion `isIso_stalkMap_of_exists` for a closed immersion `f : X ⟶ Y`. Let
`(W, w)` be an étale neighbourhood of `ȳ = f ∘ x̄`, and let `g, g' : W ×_Y X ⟶ V` be maps of
étale `X`-schemes that agree at the point `(w, x̄)`. Then some open neighbourhood `W' ⊆ W` of the
point satisfies `g|_{W' ×_Y X} = g'|_{W' ×_Y X}` (**`closedImmersion_equalize`**).
Hence `isIso_stalkMap_closedImmersion_of_lift`: for closed immersions, the stalk formula needs only
the lifting of étale neighbourhoods.

Proof. The locus `E ⊆ W ×_Y X` where `g = g'` is the pullback of the diagonal of the étale map
`V ⟶ X`. That diagonal is an open immersion, so `E` is open, and it contains the point. Its
complement is closed in `W ×_Y X`, so its image is closed in `W`, since `W ×_Y X ⟶ W` is a closed
immersion. Take `W'` to be the complement of that image.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {X Y : Scheme.{u}} {f : X ⟶ Y} [IsClosedImmersion f] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] {yb : Spec (.of Ω) ⟶ Y}

lemma scheme_comp_apply {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (x : A) :
    (a ≫ b) x = b (a x) := rfl

/-- **Equalizer shrinking along a closed immersion** (condition (2) of
`isIso_stalkMap_of_exists`). -/
theorem closedImmersion_equalize (xb : FibPt f yb) (W : Y.Etale)
    (w : (Y.pointSmallEtale yb).fiber.obj W) (V : X.Etale) (g g' : (etPull f).obj W ⟶ V)
    (hgg : (X.pointSmallEtale xb.1).fiber.map g (liftPt xb w) =
      (X.pointSmallEtale xb.1).fiber.map g' (liftPt xb w)) :
    ∃ (W' : Y.Etale) (w' : (Y.pointSmallEtale yb).fiber.obj W') (t : W' ⟶ W),
      (Y.pointSmallEtale yb).fiber.map t w' = w ∧
        (etPull f).map t ≫ g = (etPull f).map t ≫ g' := by
  -- the equalizer `E` as an open subscheme of `T = W ×_Y X`
  let p : pullback W.hom f ⟶ W.left := pullback.fst W.hom f
  have hgV : g.left ≫ V.hom = g'.left ≫ V.hom :=
    (MorphismProperty.Over.w g).trans (MorphismProperty.Over.w g').symm
  let d : pullback W.hom f ⟶ pullback V.hom V.hom := pullback.lift g.left g'.left hgV
  have l1 : d ≫ pullback.fst V.hom V.hom = g.left := pullback.lift_fst _ _ _
  have l2 : d ≫ pullback.snd V.hom V.hom = g'.left := pullback.lift_snd _ _ _
  let ιE := pullback.snd (pullback.diagonal V.hom) d
  have hE : ιE ≫ g.left = ιE ≫ g'.left := by
    have c := pullback.condition (f := pullback.diagonal V.hom) (g := d)
    have c1 := congrArg (· ≫ pullback.fst V.hom V.hom) c
    have c2 := congrArg (· ≫ pullback.snd V.hom V.hom) c
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id]
      at c1 c2
    exact (congrArg (ιE ≫ ·) l1).symm.trans ((c1.symm.trans c2).trans (congrArg (ιE ≫ ·) l2))
  -- the point lies in `E`
  let t0 : Spec (.of Ω) ⟶ pullback W.hom f := (liftPt xb w).left
  have ht0 : t0 ≫ g.left = t0 ≫ g'.left :=
    congrArg (fun φ : CategoryTheory.Over.mk xb.1 ⟶ (Scheme.Etale.forget X).obj V => φ.left) hgg
  let w0 : CategoryTheory.Over.mk yb ⟶ (Scheme.Etale.forget Y).obj W := w
  have hp0 : t0 ≫ p = w0.left := pullback.lift_fst _ _ _
  let e0 : Spec (.of Ω) ⟶ pullback (pullback.diagonal V.hom) d :=
    pullback.lift (t0 ≫ g.left) t0 (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
        exact (congrArg (t0 ≫ ·) l1).symm
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        exact ht0.trans (congrArg (t0 ≫ ·) l2).symm)
  have he0 : e0 ≫ ιE = t0 := pullback.lift_snd _ _ _
  have ht0E : ∀ y, t0 y ∈ Set.range ιE := fun y =>
    ⟨e0 y, by rw [← scheme_comp_apply, he0]⟩
  -- the closed set `K = p (T \ E)` and the open neighbourhood `U = W \ K`
  let K : Set W.left := p '' (Set.range ιE)ᶜ
  have hK : IsClosed K :=
    p.isClosedEmbedding.isClosedMap _ ιE.isOpenEmbedding.isOpen_range.isClosed_compl
  let U : W.left.Opens := ⟨Kᶜ, hK.isOpen_compl⟩
  have hwU : Set.range w0.left ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    have hmem : w0.left y ∈ Kᶜ := by
      rintro ⟨c, hc, hpc⟩
      apply hc
      have : c = t0 y := p.isClosedEmbedding.injective
        (hpc.trans (congrArg (fun φ => φ y) hp0).symm)
      rw [this]
      exact ht0E y
    exact ⟨⟨_, hmem⟩, rfl⟩
  let W' : Y.Etale := MorphismProperty.Over.mk ⊤ (U.ι ≫ W.hom)
    (inferInstance : Etale (U.ι ≫ W.hom))
  let t : W' ⟶ W := MorphismProperty.Over.homMk U.ι rfl
  let wl : Spec (.of Ω) ⟶ U := IsOpenImmersion.lift U.ι w0.left hwU
  have hwl : wl ≫ U.ι = w0.left := IsOpenImmersion.lift_fac _ _ _
  let w' : (Y.pointSmallEtale yb).fiber.obj W' :=
    CategoryTheory.Over.homMk wl (by
      change wl ≫ U.ι ≫ W.hom = yb
      rw [← Category.assoc, hwl]
      exact CategoryTheory.Over.w w0)
  refine ⟨W', w', t, CategoryTheory.Over.OverMorphism.ext hwl, ?_⟩
  -- the restriction to `W' ×_Y X` lands in `E`
  let m := ((etPull f).map t).left
  have hm : m ≫ p = pullback.fst (U.ι ≫ W.hom) f ≫ U.ι := by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    exact pullback.lift_fst _ _ _
  have hmE : Set.range m ⊆ Set.range ιE := by
    rintro _ ⟨y, rfl⟩
    by_contra hy
    have hK' : p (m y) ∈ K := ⟨m y, hy, rfl⟩
    have e : p (m y) = U.ι (pullback.fst (U.ι ≫ W.hom) f y) := congrArg (fun φ => φ y) hm
    have h3 : U.ι (pullback.fst (U.ι ≫ W.hom) f y) ∈ (U : Set W.left) :=
      (Scheme.Opens.range_ι U) ▸ Set.mem_range_self _
    have hU : p (m y) ∈ (U : Set W.left) := e ▸ h3
    exact hU hK'
  apply MorphismProperty.Over.Hom.ext
  change m ≫ g.left = m ≫ g'.left
  let L := IsOpenImmersion.lift ιE m hmE
  have hL : L ≫ ιE = m := IsOpenImmersion.lift_fac ιE m hmE
  exact (congrArg (· ≫ g.left) hL.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (L ≫ ·) hE).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g'.left) hL))))

/-- **For a closed immersion, the stalk comparison `(f_* F)_ȳ ⟶ F_x̄` is an isomorphism as soon as
étale neighbourhoods lift** (condition (1)). Condition (2) is `closedImmersion_equalize`. -/
theorem isIso_stalkMap_closedImmersion_of_lift (A : Type*) [Category A]
    [HasColimitsOfSize.{u, u} A] (xb : FibPt f yb)
    (h₁ : ∀ (V : X.Etale) (v : (X.pointSmallEtale xb.1).fiber.obj V),
      ∃ (W : Y.Etale) (w : (Y.pointSmallEtale yb).fiber.obj W) (g : (etPull f).obj W ⟶ V),
        (X.pointSmallEtale xb.1).fiber.map g (liftPt xb w) = v)
    (F : Sheaf X.smallEtaleTopology A) : IsIso (stalkMap A xb F) :=
  isIso_stalkMap_of_exists A xb h₁ (fun W w V g g' h => closedImmersion_equalize xb W w V g g' h) F

end Constructible

end StableAdams.EtaleHomotopyType
