module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionFormula
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Types.Monomorphisms
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.WeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.GluingLemma.MonoColimitUniverseZero
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Day products preserve levelwise weak maps

* `wedgeCocone`, `wedgeIsColimit`: an explicit coproduct of pointed simplicial sets, the pushout
  `Δ[0] ← ∐ Δ[0] → ∐ F_s` of underlying simplicial sets;
* **`discrete_colim_weak`**: a coproduct of weak based maps is weak (gluing along the monomorphism
  `∐ Δ[0] → ∐ F_s`, `StableAdams.SectionedFibrationClassification.simplicial_mono_colimit_weak_gluing`);
* **`thin_colim_weak`**: over a thin category in which every morphism is invertible, a colimit of
  objectwise weak based maps is weak (the category is equivalent to the discrete category on its
  isomorphism classes, a final functor);
* `costructuredArrow_tensor_thin`, `costructuredArrow_tensor_isIso`: the Day indexing category
  `CostructuredArrow (tensor 𝔽) (mk m)` is such a category (the block sum of bijections is
  injective on pairs);
* **`dayWhiskerRight_weak`**: for symmetric sequences, `f ▷ G` is levelwise weak whenever `f` is,
  for EVERY symmetric sequence `G` (the level is the colimit of the objectwise smashes
  `f_x ▷ G_y`, each weak by `smash_weak`).
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty Simplicial
open scoped DayFunctor MonoidalCategory.ExternalProduct

set_option linter.style.haveILetI false

namespace StableAdams.SymmetricMonoidalLocalization.StableMonoid

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp

/-! ### Coproducts of pointed simplicial sets -/

section Coproduct

variable {S : Type} (F : Discrete S ⥤ PointedSSet.{0})

/-- The coproduct of the base points. -/
noncomputable def ptLeg :
    (∐ fun _ : Discrete S => (Δ[0] : SSet.{0})) ⟶ ∐ fun s => (F.obj s).right :=
  Limits.Sigma.map fun s => (F.obj s).hom

/-- The fold of the base points. -/
noncomputable def ptCollapse : (∐ fun _ : Discrete S => (Δ[0] : SSet.{0})) ⟶ Δ[0] :=
  Sigma.desc fun _ => 𝟙 _

/-- The explicit coproduct, based at the image of the point. -/
noncomputable abbrev wedgePt : PointedSSet.{0} :=
  Under.mk (pushout.inr (ptLeg F) (ptCollapse (S := S)))

lemma wedge_leg_w (s : Discrete S) :
    (F.obj s).hom ≫ Sigma.ι (fun s => (F.obj s).right) s ≫ pushout.inl (ptLeg F) ptCollapse =
      pushout.inr (ptLeg F) (ptCollapse (S := S)) := by
  have h1 : (F.obj s).hom ≫ Sigma.ι (fun s => (F.obj s).right) s =
      Sigma.ι (fun _ : Discrete S => (Δ[0] : SSet.{0})) s ≫ ptLeg F :=
    (Limits.Sigma.ι_map (fun s => (F.obj s).hom) s).symm
  rw [reassoc_of% h1, pushout.condition, ptCollapse, Sigma.ι_desc_assoc, Category.id_comp]

/-- The explicit coproduct cocone. -/
noncomputable abbrev wedgeCocone : Cocone F where
  pt := wedgePt F
  ι :=
    { app := fun s => Under.homMk (Sigma.ι (fun s => (F.obj s).right) s ≫ pushout.inl _ _)
        (wedge_leg_w F s)
      naturality := fun s t f => by
        obtain rfl : s = t := Discrete.ext (Discrete.eq_of_hom f)
        rw [show f = 𝟙 s from Subsingleton.elim _ _, F.map_id]
        simp }

lemma wedgeCocone_ι_right (s : Discrete S) :
    ((wedgeCocone F).ι.app s).right = Sigma.ι (fun s => (F.obj s).right) s ≫
      pushout.inl (ptLeg F) (ptCollapse (S := S)) := rfl

/-- The explicit coproduct is a coproduct. -/
noncomputable def wedgeIsColimit : IsColimit (wedgeCocone F) where
  desc t := Under.homMk (pushout.desc (Sigma.desc fun s => (t.ι.app s).right) t.pt.hom (by
      refine Sigma.hom_ext _ _ fun s => ?_
      rw [ptLeg, Limits.Sigma.ι_map_assoc, Sigma.ι_desc, ptCollapse, Sigma.ι_desc_assoc,
        Category.id_comp]
      exact Under.w (t.ι.app s))) (pushout.inr_desc _ _ _)
  fac t s := by
    ext1
    erw [Under.comp_right, wedgeCocone_ι_right]
    change (_ ≫ _) ≫ pushout.desc _ _ _ = _
    rw [Category.assoc, pushout.inl_desc, Sigma.ι_desc]
  uniq t m hm := by
    ext1
    change m.right = pushout.desc _ _ _
    refine pushout.hom_ext (Sigma.hom_ext _ _ fun s => ?_) ?_
    · have h := congrArg Under.Hom.right (hm s)
      erw [Under.comp_right, wedgeCocone_ι_right, Category.assoc] at h
      erw [h]
      rw [pushout.inl_desc, Sigma.ι_desc]
    · erw [pushout.inr_desc]
      exact Under.w m

variable {F} {G : Discrete S ⥤ PointedSSet.{0}}

lemma mono_ptLeg : Mono (ptLeg F) :=
  (monomorphisms.iff _).1 (MorphismProperty.colimMap (W := monomorphisms SSet.{0}) _
    (fun s => (monomorphisms.iff _).2 (mono_of_stdSimplex_zero _)))

lemma wedge_map_right (α : F ⟶ G) :
    ((wedgeIsColimit F).map (wedgeCocone G) α).right =
      pushout.map (ptLeg F) ptCollapse (ptLeg G) ptCollapse (Limits.Sigma.map fun s => (α.app s).right)
        (𝟙 _) (𝟙 _)
        (Sigma.hom_ext _ _ fun s => by
          simp only [ptLeg, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Category.id_comp]
          rw [← Category.assoc, Under.w (α.app s)])
        (by rw [Category.comp_id, Category.id_comp]) := by
  refine pushout.hom_ext (Sigma.hom_ext _ _ fun s => ?_) ?_
  · have h := congrArg Under.Hom.right ((wedgeIsColimit F).ι_map (wedgeCocone G) α s)
    erw [Under.comp_right, Under.comp_right, wedgeCocone_ι_right, wedgeCocone_ι_right,
      Category.assoc] at h
    erw [h]
    rw [pushout.inl_desc, Limits.Sigma.ι_map_assoc]
  · simp only [pushout.map, pushout.inr_desc, Category.id_comp]
    exact Under.w ((wedgeIsColimit F).map (wedgeCocone G) α)

/-- **Coproducts of weak based maps are weak.** -/
theorem discrete_colim_weak (α : F ⟶ G) (hα : ∀ s, SSetW.IsWeakEquivalence (α.app s).right)
    {cF : Cocone F} (hF : IsColimit cF) {cG : Cocone G} (hG : IsColimit cG) :
    SSetW.IsWeakEquivalence (hF.map cG α).right := by
  haveI := mono_ptLeg (F := F)
  haveI := mono_ptLeg (F := G)
  have hw : SSetW.IsWeakEquivalence ((wedgeIsColimit F).map (wedgeCocone G) α).right := by
    rw [wedge_map_right]
    exact StableAdams.SectionedFibrationClassification.simplicial_mono_colimit_weak_gluing.1 _ _ _ _ _ _ _ _ _
      (StableAdams.SectionedFibrationClassification.simplicial_mono_colimit_weak_gluing.2.1 _ _ hα)
      (SSetW.isWeakEquivalence_of_isIso _) (SSetW.isWeakEquivalence_of_isIso _)
  let eF := hF.coconePointUniqueUpToIso (wedgeIsColimit F)
  let eG := hG.coconePointUniqueUpToIso (wedgeIsColimit G)
  have e : hF.map cG α = eF.hom ≫ (wedgeIsColimit F).map (wedgeCocone G) α ≫ eG.inv := by
    refine hF.hom_ext fun s => ?_
    rw [IsColimit.ι_map, IsColimit.comp_coconePointUniqueUpToIso_hom_assoc, IsColimit.ι_map_assoc,
      IsColimit.comp_coconePointUniqueUpToIso_inv]
  rw [e, Under.comp_right, Under.comp_right]
  haveI : IsIso eF.hom.right := (CategoryTheory.Under.forget _).map_isIso eF.hom
  haveI : IsIso eG.inv.right := (CategoryTheory.Under.forget _).map_isIso eG.inv
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hw.comp (SSetW.isWeakEquivalence_of_isIso _))

end Coproduct

/-! ### Colimits over thin groupoids -/

section Thin

variable {C : Type} [SmallCategory C]

/-- The representatives of the isomorphism classes. -/
noncomputable def repFunctor (C : Type) [SmallCategory C] :
    Discrete (Quotient (isIsomorphicSetoid C)) ⥤ C :=
  Discrete.functor fun q => q.out

lemma repFunctor_full [Quiver.IsThin C] (hiso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f) : (repFunctor C).Full where
  map_surjective {X Y} f := by
    have h : X = Y := by
      refine Discrete.ext ?_
      rw [← Quotient.out_eq X.as, ← Quotient.out_eq Y.as]
      exact Quotient.sound ⟨@asIso _ _ _ _ f (hiso f)⟩
    subst h
    exact ⟨𝟙 _, Subsingleton.elim _ _⟩

lemma repFunctor_faithful : (repFunctor C).Faithful where
  map_injective _ := Subsingleton.elim _ _

lemma repFunctor_essSurj : (repFunctor C).EssSurj where
  mem_essImage c := ⟨⟨⟦c⟧⟩, Quotient.mk_out (s := isIsomorphicSetoid C) c⟩

/-- **Colimits over thin groupoids preserve objectwise weak based maps.** -/
theorem thin_colim_weak [Quiver.IsThin C] (hiso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f) {F G : C ⥤ PointedSSet.{0}}
    (α : F ⟶ G) (hα : ∀ c, SSetW.IsWeakEquivalence (α.app c).right) {cF : Cocone F}
    (hF : IsColimit cF) {cG : Cocone G} (hG : IsColimit cG) :
    SSetW.IsWeakEquivalence (hF.map cG α).right := by
  haveI := repFunctor_full hiso
  haveI := repFunctor_faithful (C := C)
  haveI := repFunctor_essSurj (C := C)
  haveI : (repFunctor C).IsEquivalence := { }
  let ι := repFunctor C
  let hF' : IsColimit (cF.whisker ι) := (Functor.Final.isColimitWhiskerEquiv ι cF).symm hF
  let hG' : IsColimit (cG.whisker ι) := (Functor.Final.isColimitWhiskerEquiv ι cG).symm hG
  have e : hF.map cG α = hF'.map (cG.whisker ι) (Functor.whiskerLeft ι α) := by
    refine hF'.hom_ext fun s => ?_
    rw [IsColimit.ι_map]
    exact IsColimit.ι_map hF cG α (ι.obj s)
  rw [e]
  exact discrete_colim_weak _ (fun s => hα _) hF' hG'

end Thin

/-! ### The Day indexing category -/

local notation "𝔽" => FiniteBijection
local notation "𝔪" => FiniteBijection.mk

lemma finiteBijection_tensorHom_injective {a a' b b' : 𝔽} {u u' : a ⟶ a'} {v v' : b ⟶ b'}
    (h : u ⊗ₘ v = u' ⊗ₘ v') : u = u' ∧ v = v' := by
  constructor
  · apply FiniteBijection.Hom.ext
    ext i
    have := congrArg (fun w => w.toEquiv (Fin.castAdd b.len i)) h
    simp only [FiniteBijection.toEquiv_tensorHom_castAdd] at this
    exact congrArg Fin.val (Fin.castAdd_injective _ _ this)
  · apply FiniteBijection.Hom.ext
    ext i
    have := congrArg (fun w => w.toEquiv (Fin.natAdd a.len i)) h
    simp only [FiniteBijection.toEquiv_tensorHom_natAdd] at this
    exact congrArg Fin.val (Fin.natAdd_injective _ _ this)

instance costructuredArrow_tensor_thin (d : 𝔽) :
    Quiver.IsThin (CostructuredArrow (tensor 𝔽) d) := fun a b => ⟨fun u u' => by
  have hu := CostructuredArrow.w u
  have hu' := CostructuredArrow.w u'
  rw [← hu'] at hu
  have h := (cancel_mono b.hom).1 hu
  simp only [tensor_map] at h
  obtain ⟨h1, h2⟩ := finiteBijection_tensorHom_injective h
  exact CostructuredArrow.hom_ext _ _ (Prod.ext h1 h2)⟩

lemma costructuredArrow_tensor_isIso (d : 𝔽) {X Y : CostructuredArrow (tensor 𝔽) d}
    (f : X ⟶ Y) : IsIso f := by
  let g : Y ⟶ X := CostructuredArrow.homMk (inv f.left.1, inv f.left.2) (by
    have hf := CostructuredArrow.w f
    rw [← hf]
    simp only [tensor_map, ← Category.assoc]
    simp)
  exact ⟨g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-! ### Day products with an arbitrary symmetric sequence -/

/-- The objectwise smash `f_x ▷ G_y` as a map of Day indexing diagrams. -/
noncomputable def dayWhiskerNat {X Y : SymmetricSequence.{0}} (f : X ⟶ Y) (G : SymmetricSequence.{0})
    (m : ℕ) : dayDiagram X G m ⟶ dayDiagram Y G m where
  app c := f.natTrans.app c.left.1 ▷ G.functor.obj c.left.2
  naturality c c' u := by
    change (X.functor.map u.left.1 ▷ G.functor.obj c.left.2 ≫
        X.functor.obj c'.left.1 ◁ G.functor.map u.left.2) ≫ _ =
      _ ≫ (Y.functor.map u.left.1 ▷ G.functor.obj c.left.2 ≫
        Y.functor.obj c'.left.1 ◁ G.functor.map u.left.2)
    rw [Category.assoc, whisker_exchange, ← Category.assoc, ← comp_whiskerRight,
      f.natTrans.naturality, comp_whiskerRight, Category.assoc]

lemma day_whiskerRight_eq_map {X Y : SymmetricSequence.{0}} (f : X ⟶ Y)
    (G : SymmetricSequence.{0}) (m : ℕ) :
    (f ▷ G).natTrans.app (𝔪 m) =
      (dayConeAtIsColimit X G m).map (dayConeAt Y G m) (dayWhiskerNat f G m) := by
  refine (dayConeAtIsColimit X G m).hom_ext fun c => ?_
  erw [IsColimit.ι_map]
  change ((DayFunctor.η X G).app c.left ≫ (X ⊗ G).functor.map c.hom) ≫ (f ▷ G).natTrans.app (𝔪 m) =
    (f.natTrans.app c.left.1 ▷ G.functor.obj c.left.2) ≫
      (DayFunctor.η Y G).app c.left ≫ (Y ⊗ G).functor.map c.hom
  rw [Category.assoc, (f ▷ G).natTrans.naturality c.hom, ← Category.assoc]
  erw [DayFunctor.η_app_comp_whiskerRight_natTrans_app f G c.left.1 c.left.2]
  rw [Category.assoc]

/-- **Day products with any symmetric sequence preserve levelwise weak maps.** -/
theorem dayWhiskerRight_weak {X Y : SymmetricSequence.{0}} (f : X ⟶ Y)
    (hf : ∀ x : 𝔽, SSetW.IsWeakEquivalence (f.natTrans.app x).right) (G : SymmetricSequence.{0})
    (x : 𝔽) : SSetW.IsWeakEquivalence ((f ▷ G).natTrans.app x).right := by
  obtain ⟨m⟩ := x
  rw [day_whiskerRight_eq_map]
  exact thin_colim_weak (costructuredArrow_tensor_isIso _) _
    (fun c => smash_weak _ (hf _) _) (dayConeAtIsColimit X G m) (dayConeAtIsColimit Y G m)

end StableAdams.SymmetricMonoidalLocalization.StableMonoid
