module

public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.OpenSubscheme
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EtaleLocalHomeomorph
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.Faithful
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.ExistsUniqueHom
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tools for gluing algebraizations of finite coverings

Let `Z : Over Spec ℂ`, and let `f : E → Pt Z` be a finite surjective covering.

* `homeoOfOver`: a continuous bijection `φ : A → C` with `q ∘ φ = p`, where `p` and `q` are local
  homeomorphisms to a common base, is a homeomorphism;
* `opOver Z U`: the open subscheme `U ⊆ Z.left` over `Spec ℂ`, and `opIncl Z U : opOver Z U ⟶ Z`.
  `inclHomeo` identifies its points with `{x | x(pt) ∈ U}` (`isOpenEmbedding_incl`);
* `EU f U`, `fU f U`: the restriction of the covering to `U`. It is a covering
  (`isCoveringMap_fU`), surjective and with finite fibres;
* `Alg f U`: an algebraization of the restricted covering. This is a finite étale scheme-surjective
  `g : V ⟶ opOver Z U` with a homeomorphism `e : Pt V ≃ₜ EU f U` and `fU (e w) = ptFunctor.map g w`.
  `nonempty_alg_of_riemannExistence` provides one from `RiemannExistenceAffine (opOver Z U)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **A continuous bijection of local homeomorphisms over a base is a homeomorphism.** -/
def homeoOfOver {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {p : A → B} {q : C → B} (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q) (φ : A → C)
    (hφ : Continuous φ) (hbij : Function.Bijective φ) (hc : ∀ a, q (φ a) = p a) : A ≃ₜ C :=
  (Equiv.ofBijective φ hbij).toHomeomorphOfContinuousOpen hφ
    (IsLocalHomeomorph.of_comp (g := q) (f := φ)
      (by
        have : q ∘ φ = p := funext hc
        rw [this]
        exact hp) hq hφ).isOpenMap

lemma homeoOfOver_apply {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {p : A → B} {q : C → B} (hp : IsLocalHomeomorph p)
    (hq : IsLocalHomeomorph q) (φ : A → C) (hφ : Continuous φ) (hbij : Function.Bijective φ)
    (hc : ∀ a, q (φ a) = p a) (a : A) : homeoOfOver hp hq φ hφ hbij hc a = φ a := rfl

section restrict

variable (Z : Over SpecC)

/-- An open subscheme of `Z.left` over `Spec ℂ`. -/
abbrev opOver (U : Z.left.Opens) : Over SpecC := Over.mk (U.ι ≫ Z.hom)

/-- The inclusion of an open subscheme. -/
def opIncl (U : Z.left.Opens) : opOver Z U ⟶ Z := Over.homMk U.ι rfl

/-- The transition between open subschemes. -/
def opLE {U U' : Z.left.Opens} (h : U ≤ U') : opOver Z U ⟶ opOver Z U' :=
  Over.homMk (Z.left.homOfLE h) (by
    change Z.left.homOfLE h ≫ U'.ι ≫ Z.hom = U.ι ≫ Z.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

lemma opLE_opIncl {U U' : Z.left.Opens} (h : U ≤ U') : opLE Z h ≫ opIncl Z U' = opIncl Z U := by
  ext1
  exact Scheme.homOfLE_ι _ h

/-- The points of `Z` lying in `U`. -/
abbrev ptIn (U : Z.left.Opens) : Set (ptFunctor.obj Z) := {x | x.1 default ∈ U}

/-- The points of an open subscheme are the points lying in it. -/
def inclHomeo (U : Z.left.Opens) : ptFunctor.obj (opOver Z U) ≃ₜ ptIn Z U :=
  ((isOpenEmbedding_incl Z.hom U).1.toHomeomorph).trans
    (Homeomorph.setCongr (isOpenEmbedding_incl Z.hom U).2)

lemma inclHomeo_val (U : Z.left.Opens) (x : ptFunctor.obj (opOver Z U)) :
    (inclHomeo Z U x).1 = ptFunctor.map (opIncl Z U) x := rfl

variable {Z} {E : TopCat.{0}} (f : E ⟶ ptFunctor.obj Z)

/-- The restriction of `E` to an open `U`. -/
abbrev EU (U : Z.left.Opens) : TopCat.{0} := TopCat.of (f ⁻¹' ptIn Z U)

/-- The restricted covering. -/
def fU (U : Z.left.Opens) : EU f U ⟶ ptFunctor.obj (opOver Z U) :=
  TopCat.ofHom ⟨fun e => (inclHomeo Z U).symm ⟨f e.1, e.2⟩,
    (inclHomeo Z U).symm.continuous.comp ((f.hom.continuous.comp continuous_subtype_val).subtype_mk _)⟩

lemma incl_fU (U : Z.left.Opens) (e : EU f U) : ptFunctor.map (opIncl Z U) (fU f U e) = f e.1 := by
  rw [← inclHomeo_val]
  change ((inclHomeo Z U) ((inclHomeo Z U).symm ⟨f e.1, e.2⟩)).1 = _
  rw [Homeomorph.apply_symm_apply]

lemma isCoveringMap_fU (hcov : IsCoveringMap f) (U : Z.left.Opens) : IsCoveringMap (fU f U) := by
  have := (hcov.restrictPreimage (ptIn Z U)).homeomorph_comp (inclHomeo Z U).symm
  exact this

lemma surjective_fU (hsurj : Function.Surjective f) (U : Z.left.Opens) :
    Function.Surjective (fU f U) := by
  intro x
  obtain ⟨e, he⟩ := hsurj (ptFunctor.map (opIncl Z U) x)
  have hm : f e ∈ ptIn Z U := by rw [he]; exact (inclHomeo Z U x).2
  refine ⟨⟨e, hm⟩, (inclHomeo Z U).injective (Subtype.ext ?_)⟩
  change ((inclHomeo Z U) ((inclHomeo Z U).symm ⟨f e, hm⟩)).1 = _
  rw [Homeomorph.apply_symm_apply, inclHomeo_val]
  exact he

lemma finite_fU (hfin : ∀ z, (f ⁻¹' {z}).Finite) (U : Z.left.Opens) (x) :
    (fU f U ⁻¹' {x}).Finite := by
  refine ((hfin (ptFunctor.map (opIncl Z U) x)).preimage Subtype.val_injective.injOn).subset ?_
  intro e he
  change f e.1 = _
  rw [← incl_fU]
  exact congrArg _ he

/-- **An algebraization of the restricted covering over `U`.** -/
structure Alg (U : Z.left.Opens) where
  /-- The finite étale cover. -/
  V : Over SpecC
  /-- Its map to `U`. -/
  g : V ⟶ opOver Z U
  isFinite : IsFinite g.left
  etale : Etale g.left
  surjective : Surjective g.left
  /-- The homeomorphism of points. -/
  e : ptFunctor.obj V ≃ₜ EU f U
  comm : ∀ w, fU f U (e w) = ptFunctor.map g w

attribute [instance] Alg.isFinite Alg.etale Alg.surjective

lemma nonempty_alg_of_riemannExistence (hcov : IsCoveringMap f) (hsurj : Function.Surjective f)
    (hfin : ∀ z, (f ⁻¹' {z}).Finite) (U : Z.left.Opens) (h : RiemannExistenceAffine (opOver Z U)) :
    Nonempty (Alg f U) := by
  obtain ⟨W, g, h1, h2, h3, e, he⟩ :=
    h (EU f U) (fU f U) (isCoveringMap_fU f hcov U) (surjective_fU f hsurj U) (finite_fU f hfin U)
  exact ⟨⟨W, g, h1, h2, h3, e, he⟩⟩

end restrict

lemma ptMap_val {A B : Over SpecC} (q : A ⟶ B) (x : ptFunctor.obj A) :
    (ptFunctor.map q x).1 = x.1 ≫ q.left := rfl

lemma opLE_incl {Z : Over SpecC} {U U' : Z.left.Opens} (h : U ≤ U') (x : ptFunctor.obj (opOver Z U)) :
    ptFunctor.map (opIncl Z U') (ptFunctor.map (opLE Z h) x) = ptFunctor.map (opIncl Z U) x := by
  rw [← opLE_opIncl Z h, Functor.map_comp]
  rfl

lemma opIncl_injective {Z : Over SpecC} (U : Z.left.Opens) :
    Function.Injective (ptFunctor.map (opIncl Z U)) := fun _ _ h =>
  Subtype.ext ((cancel_mono U.ι).1 (congrArg Subtype.val h))

section restrictAlg

variable {Z : Over SpecC} {E : TopCat.{0}} (f : E ⟶ ptFunctor.obj Z) (hcov : IsCoveringMap f)
  {U O : Z.left.Opens} (hUO : U ≤ O) (a : Alg f O)

/-- The restricted cover `a.V ×_O U`. -/
abbrev resV : Over SpecC :=
  Over.mk (pullback.snd a.g.left (opLE Z hUO).left ≫ (opOver Z U).hom)

/-- Its map to `U`. -/
def resG : resV f hUO a ⟶ opOver Z U := Over.homMk (pullback.snd a.g.left (opLE Z hUO).left) rfl

/-- Its map to `a.V`. -/
def resFst : resV f hUO a ⟶ a.V :=
  Over.homMk (pullback.fst a.g.left (opLE Z hUO).left) (by
    change pullback.fst _ _ ≫ a.V.hom = pullback.snd _ _ ≫ (opOver Z U).hom
    rw [← Over.w a.g, ← Category.assoc, pullback.condition, Category.assoc, Over.w (opLE Z hUO)])

lemma resFst_g : resFst f hUO a ≫ a.g = resG f hUO a ≫ opLE Z hUO := by
  ext1
  exact pullback.condition

instance : IsFinite (resG f hUO a).left := by
  change IsFinite (pullback.snd _ _); infer_instance

instance : Etale (resG f hUO a).left := by
  change Etale (pullback.snd _ _); infer_instance

instance : Surjective (resG f hUO a).left := by
  change Surjective (pullback.snd _ _); infer_instance

lemma f_e_mem (v : ptFunctor.obj (resV f hUO a)) :
    f (a.e (ptFunctor.map (resFst f hUO a) v)).1 =
      ptFunctor.map (opIncl Z U) (ptFunctor.map (resG f hUO a) v) := by
  rw [← incl_fU, a.comm, ← opLE_incl hUO]
  congr 1
  change ptFunctor.map (resFst f hUO a ≫ a.g) v = _
  rw [resFst_g, Functor.map_comp]
  rfl

/-- The point map of the restricted cover. -/
def resPt (v : ptFunctor.obj (resV f hUO a)) : EU f U :=
  ⟨(a.e (ptFunctor.map (resFst f hUO a) v)).1, by
    change f _ ∈ ptIn Z U
    rw [f_e_mem]
    exact (inclHomeo Z U _).2⟩

lemma resPt_val (v : ptFunctor.obj (resV f hUO a)) :
    (resPt f hUO a v).1 = (a.e (ptFunctor.map (resFst f hUO a) v)).1 := rfl

lemma fU_resPt (v : ptFunctor.obj (resV f hUO a)) :
    fU f U (resPt f hUO a v) = ptFunctor.map (resG f hUO a) v := by
  apply opIncl_injective U
  rw [incl_fU, resPt_val, f_e_mem]

lemma continuous_resPt : Continuous (resPt f hUO a) :=
  (continuous_subtype_val.comp (a.e.continuous.comp (ptFunctor.map (resFst f hUO a)).hom.continuous)).subtype_mk _

lemma bijective_resPt : Function.Bijective (resPt f hUO a) := by
  constructor
  · intro v v' h
    have h0 := congrArg Subtype.val h
    rw [resPt_val, resPt_val] at h0
    have h1 : ptFunctor.map (resFst f hUO a) v = ptFunctor.map (resFst f hUO a) v' :=
      a.e.injective (Subtype.val_injective h0)
    have h2 : ptFunctor.map (resG f hUO a) v = ptFunctor.map (resG f hUO a) v' := by
      rw [← fU_resPt, ← fU_resPt, h]
    apply Subtype.ext
    apply pullback.hom_ext
    · exact congrArg Subtype.val h1
    · exact congrArg Subtype.val h2
  · intro x
    have hxO : f x.1 ∈ ptIn Z O := by
      have hx := x.2
      change (f x.1).1 default ∈ U at hx
      exact hUO hx
    let x' : EU f O := ⟨x.1, hxO⟩
    let p := a.e.symm x'
    let u := fU f U x
    have hpu : p.1 ≫ a.g.left = u.1 ≫ (opLE Z hUO).left := by
      have : ptFunctor.map a.g p = ptFunctor.map (opLE Z hUO) u := by
        apply opIncl_injective O
        rw [← a.comm]
        change ptFunctor.map (opIncl Z O) (fU f O (a.e (a.e.symm x'))) = _
        rw [Homeomorph.apply_symm_apply, incl_fU, opLE_incl, incl_fU]
      exact congrArg Subtype.val this
    let v : ptFunctor.obj (resV f hUO a) := ⟨pullback.lift p.1 u.1 hpu, by
      change pullback.lift p.1 u.1 hpu ≫ pullback.snd _ _ ≫ (opOver Z U).hom = 𝟙 _
      rw [pullback.lift_snd_assoc]
      exact u.2⟩
    refine ⟨v, Subtype.ext ?_⟩
    rw [resPt_val]
    have : ptFunctor.map (resFst f hUO a) v = p := Subtype.ext (pullback.lift_fst _ _ _)
    rw [this, Homeomorph.apply_symm_apply]

/-- **The restriction of an algebraization to a smaller open.** -/
def restrictAlg : Alg f U where
  V := resV f hUO a
  g := resG f hUO a
  isFinite := inferInstance
  etale := inferInstance
  surjective := inferInstance
  e := homeoOfOver (isLocalHomeomorph_ptFunctor_map (resG f hUO a))
    (isCoveringMap_fU f hcov U).isLocalHomeomorph (resPt f hUO a) (continuous_resPt f hUO a)
    (bijective_resPt f hUO a) (fU_resPt f hUO a)
  comm := fU_resPt f hUO a

lemma restrictAlg_e_val (v) : ((restrictAlg f hcov hUO a).e v).1 =
    (a.e (ptFunctor.map (resFst f hUO a) v)).1 := rfl

end restrictAlg

section trans

variable {Z : Over SpecC} {E : TopCat.{0}} (f : E ⟶ ptFunctor.obj Z) (hcov : IsCoveringMap f)

lemma opLE_rfl (U : Z.left.Opens) : opLE Z (le_refl U) = 𝟙 _ := by
  ext1
  exact Scheme.homOfLE_rfl _ U

lemma opLE_comp {U U' U'' : Z.left.Opens} (h : U ≤ U') (h' : U' ≤ U'') :
    opLE Z h ≫ opLE Z h' = opLE Z (h.trans h') := by
  ext1
  exact Scheme.homOfLE_homOfLE _ h h'

/-- **A transition between algebraizations** over `U ≤ U'`: a morphism of covers over the inclusion
inducing the inclusion `E_U ⊆ E_{U'}` on points. -/
def IsTrans {U U' : Z.left.Opens} (h : U ≤ U') (a : Alg f U) (a' : Alg f U') (τ : a.V ⟶ a'.V) :
    Prop :=
  τ ≫ a'.g = a.g ≫ opLE Z h ∧ ∀ w, (a'.e (ptFunctor.map τ w)).1 = (a.e w).1

lemma isTrans_id (U : Z.left.Opens) (a : Alg f U) : IsTrans f (le_refl U) a a (𝟙 _) := by
  refine ⟨by rw [opLE_rfl, Category.id_comp, Category.comp_id], fun w => ?_⟩
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma isTrans_comp {U U' U'' : Z.left.Opens} {h : U ≤ U'} {h' : U' ≤ U''} {a : Alg f U}
    {a' : Alg f U'} {a'' : Alg f U''} {τ : a.V ⟶ a'.V} {τ' : a'.V ⟶ a''.V}
    (hτ : IsTrans f h a a' τ) (hτ' : IsTrans f h' a' a'' τ') :
    IsTrans f (h.trans h') a a'' (τ ≫ τ') := by
  refine ⟨?_, fun w => ?_⟩
  · rw [Category.assoc, hτ'.1, ← Category.assoc, hτ.1, Category.assoc, opLE_comp]
  · rw [Functor.map_comp]
    exact (hτ'.2 _).trans (hτ.2 w)

variable [LocallyOfFiniteType Z.hom]

instance (U : Z.left.Opens) : LocallyOfFiniteType (opOver Z U).hom := by
  change LocallyOfFiniteType (U.ι ≫ Z.hom); infer_instance

lemma lft_alg {U : Z.left.Opens} (a : Alg f U) : LocallyOfFiniteType a.V.hom := by
  rw [← Over.w a.g]; infer_instance

/-- **Transitions are unique** (faithfulness on étale separated covers). -/
lemma isTrans_unique {U U' : Z.left.Opens} {h : U ≤ U'} {a : Alg f U} {a' : Alg f U'}
    {τ₁ τ₂ : a.V ⟶ a'.V} (h₁ : IsTrans f h a a' τ₁) (h₂ : IsTrans f h a a' τ₂) : τ₁ = τ₂ := by
  have := lft_alg f a
  refine eq_of_ptFunctor_map_eq a'.g (h₁.1.trans h₂.1.symm) fun w => ?_
  apply a'.e.injective
  apply Subtype.val_injective
  rw [h₁.2, h₂.2]

variable {U U' : Z.left.Opens} (hU : IsAffineOpen U) (h : U ≤ U') (a : Alg f U) (a' : Alg f U')

include hU in
/-- Full faithfulness over the affine open `U`, for algebraizations of the same restriction. -/
lemma exists_hom_alg (b : Alg f U) :
    ∃ u : a.V ⟶ b.V, u ≫ b.g = a.g ∧ ∀ w, b.e (ptFunctor.map u w) = a.e w := by
  have : IsAffine (opOver Z U).left := hU
  obtain ⟨u, ⟨hu, hua⟩, -⟩ := existsUnique_overHom_of_continuous_affine a.g b.g
    (fun w => b.e.symm (a.e w)) (b.e.symm.continuous.comp a.e.continuous) (fun w => by
      rw [← b.comm, Homeomorph.apply_symm_apply, a.comm])
  exact ⟨u, hu, fun w => by rw [hua, Homeomorph.apply_symm_apply]⟩

include hU in
lemma isIso_hom_alg (b : Alg f U) (u : a.V ⟶ b.V) (hu : u ≫ b.g = a.g)
    (hue : ∀ w, b.e (ptFunctor.map u w) = a.e w) : IsIso u := by
  obtain ⟨u', hu', hue'⟩ := exists_hom_alg f hU b a
  have hlft := lft_alg f a
  have hlft' := lft_alg f b
  refine ⟨u', ?_, ?_⟩
  · refine eq_of_ptFunctor_map_eq a.g (by rw [Category.assoc, hu', hu, Category.id_comp])
      fun w => a.e.injective ?_
    rw [Functor.map_comp]
    change a.e (ptFunctor.map u' (ptFunctor.map u w)) = a.e (ptFunctor.map (𝟙 a.V) w)
    rw [hue', hue, CategoryTheory.Functor.map_id]
    rfl
  · refine eq_of_ptFunctor_map_eq b.g (by rw [Category.assoc, hu, hu', Category.id_comp])
      fun w => b.e.injective ?_
    rw [Functor.map_comp]
    change b.e (ptFunctor.map u (ptFunctor.map u' w)) = b.e (ptFunctor.map (𝟙 b.V) w)
    rw [hue, hue', CategoryTheory.Functor.map_id]
    rfl

include hcov hU in
/-- **Existence of transitions**, with the cartesian square. -/
theorem exists_trans : ∃ τ : a.V ⟶ a'.V, IsTrans f h a a' τ ∧
    IsPullback τ.left a.g.left a'.g.left (opLE Z h).left := by
  obtain ⟨u₀, hu₀, hue₀⟩ := exists_hom_alg f hU a (restrictAlg f hcov h a')
  let u : a.V ⟶ resV f h a' := u₀
  have hu : u ≫ resG f h a' = a.g := hu₀
  have hue : ∀ w, (a'.e (ptFunctor.map (resFst f h a') (ptFunctor.map u w))).1 = (a.e w).1 :=
    fun w => (restrictAlg_e_val f hcov h a' _).symm.trans (congrArg Subtype.val (hue₀ w))
  have hiso : IsIso u := isIso_hom_alg f hU a (restrictAlg f hcov h a') u₀ hu₀ hue₀
  have hisoL : IsIso u.left := (Over.forget SpecC).map_isIso u
  refine ⟨u ≫ resFst f h a', ⟨?_, fun w => ?_⟩, ?_⟩
  · rw [Category.assoc, resFst_g, ← Category.assoc, hu]
  · rw [Functor.map_comp]
    exact hue w
  · have hP := IsPullback.of_hasPullback a'.g.left (opLE Z h).left
    have hu1 : u.left ≫ pullback.snd a'.g.left (opLE Z h).left = a.g.left :=
      congrArg Over.Hom.left hu
    refine hP.of_iso (asIso u.left).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv]
      change _ = inv u.left ≫ u.left ≫ pullback.fst _ _
      rw [IsIso.inv_hom_id_assoc]
    · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, ← hu1, IsIso.inv_hom_id_assoc]
    · simp
    · simp

end trans

end Artin

end StableAdams.EtaleHomotopyType
