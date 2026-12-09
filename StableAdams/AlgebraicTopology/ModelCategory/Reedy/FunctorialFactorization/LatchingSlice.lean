


module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DirectCategory
public import Mathlib.Data.Finset.Attr
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DegreeExtension

@[expose] public section

/-!
# Relative arrows of latching and matching slices

For a Reedy object `x` and `a : s → x` in its latching index, the incoming nonidentity arrows of
`a` are exactly the nonidentity direct maps into `s`; this identifies the latching object of the
restricted diagram at `a` with `L_s`, and its relative latching map with `λ_s(f)`. Dually for
matching indices. Hence a lifting class containing the lower relative arrows contains `L_x f`
(resp. `M_x f`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

section PushoutIso

variable {X₀ L L' M M' Y : C} {ℓ : L ⟶ X₀} {k : L ⟶ L'} {ℓ' : M ⟶ X₀} {k' : M ⟶ M'}
  (e : L ≅ M) (e' : L' ≅ M') (h₁ : e.hom ≫ ℓ' = ℓ) (h₂ : e.hom ≫ k' = k ≫ e'.hom)

/-- Pushouts of isomorphic spans with the same first leg are isomorphic. -/
noncomputable def pushoutIso : pushout ℓ k ≅ pushout ℓ' k' where
  hom := pushout.desc (pushout.inl _ _) (e'.hom ≫ pushout.inr _ _) (by
    rw [← h₁, Category.assoc, pushout.condition, ← Category.assoc, h₂, Category.assoc])
  inv := pushout.desc (pushout.inl _ _) (e'.inv ≫ pushout.inr _ _) (by
    have : ℓ' = e.inv ≫ ℓ := by rw [← h₁, Iso.inv_hom_id_assoc]
    have h₃ : k' = e.inv ≫ k ≫ e'.hom := by rw [← h₂, Iso.inv_hom_id_assoc]
    rw [this, Category.assoc, pushout.condition, h₃]
    simp)
  hom_inv_id := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, pushout.inl_desc, Category.comp_id]
    · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, Iso.hom_inv_id_assoc,
        Category.comp_id]
  inv_hom_id := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, pushout.inl_desc, Category.comp_id]
    · rw [pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc, Iso.inv_hom_id_assoc,
        Category.comp_id]

/-- The induced isomorphism of arrows out of isomorphic pushouts. -/
noncomputable def pushoutArrowIso {d : pushout ℓ k ⟶ Y} {d' : pushout ℓ' k' ⟶ Y}
    (hl : pushout.inl _ _ ≫ d = pushout.inl _ _ ≫ d') (hr : pushout.inr _ _ ≫ d = e'.hom ≫ pushout.inr _ _ ≫ d') :
    Arrow.mk d ≅ Arrow.mk d' :=
  Arrow.isoMk (f := Arrow.mk d) (g := Arrow.mk d') (pushoutIso e e' h₁ h₂) (Iso.refl Y) (by
  change (pushoutIso e e' h₁ h₂).hom ≫ d' = d ≫ 𝟙 _
  rw [Category.comp_id]
  refine pushout.hom_ext ?_ ?_
  · change pushout.inl _ _ ≫ pushout.desc _ _ _ ≫ d' = pushout.inl _ _ ≫ d
    rw [pushout.inl_desc_assoc, hl]
  · change pushout.inr _ _ ≫ pushout.desc _ _ _ ≫ d' = pushout.inr _ _ ≫ d
    rw [pushout.inr_desc_assoc, Category.assoc, hr])

end PushoutIso

section PullbackIso

variable {X₀ L L' M M' Y : C} {m : X₀ ⟶ L} {k : L' ⟶ L} {m' : X₀ ⟶ M} {k' : M' ⟶ M}
  (e : L ≅ M) (e' : L' ≅ M') (h₁ : m ≫ e.hom = m') (h₂ : k ≫ e.hom = e'.hom ≫ k')

/-- Pullbacks of isomorphic cospans with the same first leg are isomorphic. -/
noncomputable def pullbackIso : pullback m k ≅ pullback m' k' where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e'.hom) (by
    rw [← h₁, ← Category.assoc, pullback.condition, Category.assoc, h₂, Category.assoc])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ e'.inv) (by
    have : m = m' ≫ e.inv := by rw [← h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h₃ : k = e'.hom ≫ k' ≫ e.inv := by
      rw [← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [this, ← Category.assoc, pullback.condition, h₃]
    simp)
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The induced isomorphism of arrows into isomorphic pullbacks. -/
noncomputable def pullbackArrowIso {d : Y ⟶ pullback m k} {d' : Y ⟶ pullback m' k'}
    (hf : d ≫ pullback.fst _ _ = d' ≫ pullback.fst _ _)
    (hs : d ≫ pullback.snd _ _ ≫ e'.hom = d' ≫ pullback.snd _ _) : Arrow.mk d ≅ Arrow.mk d' :=
  Arrow.isoMk (f := Arrow.mk d) (g := Arrow.mk d') (Iso.refl Y) (pullbackIso e e' h₁ h₂) (by
  change 𝟙 _ ≫ d' = d ≫ (pullbackIso e e' h₁ h₂).hom
  rw [Category.id_comp]
  refine pullback.hom_ext ?_ ?_
  · change d' ≫ pullback.fst _ _ = (d ≫ pullback.lift _ _ _) ≫ pullback.fst _ _
    rw [Category.assoc, pullback.lift_fst, hf]
  · change d' ≫ pullback.snd _ _ = (d ≫ pullback.lift _ _ _) ≫ pullback.snd _ _
    rw [Category.assoc, pullback.lift_snd, ← hs])

end PullbackIso

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

section Latch

variable (x : R)

/-- The forgetful functor from the latching index of `x`. -/
@[simps]
def latchForget : LatchObj W₂ x ⥤ R where
  obj a := a.src
  map g := g.hom

variable {x} (a : LatchObj W₂ x)

/-- An incoming nonidentity arrow of `a` gives a nonidentity direct map into `a.src`. -/
def sliceDown (c : LatchObj (⊤ : MorphismProperty (LatchObj W₂ x)) a) : LatchObj W₂ a.src :=
  ⟨c.src.src, c.hom.hom, c.hom.dir, fun h => c.ne (LatchObj.identities_of_hom h)⟩

variable {r} in
/-- A nonidentity direct map into `a.src` gives an incoming nonidentity arrow of `a`. -/
def sliceUp (d : LatchObj W₂ a.src) : LatchObj (⊤ : MorphismProperty (LatchObj W₂ x)) a :=
  ⟨⟨d.src, d.hom ≫ a.hom, W₂.comp_mem _ _ d.dir a.dir,
      not_identities_of_deg_ne r (by have := r.lt₂ _ d.dir d.ne; have := r.lt₂ _ a.dir a.ne; omega)⟩,
    ⟨d.hom, d.dir, rfl⟩, trivial, fun h => d.ne (LatchObj.hom_identities h)⟩

variable (F G : R ⥤ C) (f : F ⟶ G)

/-- The latching objects of `F` at `a.src` and of the restricted diagram at `a` agree. -/
noncomputable def sliceLatchIso :
    latchF r F a.src ≅ latchF (latchReedy r x) (latchForget x ⋙ F) a where
  hom := colimit.desc _ ⟨_,
    { app := fun d => colimit.ι (latchDiag (latchReedy r x) le_rfl ⋙
          restr (latchReedy r x) (latchForget x ⋙ F) ((latchReedy r x).deg a)) (sliceUp (r := r) a d)
      naturality := fun d d' g => by
        refine (colimit.w (latchDiag (latchReedy r x) le_rfl ⋙
          restr (latchReedy r x) (latchForget x ⋙ F) ((latchReedy r x).deg a))
          (⟨⟨g.hom, g.dir, by simp [sliceUp, ← g.w]⟩, trivial, LatchHom.ext g.w⟩ :
            sliceUp (r := r) a d ⟶ sliceUp (r := r) a d')).trans ?_
        exact (Category.comp_id _).symm }⟩
  inv := colimit.desc _ ⟨_,
    { app := fun c => colimit.ι (latchDiag r le_rfl ⋙ restr r F (r.deg a.src)) (sliceDown a c)
      naturality := fun c c' g => by
        refine (colimit.w (latchDiag r le_rfl ⋙ restr r F (r.deg a.src))
          (⟨g.hom.hom, g.hom.dir, congrArg LatchHom.hom g.w⟩ :
            sliceDown a c ⟶ sliceDown a c')).trans ?_
        exact (Category.comp_id _).symm }⟩
  hom_inv_id := by
    refine colimit.hom_ext fun d => ?_
    erw [colimit.ι_desc_assoc, colimit.ι_desc, Category.comp_id]
    rfl
  inv_hom_id := by
    refine colimit.hom_ext fun c => ?_
    erw [colimit.ι_desc_assoc, colimit.ι_desc, Category.comp_id]
    refine Eq.trans ?_ (colimit.w (latchDiag (latchReedy r x) le_rfl ⋙
      restr (latchReedy r x) (latchForget x ⋙ F) ((latchReedy r x).deg a))
      (⟨⟨𝟙 _, W₂.id_mem _, (Category.id_comp _).trans c.hom.w⟩, trivial,
        LatchHom.ext (Category.id_comp _)⟩ : c ⟶ sliceUp (r := r) a (sliceDown a c)))
    change _ = F.map (𝟙 _) ≫ _
    rw [F.map_id]
    erw [Category.id_comp]

@[reassoc (attr := simp)]
lemma ι_sliceLatchIso_hom (d : LatchObj W₂ a.src) :
    colimit.ι (latchDiag r le_rfl ⋙ restr r F (r.deg a.src)) d ≫ (sliceLatchIso r a F).hom =
      colimit.ι (latchDiag (latchReedy r x) le_rfl ⋙
        restr (latchReedy r x) (latchForget x ⋙ F) ((latchReedy r x).deg a)) (sliceUp (r := r) a d) :=
  colimit.ι_desc _ _

lemma sliceLatchIso_latchMap :
    (sliceLatchIso r a F).hom ≫ latchMap (latchReedy r x) (latchForget x ⋙ F) a = latchMap r F a.src := by
  refine colimit.hom_ext fun d => ?_
  rw [ι_sliceLatchIso_hom_assoc]
  erw [latchι_latchMapAt, latchι_latchMapAt]
  rfl

lemma sliceLatchIso_natural :
    (sliceLatchIso r a F).hom ≫ latchFMap (latchReedy r x) (Functor.whiskerLeft (latchForget x) f) a =
      latchFMap r f a.src ≫ (sliceLatchIso r a G).hom := by
  refine colimit.hom_ext fun d => ?_
  rw [ι_sliceLatchIso_hom_assoc]
  erw [ι_colimMap, ι_colimMap_assoc, ι_sliceLatchIso_hom]
  rfl

/-- **The canonical identification** of `λ_{a.src}(f)` with the relative latching map of the
restricted diagram at `a`, as an isomorphism of arrows. -/
noncomputable def relLatchSliceIso :
    Arrow.mk (relLatch r f a.src) ≅
      Arrow.mk (relLatch (latchReedy r x) (Functor.whiskerLeft (latchForget x) f) a) :=
  pushoutArrowIso (sliceLatchIso r a F) (sliceLatchIso r a G)
    (sliceLatchIso_latchMap r a F) (sliceLatchIso_natural r a F G f)
    (d := relLatch r f a.src) (d' := relLatch (latchReedy r x) (Functor.whiskerLeft (latchForget x) f) a)
    (by erw [inl_relLatch, inl_relLatch]; rfl)
    (by erw [inr_relLatch, inr_relLatch]; exact (sliceLatchIso_latchMap r a G).symm)

variable {F G}

/-- **The relative latching map of the restricted diagram at `a` is `λ_{a.src}(f)`.** -/
theorem hasLiftingProperty_relLatch_slice {A B : C} (p : A ⟶ B)
    [HasLiftingProperty (relLatch r f a.src) p] :
    HasLiftingProperty (relLatch (latchReedy r x) (Functor.whiskerLeft (latchForget x) f) a) p :=
  HasLiftingProperty.of_arrow_iso_left (relLatchSliceIso r a F G f) p

end Latch

section Match

variable (x : R)

/-- The forgetful functor from the matching index of `x`. -/
@[simps]
def matchForget : MatchObj W₁ x ⥤ R where
  obj b := b.tgt
  map g := g.hom

variable {x} (b : MatchObj W₁ x)

/-- An outgoing nonidentity arrow of `b` gives a nonidentity inverse map out of `b.tgt`. -/
def sliceDownM (c : MatchObj (⊤ : MorphismProperty (MatchObj W₁ x)) b) : MatchObj W₁ b.tgt :=
  ⟨c.tgt.tgt, c.hom.hom, c.hom.inv, fun h => c.ne (MatchObj.identities_of_hom h)⟩

variable {r} in
/-- A nonidentity inverse map out of `b.tgt` gives an outgoing nonidentity arrow of `b`. -/
def sliceUpM (d : MatchObj W₁ b.tgt) : MatchObj (⊤ : MorphismProperty (MatchObj W₁ x)) b :=
  ⟨⟨d.tgt, b.hom ≫ d.hom, W₁.comp_mem _ _ b.inv d.inv,
      not_identities_of_deg_ne r (by have := r.lt₁ _ d.inv d.ne; have := r.lt₁ _ b.inv b.ne; omega)⟩,
    ⟨d.hom, d.inv, rfl⟩, trivial, fun h => d.ne (MatchObj.hom_identities h)⟩

variable (F G : R ⥤ C) (f : F ⟶ G)

/-- The matching objects of `F` at `b.tgt` and of the restricted diagram at `b` agree. -/
noncomputable def sliceMatchIso :
    matchF r F b.tgt ≅ matchF (matchReedy r x) (matchForget x ⋙ F) b where
  hom := limit.lift _ ⟨_,
    { app := fun c => limit.π (matchDiag r le_rfl ⋙ restr r F (r.deg b.tgt)) (sliceDownM b c)
      naturality := fun c c' g => by
        refine Eq.trans (Category.id_comp _) (limit.w (matchDiag r le_rfl ⋙ restr r F (r.deg b.tgt))
          (⟨g.hom.hom, g.hom.inv, congrArg MatchHom.hom g.w⟩ :
            sliceDownM b c ⟶ sliceDownM b c')).symm }⟩
  inv := limit.lift _ ⟨_,
    { app := fun d => limit.π (matchDiag (matchReedy r x) le_rfl ⋙
          restr (matchReedy r x) (matchForget x ⋙ F) ((matchReedy r x).deg b)) (sliceUpM (r := r) b d)
      naturality := fun d d' g => by
        refine Eq.trans (Category.id_comp _) (limit.w (matchDiag (matchReedy r x) le_rfl ⋙
          restr (matchReedy r x) (matchForget x ⋙ F) ((matchReedy r x).deg b))
          (⟨⟨g.hom, g.inv, by simp [sliceUpM, g.w]⟩, trivial, MatchHom.ext g.w⟩ :
            sliceUpM (r := r) b d ⟶ sliceUpM (r := r) b d')).symm }⟩
  hom_inv_id := by
    refine limit.hom_ext fun d => ?_
    erw [Category.assoc, limit.lift_π, limit.lift_π, Category.id_comp]
    rfl
  inv_hom_id := by
    refine limit.hom_ext fun c => ?_
    erw [Category.assoc, limit.lift_π, limit.lift_π, Category.id_comp]
    refine Eq.trans ?_ (limit.w (matchDiag (matchReedy r x) le_rfl ⋙
      restr (matchReedy r x) (matchForget x ⋙ F) ((matchReedy r x).deg b))
      (⟨⟨𝟙 _, W₁.id_mem _, (Category.comp_id _).trans c.hom.w⟩, trivial,
        MatchHom.ext (Category.comp_id _)⟩ : sliceUpM (r := r) b (sliceDownM b c) ⟶ c))
    change _ = _ ≫ F.map (𝟙 _)
    rw [F.map_id]
    erw [Category.comp_id]

@[reassoc (attr := simp)]
lemma sliceMatchIso_hom_π (c : MatchObj (⊤ : MorphismProperty (MatchObj W₁ x)) b) :
    (sliceMatchIso r b F).hom ≫ limit.π (matchDiag (matchReedy r x) le_rfl ⋙
        restr (matchReedy r x) (matchForget x ⋙ F) ((matchReedy r x).deg b)) c =
      limit.π (matchDiag r le_rfl ⋙ restr r F (r.deg b.tgt)) (sliceDownM b c) :=
  limit.lift_π _ _

lemma matchMap_sliceMatchIso :
    matchMap r F b.tgt ≫ (sliceMatchIso r b F).hom = matchMap (matchReedy r x) (matchForget x ⋙ F) b := by
  refine limit.hom_ext fun c => ?_
  rw [Category.assoc, sliceMatchIso_hom_π]
  erw [matchMapAt_matchπ, matchMapAt_matchπ]
  rfl

lemma sliceMatchIso_natural :
    matchFMap r f b.tgt ≫ (sliceMatchIso r b G).hom =
      (sliceMatchIso r b F).hom ≫ matchFMap (matchReedy r x) (Functor.whiskerLeft (matchForget x) f) b := by
  refine limit.hom_ext fun c => ?_
  rw [Category.assoc, sliceMatchIso_hom_π]
  erw [limMap_π, Category.assoc, limMap_π, sliceMatchIso_hom_π_assoc]
  rfl

/-- **The canonical identification** of `μ_{b.tgt}(f)` with the relative matching map of the
restricted diagram at `b`, as an isomorphism of arrows. -/
noncomputable def relMatchSliceIso :
    Arrow.mk (relMatch r f b.tgt) ≅
      Arrow.mk (relMatch (matchReedy r x) (Functor.whiskerLeft (matchForget x) f) b) :=
  pullbackArrowIso (sliceMatchIso r b G) (sliceMatchIso r b F)
    (matchMap_sliceMatchIso r b G) (sliceMatchIso_natural r b F G f)
    (d := relMatch r f b.tgt) (d' := relMatch (matchReedy r x) (Functor.whiskerLeft (matchForget x) f) b)
    (by erw [relMatch_fst, relMatch_fst]; rfl)
    (by erw [relMatchAt_snd_assoc, relMatchAt_snd]; exact matchMap_sliceMatchIso r b F)

variable {F G}

/-- **The relative matching map of the restricted diagram at `b` is `μ_{b.tgt}(f)`.** -/
theorem hasLiftingProperty_relMatch_slice {A B : C} (i : A ⟶ B)
    [HasLiftingProperty i (relMatch r f b.tgt)] :
    HasLiftingProperty i (relMatch (matchReedy r x) (Functor.whiskerLeft (matchForget x) f) b) :=
  HasLiftingProperty.of_arrow_iso_right i (relMatchSliceIso r b F G f)

end Match

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
