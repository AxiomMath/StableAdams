module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.WordMapNatTrans
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.ColimitIso
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.NerveZigzag
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.EndpointAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The padded word diagram and its normalization

The padding step: for
`λ = A_• = N Z_•(C, W; x, y)` and the padded diagram `D' = B ⋙ λ` (`w ↦ λ(- w -)`), with
`K = colim D'` and `H(C, W)(x, y) = colim λ` (the normalization cocone `SignedWordHammockColimit.normCocone` is a
colimit):

* `cK : K ⟶ H(C, W)(x, y)`: normalization of padded words;
* `kK : H(C, W)(x, y) ⟶ K`: insertion of the two end identities; `kK ≫ cK = 𝟙` literally
  (`kK_cK`);
* `cK ≫ kK` is joined to `𝟙 K` by a zigzag of two actual simplicial homotopies, descended from
  the nerve cylinders of the marked transformations `etaL`, `etaR` to the hybrid
  (`zigzag_cK_kK`); the descent uses that `- ⊗ Δ[1]` preserves the colimit;
* `weak_cK`: hence `cK` is weak.
-/

open CategoryTheory Limits MonoidalCategory Simplicial

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordColimIso
  StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.NZ StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative] (x y : C)

/-! ### Homotopies of transformations and whiskering -/

section Whisker

variable {A B D : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} D]

lemma natHtpy_whiskerLeft (H : A ⥤ B) {F G : B ⥤ D} (η : F ⟶ G) :
    (nerveMap H ▷ Δ[1]) ≫ natHtpy η = natHtpy (Functor.whiskerLeft H η) := rfl

lemma uncurry_arrowFun_whiskerRight {F G : A ⥤ B} (η : F ⟶ G) (H : B ⥤ D) :
    Functor.uncurry.obj (arrowFun η) ⋙ H =
      Functor.uncurry.obj (arrowFun (Functor.whiskerRight η H)) := by
  fapply CategoryTheory.Functor.ext
  · rintro ⟨c, b⟩
    fin_cases b <;> rfl
  · rintro ⟨c, b⟩ ⟨c', b'⟩ ⟨f, g⟩
    have hb := leOfHom g
    fin_cases b <;> fin_cases b'
    · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp [arrowFun, Functor.uncurry]; erw [eqToHom_refl, Category.id_comp]
    · simp [arrowFun, Functor.uncurry]; erw [eqToHom_refl, Category.id_comp]
    · simp at hb
    · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      simp [arrowFun, Functor.uncurry]; erw [eqToHom_refl, Category.id_comp]

lemma natHtpy_whiskerRight {F G : A ⥤ B} (η : F ⟶ G) (H : B ⥤ D) :
    natHtpy η ≫ nerveMap H = natHtpy (Functor.whiskerRight η H) := by
  ext n z
  change (Functor.prod' z.1 _ ⋙ Functor.uncurry.obj (arrowFun η)) ⋙ H =
    Functor.prod' z.1 _ ⋙ Functor.uncurry.obj (arrowFun (Functor.whiskerRight η H))
  rw [Functor.assoc, uncurry_arrowFun_whiskerRight]

lemma natHtpy_congr {F₁ G₁ F₂ G₂ : A ⥤ B} (η₁ : F₁ ⟶ G₁) (η₂ : F₂ ⟶ G₂) (hF : F₁ = F₂)
    (hG : G₁ = G₂) (h : ∀ X, HEq (η₁.app X) (η₂.app X)) : natHtpy η₁ = natHtpy η₂ := by
  subst hF hG
  congr 1
  ext X
  exact eq_of_heq (h X)

end Whisker

/-! ### Lifts of paths through word maps -/

lemma lift_wordMap {a b : SWordCat} (α : a ⟶ b) (X : Ham W a x y) {i j : Vtx b}
    (P : Quiver.Path i j) :
    (Paths.lift ((wordMap W α x y).obj X).G).map P = (Paths.lift X.G).map ((shapeMap α).map P) := by
  have h := Functor.congr_hom (lift_of_toPrefunctor (shapeMap α ⋙ Paths.lift X.G)) P
  refine h.trans ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

lemma lift_heq {w : SWord} (G : Vtx w ⥤q C) {i j i' j' : Vtx w} (P : Quiver.Path i j)
    (Q : Quiver.Path i' j') (hi : i = i') (hj : j = j') :
    HEq ((Paths.lift G).map P) ((Paths.lift G).map Q) := by
  subst hi hj
  rw [path_subsingleton w P Q]

/-! ### The padded diagram -/

lemma Bm_comp {a b c : SWordCat} (α : a ⟶ b) (β : b ⟶ c) : Bm (α ≫ β) = Bm α ≫ Bm β :=
  Bf.map_comp α β

lemma Bm_ins_nat {w w' : SWordCat} (α : w ⟶ w') :
    Bm α ≫ Bm (ins w') = Bm (ins w) ≫ Bm (Bm α) := by
  rw [← Bm_comp, ← Bm_comp, ins_nat]

/-- **The padded diagram** `D'(w) = λ(- w -)`. -/
noncomputable abbrev Dp : SWordCat ⥤ SSet.{max u v} := Bf ⋙ A W x y

/-- `K = colim D'`. -/
noncomputable abbrev K : SSet.{max u v} := colimit (Dp W x y)

/-- The colimit inclusions, typed at `λ(- w -)`. -/
noncomputable abbrev ιD (w : SWordCat) : (A W x y).obj (Bw w) ⟶ K W x y := colimit.ι (Dp W x y) w

lemma ιD_w {w w' : SWordCat} (α : w ⟶ w') :
    (A W x y).map (Bm α) ≫ ιD W x y w' = ιD W x y w := colimit.w (Dp W x y) α

/-- **Normalization of padded words** `K ⟶ H(C, W)(x, y)`. -/
noncomputable def cK : K W x y ⟶ HammockColumnNormalization.Hammock.hom W x y :=
  colimit.desc (Dp W x y) ((normCocone W x y).whisker Bf)

@[reassoc (attr := simp)]
lemma ι_cK (w : SWordCat) : ιD W x y w ≫ cK W x y = (normCocone W x y).ι.app (Bw w) :=
  colimit.ι_desc _ _

/-- The cocone of end insertions. -/
noncomputable def kCocone : Cocone (A W x y) where
  pt := K W x y
  ι :=
    { app := fun s => (A W x y).map (ins s) ≫ ιD W x y s
      naturality := fun s s' α => by
        change (A W x y).map α ≫ (A W x y).map (ins s') ≫ ιD W x y s' =
          ((A W x y).map (ins s) ≫ ιD W x y s) ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp_assoc, ins_nat, Functor.map_comp_assoc, ιD_w] }

/-- **Insertion of the two end identities** `H(C, W)(x, y) ⟶ K`. -/
noncomputable def kK : HammockColumnNormalization.Hammock.hom W x y ⟶ K W x y :=
  (normCocone_isColimit W x y).desc (kCocone W x y)

@[reassoc (attr := simp)]
lemma normMap_kK (s : SWordCat) :
    (normCocone W x y).ι.app s ≫ kK W x y = (A W x y).map (ins s) ≫ ιD W x y s :=
  (normCocone_isColimit W x y).fac (kCocone W x y) s

/-- **`k ≫ c = 𝟙` literally.** -/
theorem kK_cK : kK W x y ≫ cK W x y = 𝟙 _ := by
  refine (normCocone_isColimit W x y).hom_ext fun s => ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cK W x y) (normMap_kK W x y s)).trans
    ((Category.assoc _ _ _).trans ((congrArg _ (ι_cK W x y s)).trans
    (((normCocone W x y).w (ins s)).trans (Category.comp_id _).symm))))

/-! ### The hybrid self-map and the two cylinders -/

/-- The cocone of hybrids. -/
noncomputable def hCocone : Cocone (Dp W x y) where
  pt := K W x y
  ι :=
    { app := fun w => (A W x y).map (hyb w) ≫ ιD W x y (Bw w)
      naturality := fun w w' α => by
        change (A W x y).map (Bm α) ≫ (A W x y).map (hyb w') ≫ ιD W x y (Bw w') =
          ((A W x y).map (hyb w) ≫ ιD W x y (Bw w)) ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp_assoc, ← hyb_nat, Functor.map_comp_assoc]
        exact congrArg _ (ιD_w W x y (Bm α)) }

/-- The hybrid self-map of `K`. -/
noncomputable def mh : K W x y ⟶ K W x y := colimit.desc _ (hCocone W x y)

/-- `- ⊗ Δ[1]` preserves the colimit. -/
noncomputable def isColimitT :
    IsColimit ((tensorRight (Δ[1] : SSet.{max u v})).mapCocone (colimit.cocone (Dp W x y))) :=
  isColimitOfPreserves (tensorRight (Δ[1] : SSet.{max u v})) (colimit.isColimit _)

lemma etaL_nat {w w' : SWordCat} (α : w ⟶ w') :
    (nerveMap (wordMap W (Bm α) x y) ▷ Δ[1]) ≫ natHtpy (etaL W w' x y) =
      natHtpy (etaL W w x y) ≫ nerveMap (wordMap W (Bm (Bm α)) x y) := by
  rw [natHtpy_whiskerLeft, natHtpy_whiskerRight]
  refine natHtpy_congr _ _ ?_ ?_ fun X => ?_
  · rw [← wordMap_comp, ← wordMap_comp]
    congr 1
    exact Bm_ins_nat α
  · rw [← wordMap_comp, ← wordMap_comp, hyb_nat]
  · have hF : (wordMap W (Bm α) x y ⋙ wordMap W (Bm (ins w')) x y) =
        (wordMap W (Bm (ins w)) x y ⋙ wordMap W (Bm (Bm α)) x y) := by
      rw [← wordMap_comp, ← wordMap_comp]
      congr 1
      exact Bm_ins_nat α
    have hG : (wordMap W (Bm α) x y ⋙ wordMap W (hyb w') x y) =
        (wordMap W (hyb w) x y ⋙ wordMap W (Bm (Bm α)) x y) := by
      rw [← wordMap_comp, ← wordMap_comp, hyb_nat]
    refine HammockTwoSidedGrothendieck.HamEnd.hamHom_hext rfl rfl (heq_of_eq (Functor.congr_obj hF X))
      (heq_of_eq (Functor.congr_obj hG X)) _ _ fun k => ?_
    change HEq ((Paths.lift ((wordMap W (Bm α) x y).obj X).G).map (wPath _ _ _ _ k))
      ((Paths.lift X.G).map (wPath _ _ _ _ (vmap (Bm (Bm α)) k)))
    rw [lift_wordMap]
    exact lift_heq X.G _ _ ((vmap_comp _ _ k).symm.trans
      ((congrArg (fun γ => vmap γ k) (Bm_ins_nat α)).trans (vmap_comp _ _ k)))
      ((vmap_comp _ _ k).symm.trans
      ((congrArg (fun γ => vmap γ k) (hyb_nat α).symm).trans (vmap_comp _ _ k)))

lemma etaR_nat {w w' : SWordCat} (α : w ⟶ w') :
    (nerveMap (wordMap W (Bm α) x y) ▷ Δ[1]) ≫ natHtpy (etaR W w' x y) =
      natHtpy (etaR W w x y) ≫ nerveMap (wordMap W (Bm (Bm α)) x y) := by
  rw [natHtpy_whiskerLeft, natHtpy_whiskerRight]
  have hF : (wordMap W (Bm α) x y ⋙ wordMap W (ins (Bw w')) x y) =
      (wordMap W (ins (Bw w)) x y ⋙ wordMap W (Bm (Bm α)) x y) := by
    rw [← wordMap_comp, ← wordMap_comp, ins_nat]
  have hG : (wordMap W (Bm α) x y ⋙ wordMap W (hyb w') x y) =
      (wordMap W (hyb w) x y ⋙ wordMap W (Bm (Bm α)) x y) := by
    rw [← wordMap_comp, ← wordMap_comp, hyb_nat]
  refine natHtpy_congr _ _ hF hG fun X => ?_
  refine HammockTwoSidedGrothendieck.HamEnd.hamHom_hext rfl rfl (heq_of_eq (Functor.congr_obj hF X))
    (heq_of_eq (Functor.congr_obj hG X)) _ _ fun k => ?_
  change HEq ((Paths.lift ((wordMap W (Bm α) x y).obj X).G).map (wPath _ _ _ _ k))
    ((Paths.lift X.G).map (wPath _ _ _ _ (vmap (Bm (Bm α)) k)))
  rw [lift_wordMap]
  exact lift_heq X.G _ _ ((vmap_comp _ _ k).symm.trans
    ((congrArg (fun γ => vmap γ k) (ins_nat (Bm α))).trans (vmap_comp _ _ k)))
    ((vmap_comp _ _ k).symm.trans
    ((congrArg (fun γ => vmap γ k) (hyb_nat α).symm).trans (vmap_comp _ _ k)))

/-- The cocone of left cylinders `N Z_{- w -} ⊗ Δ[1] ⟶ K`. -/
noncomputable def cylLCocone : Cocone (Dp W x y ⋙ tensorRight (Δ[1] : SSet.{max u v})) where
  pt := K W x y
  ι :=
    { app := fun w => natHtpy (etaL W w x y) ≫ ιD W x y (Bw w)
      naturality := fun w w' α =>
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιD W x y (Bw w')) (etaL_nat W x y α)).trans
          ((Category.assoc _ _ _).trans ((congrArg _ (ιD_w W x y (Bm α))).trans
          (Category.comp_id _).symm))) }

/-- The cocone of right cylinders. -/
noncomputable def cylRCocone : Cocone (Dp W x y ⋙ tensorRight (Δ[1] : SSet.{max u v})) where
  pt := K W x y
  ι :=
    { app := fun w => natHtpy (etaR W w x y) ≫ ιD W x y (Bw w)
      naturality := fun w w' α =>
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιD W x y (Bw w')) (etaR_nat W x y α)).trans
          ((Category.assoc _ _ _).trans ((congrArg _ (ιD_w W x y (Bm α))).trans
          (Category.comp_id _).symm))) }

/-- **The descended left cylinder** `K ⊗ Δ[1] ⟶ K`. -/
noncomputable def cylL : K W x y ⊗ Δ[1] ⟶ K W x y := (isColimitT W x y).desc (cylLCocone W x y)

/-- **The descended right cylinder** `K ⊗ Δ[1] ⟶ K`. -/
noncomputable def cylR : K W x y ⊗ Δ[1] ⟶ K W x y := (isColimitT W x y).desc (cylRCocone W x y)

lemma ιD_whisker_cylL (w : SWordCat) :
    (ιD W x y w ▷ Δ[1]) ≫ cylL W x y = natHtpy (etaL W w x y) ≫ ιD W x y (Bw w) :=
  (isColimitT W x y).fac (cylLCocone W x y) w

lemma ιD_whisker_cylR (w : SWordCat) :
    (ιD W x y w ▷ Δ[1]) ≫ cylR W x y = natHtpy (etaR W w x y) ≫ ιD W x y (Bw w) :=
  (isColimitT W x y).fac (cylRCocone W x y) w

lemma ιD_mh (w : SWordCat) :
    ιD W x y w ≫ mh W x y = (A W x y).map (hyb w) ≫ ιD W x y (Bw w) :=
  colimit.ι_desc (hCocone W x y) w

theorem ι₀_cylL : SSet.ι₀ ≫ cylL W x y = 𝟙 _ := by
  refine colimit.hom_ext fun w => ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ cylL W x y) (SSet.ι₀_comp (ιD W x y w)).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) (ιD_whisker_cylL W x y w)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιD W x y (Bw w)) (ι₀_natHtpy _)).trans
    ((ιD_w W x y (ins w)).trans (Category.comp_id _).symm))))))

theorem ι₁_cylL : SSet.ι₁ ≫ cylL W x y = mh W x y := by
  refine colimit.hom_ext fun w => ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ cylL W x y) (SSet.ι₁_comp (ιD W x y w)).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) (ιD_whisker_cylL W x y w)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιD W x y (Bw w)) (ι₁_natHtpy _)).trans
    (ιD_mh W x y w).symm)))))

theorem ι₀_cylR : SSet.ι₀ ≫ cylR W x y = cK W x y ≫ kK W x y := by
  refine colimit.hom_ext fun w => ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ cylR W x y) (SSet.ι₀_comp (ιD W x y w)).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) (ιD_whisker_cylR W x y w)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιD W x y (Bw w)) (ι₀_natHtpy _)).trans
    ((normMap_kK W x y (Bw w)).symm.trans ((congrArg (· ≫ kK W x y) (ι_cK W x y w)).symm.trans
    (Category.assoc _ _ _))))))))

theorem ι₁_cylR : SSet.ι₁ ≫ cylR W x y = mh W x y := by
  refine colimit.hom_ext fun w => ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ cylR W x y) (SSet.ι₁_comp (ιD W x y w)).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) (ιD_whisker_cylR W x y w)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιD W x y (Bw w)) (ι₁_natHtpy _)).trans
    (ιD_mh W x y w).symm)))))

/-- **`c ≫ k` is joined to the identity by a zigzag of two actual simplicial homotopies.** -/
theorem zigzag_cK_kK : ZigzagHomotopic (cK W x y ≫ kK W x y) (𝟙 (K W x y)) :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨cylR W x y, ι₀_cylR W x y, ι₁_cylR W x y⟩)
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨cylL W x y, ι₀_cylL W x y, ι₁_cylL W x y⟩))

/-- **Normalization of padded words is weak.** -/
theorem weak_cK : SSetW.IsWeakEquivalence (cK W x y) :=
  weak_of_comp_of_comp ((weak_iff_of_zigzag (zigzag_cK_kK W x y)).2 (SSetW.isWeakEquivalence_id _))
    (by rw [kK_cK]; exact SSetW.isWeakEquivalence_id _)

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR
