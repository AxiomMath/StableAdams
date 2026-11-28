module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Basic
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.TruncationPrism
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak natural transformations give `J`-homotopies of the actual localized functors

`relative-localization-weak-transformation-families`, the actual-map content in degree one. For
relative functors `F, G : (C, W) → (D, V)` and a natural transformation `α : F ⟹ G` whose
components lie in `V`, the actual entrywise localized functors

`L F = N_hc Q H(F), L G = N_hc Q H(G) : L(C, W) ⟶ L(D, V)`

are `J`-homotopic (`LMap_jHomotopy`).

Proof (cylinder argument). `α` is one ordinary relative functor `Φ : (C × [1], W₁) → (D, V)`
(`trCyl`, `(c, 0) ↦ F c`, `(c, 1) ↦ G c`, `(f, 0 → 1) ↦ α ∘ F f`), with `i₀ ⋙ Φ = F`,
`i₁ ⋙ Φ = G` strictly. `L i₀` is a categorical equivalence (`LIncl_catEquiv`: the truncation prism
and the forward column of `(1_c, 0 → 1)`) and both `L i₀`, `L i₁` are sections of `L p`; a section of
a retraction of a `J`-equivalence is `J`-homotopic to it (`jRel_section`). Post-compose with `L Φ`.

Also: `JRel` (`J`-homotopy as a relation) is an equivalence relation stable under pre- and
post-composition, for maps into a quasicategory.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe v u w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.CTest StableAdams.SectionedFibrationClassification.MarkedFun
  StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock

/-! ### `J`-homotopy as an equivalence relation -/

section JRel

variable {K Z : SSet.{w}}

/-- Two maps are `J`-homotopic. -/
def JRel (a b : K ⟶ Z) : Prop := Nonempty (JHomotopy a b)

variable [Z.Quasicategory]

lemma jRel_iff (a b : K ⟶ Z) : JRel a b ↔ jClass K Z (toV a) = jClass K Z (toV b) := by
  constructor
  · rintro ⟨H⟩
    exact (jClass_eq_iff_eqRel K Z _ _).2 (eqRel_of_jHomotopy H)
  · intro h
    obtain ⟨e, he⟩ := (jClass_eq_iff_eqRel K Z _ _).1 h
    exact jHomotopy_of_edge a b e he

lemma JRel.rfl' (a : K ⟶ Z) : JRel a a := (jRel_iff a a).2 rfl

lemma JRel.symm' {a b : K ⟶ Z} (h : JRel a b) : JRel b a := (jRel_iff b a).2 ((jRel_iff a b).1 h).symm

lemma JRel.trans' {a b c : K ⟶ Z} (h : JRel a b) (h' : JRel b c) : JRel a c :=
  (jRel_iff a c).2 (((jRel_iff a b).1 h).trans ((jRel_iff b c).1 h'))

omit [Z.Quasicategory] in
lemma JRel.pre {K' : SSet.{w}} {a b : K ⟶ Z} (h : JRel a b) (p : K' ⟶ K) : JRel (p ≫ a) (p ≫ b) :=
  ⟨StableAdams.SectionedFibrationClassification.CTest.JHomotopy.pre h.some p⟩

omit [Z.Quasicategory] in
lemma JRel.post {Z' : SSet.{w}} {a b : K ⟶ Z} (h : JRel a b) (q : Z ⟶ Z') : JRel (a ≫ q) (b ≫ q) :=
  ⟨StableAdams.SectionedFibrationClassification.CTest.JHomotopy.post h.some q⟩

lemma JRel.cast {a b a' b' : K ⟶ Z} (h : JRel a b) (ha : a = a') (hb : b = b') : JRel a' b' := by
  subst ha hb; exact h

end JRel

/-- **A section of a retraction of a `J`-equivalence is `J`-homotopic to it**: if `f ≫ p = 1`,
`f` has a `J`-homotopy inverse and `s ≫ p = 1`, then `f ≃ s`. -/
theorem jRel_section {X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) (p : Y ⟶ X)
    (hfp : f ≫ p = 𝟙 X) (hf : CET.T2 f) (s : X ⟶ Y) (hs : s ≫ p = 𝟙 X) : JRel f s := by
  obtain ⟨g, -, ⟨B⟩⟩ := hf
  -- `p ≃ g`
  have h1 : JRel (g ≫ f ≫ p) p := (JRel.post ⟨B⟩ p).cast (Category.assoc _ _ _) (Category.id_comp _)
  have hpg : JRel p g := (h1.cast (by rw [hfp, Category.comp_id]) rfl).symm'
  -- `p ≫ f ≃ 1`
  have h2 : JRel (p ≫ f) (𝟙 Y) := (JRel.post hpg f).trans' ⟨B⟩
  -- `f ≃ s`
  have h3 : JRel (s ≫ p ≫ f) (s ≫ 𝟙 Y) := JRel.pre h2 s
  exact h3.cast (by rw [← Category.assoc, hs, Category.id_comp]) (Category.comp_id _)

/-! ### The cylinder functor of a natural transformation -/

section Cyl

variable {C : Type (max u v)} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type (max u v)} [Category.{v} D] {V : MorphismProperty D} [V.IsMultiplicative]
  {F G : C ⥤ D} (α : F ⟶ G)

/-- `c ↦ (α_c : F c → G c)`. -/
def trArr : C ⥤ ComposableArrows D 1 where
  obj c := ComposableArrows.mk₁ (α.app c)
  map f := ComposableArrows.homMk₁ (F.map f) (G.map f) (by simp)
  map_id c := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- **The cylinder functor** `Φ : C × [1] ⥤ D` of `α`. -/
def trCyl : C × Fin 2 ⥤ D := Functor.uncurry.obj (trArr α)

lemma trCyl_map {c c' : C} {i j : Fin 2} (f : c ⟶ c') (g : i ⟶ j) :
    (trCyl α).map ((f, g) : (c, i) ⟶ (c', j)) =
      ((trArr α).map f).app i ≫ ((trArr α).obj c').map g := rfl

theorem trCyl_rel (hF : W ≤ V.inverseImage F) (hG : W ≤ V.inverseImage G) (hα : ∀ c, V (α.app c)) :
    WFst W ≤ V.inverseImage (trCyl α) := by
  rintro ⟨c, i⟩ ⟨c', j⟩ ⟨f, g⟩ (hf : W f)
  change V (((trArr α).map f).app i ≫ ((trArr α).obj c').map g)
  have hij : i ≤ j := leOfHom g
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · refine V.comp_mem _ _ (hF _ hf) ?_
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]; exact V.id_mem _
    · exact hα c'
  · obtain rfl : j = 1 := by omega
    refine V.comp_mem _ _ (hG _ hf) ?_
    rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]; exact V.id_mem _

lemma incl_zero_trCyl : incl 0 ⋙ trCyl α = F :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun c c' f => by
    change ((trArr α).map f).app 0 ≫ ((trArr α).obj c').map (𝟙 0) = _
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma incl_one_trCyl : incl 1 ⋙ trCyl α = G :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun c c' f => by
    change ((trArr α).map f).app 1 ≫ ((trArr α).obj c').map (𝟙 1) = _
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end Cyl

/-! ### The main theorem -/

section Main

variable {C : Type (max u v)} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type (max u v)} [Category.{v} D] {V : MorphismProperty D} [V.IsMultiplicative]

lemma LIncl_pr (i : Fin 2) :
    LMap (incl i) (incl_rel (W := W) i) ≫ LMap pr pr_rel = 𝟙 (LL W) :=
  (LMap_comp _ _ _ _).symm.trans LMap_id

/-- **`L i₀ ≃ L i₁`** as maps `L(C, W) ⟶ L(C × [1], W₁)`. -/
theorem LIncl_jRel : JRel (LMap (incl 0) (incl_rel (W := W) 0)) (LMap (incl 1) (incl_rel 1)) :=
  jRel_section _ _ (LIncl_pr 0) LIncl_catEquiv.2 _ (LIncl_pr 1)

/-- **Weak natural transformations give `J`-homotopies of the actual localized functors**: for
relative `F, G : (C, W) → (D, V)` and `α : F ⟹ G` with components in `V`, there is a `J`-homotopy
`N_hc Q H(F) ≃ N_hc Q H(G) : L(C, W) ⟶ L(D, V)`. -/
theorem LMap_jHomotopy (F G : C ⥤ D) (hF : W ≤ V.inverseImage F) (hG : W ≤ V.inverseImage G)
    (α : F ⟶ G) (hα : ∀ c, V (α.app c)) : Nonempty (JHomotopy (LMap F hF) (LMap G hG)) := by
  have h := LIncl_jRel (W := W) |>.post (LMap (trCyl α) (trCyl_rel α hF hG hα))
  refine h.cast ?_ ?_
  · rw [← LMap_comp]; exact LMap_congr (incl_zero_trCyl α) _ _
  · rw [← LMap_comp]; exact LMap_congr (incl_one_trCyl α) _ _

end Main

end StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
