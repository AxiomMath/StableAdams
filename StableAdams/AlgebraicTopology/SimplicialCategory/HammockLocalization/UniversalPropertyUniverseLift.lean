module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeFunctorUniverseLift
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.UniversalProperty
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Localization.WeakTransformationJHomotopy
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverseTwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hammock universal property in general universes

For `A : Type (max u v)`, `Category.{v} A` and multiplicative `W`, let `A↑ = ULiftHom.{u} A`
(`Category.{max u v}`, an object `catUp` of `Cat.{max u v, max u v}`) with `W↑ = liftW W`
(`f ∈ W↑ ↔ f.down ∈ W`). Then:

* `Lup_Ldown`, `Ldown_Lup`: `L(up) : L(A, W) ⇄ L(A↑, W↑) : L(down)` are strictly inverse
  isomorphisms of simplicial sets (`L` is strictly functorial and `up ⋙ down = 1`,
  `down ⋙ up = 1` strictly);
* `ell_eq_transport`: `ℓ_W = N(up) ≫ ℓ_{W↑} ≫ L(down)` (source triangle);
* `mUp`, `mUp_t2`: restriction along `N(up)` is an isomorphism `E^{N A↑}_{W↑} ≅ E^{N A}_W` of marked
  function complexes;
* **`resL_eq_transport`**: `ℓ_W^* = mUp ∘ ℓ_{W↑}^* ∘ L(down)^*`, exactly;
* **`hammockUPAt_of_lift`**: `HammockUPAt (A↑, W↑) E → HammockUPAt (A, W) E` (two-out-of-three of
  `CET.T2` along isomorphisms);
* **`hammockUP_of_stdLoc_general`**: `StdLocUniversality (A↑, W↑) → HammockUP (A, W)` in general
  universes, from `HammockUniversalProperty.hammock_localization_universal_property`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockUniverseLift

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun
  StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

/-! ### Generic: strict inverses, precomposition -/

section Generic

universe w

lemma t2_of_inverse {X Y : SSet.{w}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : f ≫ g = 𝟙 X) (h₂ : g ≫ f = 𝟙 Y) : CET.T2 f :=
  ⟨g, (JRel.rfl' (𝟙 X)).cast h₁.symm rfl, (JRel.rfl' (𝟙 Y)).cast h₂.symm rfl⟩

lemma pre_id (D X : SSet.{w}) : JInv.pre D (𝟙 X) = 𝟙 _ := by
  ext U φ
  let φ' : X ⊗ SSet.stdSimplex.obj U.unop ⟶ D := φ
  change (𝟙 X ▷ _) ≫ φ' = φ'
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]

lemma t2_pre_of_inverse (D : SSet.{w}) [D.Quasicategory] {X Y : SSet.{w}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : f ≫ g = 𝟙 X) (h₂ : g ≫ f = 𝟙 Y) : CET.T2 (JInv.pre D f) :=
  t2_of_inverse _ (JInv.pre D g) (by rw [← restr_comp3, h₂]; exact pre_id D Y)
    (by rw [← restr_comp3, h₁]; exact pre_id D X)

lemma onEdge_pre {K K' D : SSet.{w}} (f : K' ⟶ K) (y : (Fun K D) _⦋0⦌) (x : K' _⦋1⦌) :
    onEdge K' D ((JInv.pre D f).app _ y) x = onEdge K D y (f.app _ x) := rfl

/-- **Restriction between marked function complexes** along a map sending marked edges to marked
edges. -/
def markedPre (E : SSet.{w}) [E.Quasicategory] {K K' : SSet.{w}} (f : K' ⟶ K) (S : Set (K _⦋1⦌))
    (S' : Set (K' _⦋1⦌)) (hf : ∀ x ∈ S', f.app _ x ∈ S) :
    (markedFun K S E : SSet.{w}) ⟶ (markedFun K' S' E : SSet.{w}) :=
  Subcomplex.lift ((markedFun K S E).ι ≫ JInv.pre E f) (by
    rintro U _ ⟨σ, rfl⟩
    refine (lift_cond_iff K' S' E ((markedFun K S E).ι ≫ JInv.pre E f)).2 (fun y x hx => ?_) U σ
    have h := y.2 0
    rw [vertexAt_zero] at h
    exact h _ (hf x hx))

@[reassoc (attr := simp)]
lemma markedPre_ι (E : SSet.{w}) [E.Quasicategory] {K K' : SSet.{w}} (f : K' ⟶ K)
    (S : Set (K _⦋1⦌)) (S' : Set (K' _⦋1⦌)) (hf : ∀ x ∈ S', f.app _ x ∈ S) :
    markedPre E f S S' hf ≫ (markedFun K' S' E).ι = (markedFun K S E).ι ≫ JInv.pre E f := rfl

lemma markedPre_comp (E : SSet.{w}) [E.Quasicategory] {K K' K'' : SSet.{w}} (f : K' ⟶ K)
    (g : K'' ⟶ K') (S : Set (K _⦋1⦌)) (S' : Set (K' _⦋1⦌)) (S'' : Set (K'' _⦋1⦌))
    (hf : ∀ x ∈ S', f.app _ x ∈ S) (hg : ∀ x ∈ S'', g.app _ x ∈ S')
    (hfg : ∀ x ∈ S'', (g ≫ f).app _ x ∈ S) :
    markedPre E f S S' hf ≫ markedPre E g S' S'' hg = markedPre E (g ≫ f) S S'' hfg := by
  rw [← cancel_mono (markedFun K'' S'' E).ι, Category.assoc, markedPre_ι, markedPre_ι_assoc,
    markedPre_ι]
  exact congrArg _ (restr_comp3 E g f).symm

lemma markedPre_id (E : SSet.{w}) [E.Quasicategory] {K : SSet.{w}} (S : Set (K _⦋1⦌))
    (h : ∀ x ∈ S, (𝟙 K : K ⟶ K).app _ x ∈ S) : markedPre E (𝟙 K) S S h = 𝟙 _ := by
  rw [← cancel_mono (markedFun K S E).ι, markedPre_ι, pre_id, Category.comp_id, Category.id_comp]

end Generic

/-! ### The hom-universe lift of a relative category -/

section Transport

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- **The transported marking** on the hom-universe lift `ULiftHom.{u} A` (`Category.{max u v}`):
`f` is marked iff `f.down ∈ W`. -/
def liftW : MorphismProperty (ULiftHom.{u} A) := fun _ _ f => W f.down

instance liftW_mult : (liftW W).IsMultiplicative where
  id_mem X := W.id_mem (ULiftHom.objDown X)
  comp_mem f g hf hg := W.comp_mem f.down g.down hf hg

/-- The relative category `(ULiftHom.{u} A, liftW W)` as an object of `Cat.{max u v, max u v}`. -/
abbrev catUp : Cat.{max u v, max u v} := @Cat.of (ULiftHom.{u} A) ULiftHom.category

instance liftW_cat_mult :
    (liftW (A := A) W : MorphismProperty (catUp (A := A))).IsMultiplicative :=
  inferInstanceAs (liftW W).IsMultiplicative

omit [W.IsMultiplicative] in
lemma up_rel : W ≤ (liftW W).inverseImage ULiftHom.up := fun _ _ _ h => h

omit [W.IsMultiplicative] in
lemma down_rel : liftW W ≤ W.inverseImage ULiftHom.down := fun _ _ _ h => h

lemma up_down : (ULiftHom.up : A ⥤ ULiftHom.{u} A) ⋙ ULiftHom.down = 𝟭 A := rfl

lemma down_up : (ULiftHom.down : ULiftHom.{u} A ⥤ A) ⋙ ULiftHom.up = 𝟭 (ULiftHom.{u} A) := rfl

/-- `L(up) : L(A, W) ⟶ L(A↑, W↑)`. -/
abbrev Lup : LL W ⟶ LL.{max u v, max u v} (liftW W) := LUp ULiftHom.up (up_rel W)

/-- `L(down) : L(A↑, W↑) ⟶ L(A, W)`. -/
abbrev Ldown : LL.{max u v, max u v} (liftW W) ⟶ LL W := LDown ULiftHom.down (down_rel W)

/-- **`L(A, W) ≅ L(A↑, W↑)`**: `L(up)` and `L(down)` are strictly inverse. -/
theorem Lup_Ldown : Lup W ≫ Ldown W = 𝟙 _ :=
  (LUp_LDown _ _ _ _).trans ((LMap_congr (up_down (A := A)) _ _).trans LMap_id)

theorem Ldown_Lup : Ldown W ≫ Lup W = 𝟙 _ :=
  (LDown_LUp _ _ _ _).trans ((LMap_congr (down_up (A := A)) _ _).trans LMap_id)

/-- `N(down) : N A↑ ⟶ N A`. -/
def nerveDown : nerve (ULiftHom.{u} A) ⟶ nerve A where
  app _ := TypeCat.ofHom fun x => x ⋙ ULiftHom.down
  naturality _ _ _ := rfl

/-- **The exact source triangle across the lift**: `ℓ_W = N(up) ≫ ℓ_{W↑} ≫ L(down)`. -/
theorem ell_eq_transport :
    ell W = nerveFX ULiftHom.up ≫ ell (liftW W) ≫ Ldown W := by
  rw [← Category.assoc, ell_naturalX ULiftHom.up (up_rel W), Category.assoc, Lup_Ldown,
    Category.comp_id]

omit [W.IsMultiplicative] in
lemma nerve_up_mark : ∀ x ∈ markN W,
    (nerveFX (ULiftHom.up : A ⥤ ULiftHom.{u} A)).app _ x ∈ markN (liftW W) := fun _ h => h

omit [W.IsMultiplicative] in
lemma nerve_down_mark : ∀ x ∈ markN (liftW W),
    (nerveDown (A := A)).app _ x ∈ markN W := fun _ h => h

variable (E : SSet.{max u v}) [E.Quasicategory]

/-- **Restriction along the hom-universe lift on marked function complexes**,
`E^{N A↑}_{W↑} ⟶ E^{N A}_W`. -/
abbrev mUp : (markedFun (nerve (ULiftHom.{u} A)) (markN (liftW W)) E : SSet.{max u v}) ⟶
    (markedFun (nerve A) (markN W) E : SSet.{max u v}) :=
  markedPre E (nerveFX ULiftHom.up) _ _ (nerve_up_mark W)

/-- Its inverse, restriction along `N(down)`. -/
abbrev mDown : (markedFun (nerve A) (markN W) E : SSet.{max u v}) ⟶
    (markedFun (nerve (ULiftHom.{u} A)) (markN (liftW W)) E : SSet.{max u v}) :=
  markedPre E nerveDown _ _ (nerve_down_mark W)

omit [W.IsMultiplicative] in
theorem mUp_t2 : CET.T2 (mUp W E) :=
  t2_of_inverse _ (mDown W E)
    ((markedPre_comp E _ _ _ _ _ _ _ (fun _ h => h)).trans (markedPre_id E _ _))
    ((markedPre_comp E _ _ _ _ _ _ _ (fun _ h => h)).trans (markedPre_id E _ _))

/-- **The actual restriction factors through the transported one**:
`ℓ_W^* = (restriction along N(up)) ∘ ℓ_{W↑}^* ∘ L(down)^*`. -/
theorem resL_eq_transport :
    resL W E = JInv.pre E (Ldown W) ≫ resL (liftW W) E ≫ mUp W E := by
  rw [← cancel_mono (markedFun (nerve A) (markN W) E).ι, Category.assoc, Category.assoc,
    markedPre_ι, CTest.resW_ι, ← Category.assoc (CTest.resW _ _ _ E), CTest.resW_ι,
    ← restr_comp3, ← restr_comp3, Category.assoc, ← ell_eq_transport]

/-- **Transport of the hammock universal property along the hom-universe lift**: the universal
property at `E` for the transported relative category `(ULiftHom.{u} A, W↑)` (in
`Cat.{max u v, max u v}`) implies it for `(A, W)`. -/
theorem hammockUPAt_of_lift (h : HammockUPAt (A := ULiftHom.{u} A) (liftW W) E) :
    HammockUPAt W E := by
  unfold HammockUPAt
  rw [resL_eq_transport]
  exact t2_comp (t2_pre_of_inverse E _ _ (Ldown_Lup W) (Lup_Ldown W)) (t2_comp h (mUp_t2 W E))

/-- **`hammock-coherent-nerve-localization-universal-property` in general universes**, conditional on
`normalized-standard-localization-full-universality-obligation` for the hom-universe lift: for
`A : Type (max u v)`, `Category.{v} A`, if the standard-localization universality holds for
`(ULiftHom.{u} A, W↑) : Cat.{max u v, max u v}`, then `ℓ_A^*` is a categorical equivalence
`E^{L(A, W)} ≃ E^{NA}_W` for every quasicategory `E : SSet.{max u v}`. -/
theorem hammockUP_of_stdLoc_general (h : @StdLocUniversality (catUp (A := A)) (liftW (A := A) W) (liftW_cat_mult W)) :
    HammockUP W := fun E _ =>
  hammockUPAt_of_lift W E (@hammock_localization_universal_property (catUp (A := A)) (liftW (A := A) W) (liftW_cat_mult W) h E _)

end Transport

end StableAdams.GammaSpaceHomotopyTheory.HammockUniverseLift
