module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.DegreewiseLocalization
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.CoherentSourceMap
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.WideSubcategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.SingularRealizationReplacement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Standard localization and hammock resolution data

Let `(C, W)` be a relative
category: `X : Cat.{u, u}` with `W : MorphismProperty X`, `[W.IsMultiplicative]`. Let
`R_• C = FreeResolutionCoherentNerve.FreeResSC.RC X` (the normalized free resolution, a simplicial category with the
objects of `C`; `R_n C = Deg (RC X) n` has arrows `HomAt X (n + 1)`, i.e. arrows of `F^{n+1} C`).

* `markR X W`: the degreewise marking `R_n W ⊆ R_n C` by the marked arrows `F^{n+1} W`
  (`NormalizedFreeResolution.FreeRes.IsW`), preserved by every `R(θ)` (`hmap_mark`): a simplicial relative category;
* `SC X W = S(C, W)`: `S_n(C,W) = R_n C[(R_n W)⁻¹]`, Mathlib's localization construction (the
  signed-path quotient), objects identified by `Q.obj` (`DegreewiseStandardLocalization.StdLoc.SCatM`);
* `DC X W = D(C, W)`: `D_{p,q}(x,y) = H(R_q C, R_q W)(x,y)_p` (`bisimpM`, normalized
  hammocks), `D = diag D_{•,•}` (`DegreewiseStandardLocalization.StdLoc.DCatM`);
* `aFun : D ⥤ H(C, W)`: evaluate all free-word levels (`ε_n = evF n : R_n C ⥤ C`, a relative
  functor) in every entry of the width-`n` hammock;
* `bFun : D ⥤ S(C, W)`: evaluate a row (any row, `bApp_row`) in `R_n C[(R_n W)⁻¹]`;
* `jFun : R_• C ⥤ D`: the width-`n` constant forward-column hammock; `lFun : R_• C ⥤ S`;
* the source maps `uD = σ_C ≫ N_hc(η_D j)`, `uS = σ_C ≫ N_hc(η_S ℓ)` and
  `uH = (N C ≅ N_hc C_disc) ≫ N_hc(η_H fwd)` with `Q = SimplicialIndexBarEvaluation.SCatQ` (`Sing |-|`, actual unit);
* compatibilities `b ∘ j = ℓ`, `a ∘ j = fwd ∘ ε`, and hence `N_hc(Q b) ∘ uD = uS`,
  `N_hc(Q a) ∘ uD = uH`.

No weak-equivalence claim is made for `a` or `b`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0 StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

lemma eqToHom_memW {A : Type*} [Category A] (V : MorphismProperty A) [V.IsMultiplicative]
    {a b : A} (h : a = b) : V (eqToHom h) := by
  subst h; exact V.id_mem _

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-! ### The simplicial relative category `(R_• C, R_• W)` -/

lemma isW_id (n : ℕ) (x : X) : IsW W (homId X n x) :=
  (mark_isMultiplicative W n).id_mem _

lemma isW_comp {n : ℕ} {x y z : X} {f : HomAt X n x y} {g : HomAt X n y z} (hf : IsW W f)
    (hg : IsW W g) : IsW W (homComp X f g) := by
  have := mark_isMultiplicative W n
  exact (mark W n).comp_mem _ _ hf ((mark W n).comp_mem _ _ (eqToHom_memW _ _) hg)

/-- **`R_• W ⊆ R_• C`**: the arrows of `F^{n+1} W` in degree `n`. -/
def markR : DegMarking (RC X) where
  U n := fun x y (f : HomAt X (n + 1) (show X from x) (show X from y)) => IsW W f
  mult n :=
    { id_mem := fun x => isW_id X W (n + 1) (show X from x)
      comp_mem := fun f g hf hg => isW_comp X W hf hg }
  compat θ := fun _ _ f hf => hmap_mark X W θ.toOrderHom hf

/-- `R_n C`, the degree-`n` category of `R_• C`. -/
abbrev Rn (n : ℕ) : Type u := Deg (RC X) n

lemma Rn_hom (n : ℕ) (x y : RC X) :
    (toDeg n x ⟶ toDeg n y) = HomAt X (n + 1) (show X from x) (show X from y) := rfl

/-- **`S(C, W)`**, degreewise `R_n C[(R_n W)⁻¹]`. -/
abbrev SC := SCatM (markR X W)

/-- **`D(C, W)`** `= diag D_{•,•}`. -/
abbrev DC := DCatM (markR X W)

/-! ### Evaluation of free-word levels `ε_n : R_n C ⥤ C` -/

/-- `ε_n : R_n C ⥤ C`, full evaluation `F^{n+1} C → C` (the augmentation in degree `n`). -/
def evF (n : ℕ) : Rn X n ⥤ (X : Type u) where
  obj x := (show X from x)
  map {x y} f := evalH (q := n) (x := (show X from x)) (y := (show X from y)) f
  map_id x := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app ((epsF X).map_id x) (op ⦋n⦌))
      PUnit.unit
    exact this
  map_comp {x y z} f g := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app ((epsF X).map_comp x y z) (op ⦋n⦌))
      (show ((rHom x y) ⊗ (rHom y z)).obj (op ⦋n⦌) from (f, g))
    exact this

lemma evF_map (n : ℕ) {x y : Rn X n} (f : x ⟶ y) : (evF X n).map f = evalH f := rfl

/-- `ε_n` is a relative functor `(R_n C, R_n W) → (C, W)`. -/
lemma evF_rel (n : ℕ) : (markR X W).U n ≤ W.inverseImage (evF X n) := by
  intro x y f hf
  have h0 : mark W 0 ((NormalizedFreeResolution.FreeRes.aug X n).toFunctor.map f.1.2.2) := opMap_mark X W _ _ hf
  have := mark_isMultiplicative W 0
  exact (mark W 0).comp_mem _ _ (eqToHom_memW (mark W 0) _)
    ((mark W 0).comp_mem _ _ h0 (eqToHom_memW (mark W 0) _))

/-- `ε_p ∘ θ^* = ε_q` (naturality of the augmentation). -/
lemma opF_evF {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    opF (C := RC X) θ ⋙ evF X p = evF X q := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq ?_
  have := ConcreteCategory.congr_hom (((epsF X).map x y).naturality θ.op) f
  exact this

/-! ### `a : D(C, W) ⥤ H(C, W)` -/

/-- `a` in degree `n`: apply `ε_n` to every entry of the width-`n` hammock. -/
def aApp (n : ℕ) {x y : RC X} (w : RWord ((markR X W).U n) n (toDeg n x) (toDeg n y)) :
    RWord W n (show X from x) (show X from y) :=
  w.map (evF X n) (evF_rel X W n)

theorem aApp_natural {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {x y : RC X}
    (w : RWord ((markR X W).U q) q (toDeg q x) (toDeg q y)) :
    aApp X W p (dMapM (markR X W) θ w) = (aApp X W q w).restrict θ := by
  unfold aApp dMapM
  have h1 := RWord.map_restrict (evF X q) (evF_rel X W q) θ w
  have h2 := RWord.map_map (opF θ) ((markR X W).compat θ) (evF X p) (evF_rel X W p)
    (w.restrict θ)
  refine Eq.trans ?_ h1.symm
  refine Eq.trans h2.symm ?_
  exact eq_of_heq (map_heq_of_eq (w.restrict θ) (V'' := W) _ _ (opF_evF X θ))

/-- **`a : D(C,W) ⥤ H(C,W)`**: evaluation of all free-word levels, a simplicial functor. -/
def aFun : EnrichedFunctor SSet.{u} (DC X W) (HCat W) where
  obj x := (show X from x)
  map x y :=
    { app n := TypeCat.ofHom fun w => aApp X W n.unop.len w
      naturality n m θ := by
        ext w
        exact aApp_natural X W θ.unop w }
  map_id x := by
    ext n t
    exact RWord.map_nil (evF X n.unop.len) (evF_rel X W _) (toDeg _ x)
  map_comp x y z := by
    ext n p
    exact RWord.map_comp (evF X n.unop.len) (evF_rel X W _) p.1 p.2

lemma aFun_map_app (x y : DC X W) (n : SimplexCategoryᵒᵖ) (w : (dHomM (markR X W) x y).obj n) :
    ((aFun X W).map x y).app n w = w.map (evF X n.unop.len) (evF_rel X W _) := rfl

/-! ### The forward-column map `C_disc ⥤ H(C, W)` -/

/-- The width-`n` constant forward-column hammock of an arrow of `C`. -/
def cfw (n : ℕ) {x y : X} (f : x ⟶ y) : RWord W n x y :=
  ⟨norm (colWord W n f), norm_isReduced _⟩

lemma cfw_restrict {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) {x y : X}
    (f : x ⟶ y) : (cfw X W q f).restrict θ = cfw X W p f := by
  apply Subtype.ext
  change norm (HammockWord.restrict θ (norm (colWord W q f))) = norm (colWord W p f)
  erw [norm_restrict_norm]
  rfl

lemma cfw_comp (n : ℕ) {x y z : X} (f : x ⟶ y) (g : y ⟶ z) :
    cfw X W n (f ≫ g) = (cfw X W n f).comp (cfw X W n g) := by
  apply Subtype.ext
  change norm (colWord W n (f ≫ g)) = norm ((norm (colWord W n f)).comp (norm (colWord W n g)))
  rw [norm_comp_norm_left, norm_comp_norm_right]
  refine (norm_eq_of_step ?_).symm
  unfold colWord
  rw [CategoryTheory.Functor.map_comp]
  exact Step.compFwd Quiver.Path.nil _ _ Quiver.Path.nil

lemma cfw_id (n : ℕ) (x : X) : cfw X W n (𝟙 x) = RWord.nil n x := by
  apply Subtype.ext
  change norm (colWord W n (𝟙 x)) = _
  rw [colWord, norm_cons, norm_nil, CategoryTheory.Functor.map_id]
  exact push_id _ (Column.IsId.fwd _)

/-- In width zero the forward-column map is `toH0`. -/
lemma cfw_zero {x y : X} (f : x ⟶ y) : cfw X W 0 f = (toH0 W).map f := rfl

/-- **The forward-column simplicial functor** `C_disc ⥤ H(C, W)`: an arrow goes to its constant
forward-column hammock in every width. -/
def fwdFun : EnrichedFunctor SSet.{u} (ConstSC (X : Type u)) (HCat W) where
  obj x := (show X from x)
  map x y :=
    { app n := TypeCat.ofHom fun f => cfw X W n.unop.len f
      naturality n m θ := by
        ext f
        exact (cfw_restrict X W θ.unop f).symm }
  map_id x := by
    ext n t
    exact cfw_id X W n.unop.len x
  map_comp x y z := by
    ext n p
    exact cfw_comp X W n.unop.len p.1 p.2

/-- **`a ∘ j = fwd ∘ ε`** on every simplex. -/
theorem aApp_jApp (n : ℕ) {x y : RC X} (f : toDeg n x ⟶ toDeg n y) :
    aApp X W n (jApp (markR X W) n f) = cfw X W n (evalH f) := by
  apply Subtype.ext
  change norm (HammockColumnNormalization.Hammock.wordMap (evF X n) (evF_rel X W n)
    (norm (colWord ((markR X W).U n) n f))) = norm (colWord W n (evalH f))
  rw [norm_map_norm, wordMap_colWord]
  rfl

theorem jFun_comp_aFun :
    (jFun (markR X W)).comp SSet (aFun X W) = (epsF X).comp SSet (fwdFun X W) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun x y =>
    (Category.comp_id _).trans (by ext n f; exact aApp_jApp X W n.unop.len f)

/-! ### The replacement `Q = Sing |-|` and the source maps -/

open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ in
/-- **`u_D = N_hc(η_D j) σ_C : N C ⟶ N_hc Q D(C, W)`.** -/
def uD : nerve X ⟶ SimplicialNerve (QCat (DC X W)) :=
  sigma X ≫ nhcMap ((jFun (markR X W)).comp SSet (unit (DC X W)))

open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ in
/-- **`u_S = N_hc(η_S ℓ) σ_C : N C ⟶ N_hc Q S(C, W)`.** -/
def uS : nerve X ⟶ SimplicialNerve (QCat (SC X W)) :=
  sigma X ≫ nhcMap ((lFun (markR X W)).comp SSet (unit (SC X W)))

open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ in
/-- **The source map `N C ⟶ N_hc Q H(C, W)`**: the discrete-enrichment nerve identification
`N C ⟶ N_hc C_disc`, then the forward-column map followed by the actual unit of `Q`. -/
def uH : nerve (ConstSC (X : Type u)) ⟶ SimplicialNerve (QCat (HCat W)) :=
  @MappingComplexComponents.nerveToCoherent (ConstSC (X : Type u)) _ _ ≫
    nhcMap ((fwdFun X W).comp SSet (unit (HCat W)))

/-! ### Compatibility of the source maps -/

section Compat

variable {C₁ C₂ C₃ : Type u} [Category.{u} C₁] [Category.{u} C₂] [Category.{u} C₃]
  [SimplicialCategory C₁] [SimplicialCategory C₂] [SimplicialCategory C₃]

lemma nhcMap_comp (F : EnrichedFunctor SSet C₁ C₂) (G : EnrichedFunctor SSet C₂ C₃) :
    nhcMap (F.comp SSet G) = nhcMap F ≫ nhcMap G := by
  ext K H
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
    (Category.comp_id _).trans (Category.assoc _ _ _).symm

lemma comp_assoc' {C₄ : Type u} [Category.{u} C₄] [SimplicialCategory C₄]
    (F : EnrichedFunctor SSet C₁ C₂) (G : EnrichedFunctor SSet C₂ C₃)
    (H : EnrichedFunctor SSet C₃ C₄) :
    (F.comp SSet G).comp SSet H = F.comp SSet (G.comp SSet H) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => (Category.comp_id _).trans (Category.assoc _ _ _)

end Compat

open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ in
/-- **`N_hc(Q b) ∘ u_D = u_S`.** -/
theorem uD_qb : uD X W ≫ nhcMap (qMap (bFun (markR X W))) = uS X W := by
  unfold uD uS
  rw [Category.assoc, ← nhcMap_comp, comp_assoc', ← unit_naturality, ← comp_assoc',
    jFun_comp_bFun]

open StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ in
/-- **`N_hc(Q a) ∘ u_D = u_H`.** -/
theorem uD_qa : uD X W ≫ nhcMap (qMap (aFun X W)) = uH X W := by
  unfold uD uH
  rw [Category.assoc, ← nhcMap_comp, comp_assoc', ← unit_naturality, ← comp_assoc',
    jFun_comp_aFun, comp_assoc', nhcMap_comp, ← Category.assoc]
  exact congrArg (fun t => t ≫ nhcMap ((fwdFun X W).comp SSet (unit (HCat W)))) sigma_eps

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
