module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactor
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.RowEvaluation
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.HammockResolution
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactorRowEvaluation
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.AugmentationWeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Each degree of the free resolution is a free relative category

Fix a
relative category `(C, W)` (`X : Cat.{u, u}`) and a degree `n`. The degree-`n` category
`R_n C = Deg (RC X) n` (arrows of `F^{n+1} C = Path(U'(F^n C))` with endpoints read in `C`) is
literally free on its generating arrows (the nonidentity arrows of `F^n C`), and `R_n W` is the
free factor on the marked generators. Concretely, with

* `Mx x y`: the marked generators (nonidentity arrows of `F^n C` lying in `F^n W`) from `x` to `y`,
* `Ex x y`: the unmarked generators,

we build mutually inverse relative functors, identity on objects,

* `Φ : Path(Mx ⊔ Ex) ⥤ R_n C` (`phi`), and `Ψ : R_n C ⥤ Path(Mx ⊔ Ex)` (`psi`),

with `Ψ ⋙ Φ = 𝟭`, `Φ ⋙ Ψ = 𝟭`, carrying `R_n W` onto `Path(Mx)` (`FreeFactorHammockSplitting.FF.WM`) and back.
Consequently (`weak_evMap_deg`): **the actual row evaluation map
`H(R_n C, R_n W)(x, y) → R_n C[(R_n W)⁻¹](x, y)_disc` is weak**, by the free-factor theorem
`FreeFactorHammockSplitting.FF.free_factor_hammock_row_evaluation_weak` transported along the isomorphism (the
hammock map `homMap Ψ` and the localization map are bijective, and evaluation commutes with `Ψ`).
-/

open CategoryTheory Opposite Simplicial Quiver

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.FreeDeg

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat
  StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.HammockPi0

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative] (n : ℕ)

/-- The marked generators of `R_n C` from `x` to `y`. -/
def Mx (x y : (X : Type u)) : Type u :=
  {e : Σ a b : Fpow n X, NonIdHom a b // toX X e.1 = x ∧ toX X e.2.1 = y ∧ mark W n e.2.2.val}

/-- The unmarked generators of `R_n C` from `x` to `y`. -/
def Ex (x y : (X : Type u)) : Type u :=
  {e : Σ a b : Fpow n X, NonIdHom a b // toX X e.1 = x ∧ toX X e.2.1 = y ∧ ¬ mark W n e.2.2.val}

/-- The free relative category `Path(Mx ⊔ Ex)`. -/
abbrev Fr : Type u := Cf (Mx X W n) (Ex X W n)

/-- The marking `Path(Mx)`. -/
abbrev Wr : MorphismProperty (Fr X W n) := WM (Mx X W n) (Ex X W n)

/-- `R_n C` and its marking `R_n W`. -/
abbrev A : Type u := Deg (RC X) n

abbrev UA : MorphismProperty (A X n) := (markR X W).U n

lemma A_hom (x y : A X n) :
    (x ⟶ y) = HomAt X (n + 1) (x : (X : Type u)) (y : (X : Type u)) := rfl

/-! ### `Φ : Path(Mx ⊔ Ex) ⥤ R_n C` -/

/-- A generator as an arrow of `R_n C`. -/
def genA {x y : (X : Type u)} (e : Σ a b : Fpow n X, NonIdHom a b) (ha : toX X e.1 = x)
    (hb : toX X e.2.1 = y) : HomAt X (n + 1) x y :=
  ⟨⟨e.1, e.2.1, (Paths.of (NonId (Fpow n X))).map e.2.2⟩, ha, hb⟩

/-- On generators. -/
def phiQ : MEQ (Mx X W n) (Ex X W n) ⥤q A X n where
  obj x := (x : (X : Type u))
  map {x y} l := match l with
    | Sum.inl m => genA X n m.1 m.2.1 m.2.2.1
    | Sum.inr e => genA X n e.1 e.2.1 e.2.2.1

/-- **`Φ : Path(Mx ⊔ Ex) ⥤ R_n C`.** -/
def phi : Fr X W n ⥤ A X n := Paths.lift (phiQ X W n)

/-! ### `Ψ : R_n C ⥤ Path(Mx ⊔ Ex)` -/

/-- The free category `F^{n+1} C`, written as a path category. -/
abbrev P : Type u := Paths (NonId (Fpow n X))

open Classical in
/-- On generators of `F^{n+1} C`: the letter of a generator. -/
def psiL : NonId (Fpow n X) ⥤q MEQ (Mx X W n) (Ex X W n) where
  obj a := (toX X (n := n) (a : Fpow n X) : (X : Type u))
  map {a b} e := if h : mark W n e.val then Sum.inl ⟨⟨a, b, e⟩, rfl, rfl, h⟩
    else Sum.inr ⟨⟨a, b, e⟩, rfl, rfl, h⟩

/-- An object of `C` as an object of `Path(Mx ⊔ Ex)`. -/
def mq (x : (X : Type u)) : Fr X W n := (x : MEQ (Mx X W n) (Ex X W n))

/-- `F^{n+1} C ⥤ Path(Mx ⊔ Ex)`. -/
def psiP : (Fpow (n + 1) X : Type u) ⥤ Fr X W n :=
  (Paths.lift (psiL X W n ⋙q Paths.of _) : P X n ⥤ Fr X W n)

lemma psiP_obj (a : Fpow (n + 1) X) : (psiP X W n).obj a = mq X W n (toX X a) := rfl

/-- `Ψ` on arrows: an arrow of `F^{n+1} C` with endpoints read in `C`. -/
def psiH {x y : (X : Type u)} (f : HomAt X (n + 1) x y) : mq X W n x ⟶ mq X W n y :=
  eqToHom ((psiP_obj X W n _).trans (congrArg (mq X W n) f.2.1)).symm ≫
    (psiP X W n).map f.1.2.2 ≫ eqToHom ((psiP_obj X W n _).trans (congrArg (mq X W n) f.2.2))

lemma psiH_mk (a b : Fpow (n + 1) X) (p : a ⟶ b) :
    psiH X W n (⟨⟨a, b, p⟩, rfl, rfl⟩ : HomAt X (n + 1) (toX X a) (toX X b)) =
      eqToHom (psiP_obj X W n a).symm ≫ (psiP X W n).map p ≫ eqToHom (psiP_obj X W n b) := rfl

lemma homComp_mk {a b d : Fpow (n + 1) X} (f : a ⟶ b) (g : b ⟶ d) :
    homComp X (⟨⟨a, b, f⟩, rfl, rfl⟩ : HomAt X (n + 1) (toX X a) (toX X b))
      (⟨⟨b, d, g⟩, rfl, rfl⟩ : HomAt X (n + 1) (toX X b) (toX X d)) =
      ⟨⟨a, d, f ≫ g⟩, rfl, rfl⟩ := by
  apply homMap_ext
  change mk X (f ≫ eqToHom _ ≫ g) = mk X (f ≫ g)
  rw [eqToHom_refl, Category.id_comp]

lemma psiH_comp {x y z : (X : Type u)} (f : HomAt X (n + 1) x y) (g : HomAt X (n + 1) y z) :
    psiH X W n (homComp X f g) = psiH X W n f ≫ psiH X W n g := by
  obtain ⟨⟨a, b, f⟩, rfl, rfl⟩ := f
  obtain ⟨⟨c, d, g⟩, hc, rfl⟩ := g
  obtain rfl : c = b := toX_injective X hc
  rw [homComp_mk, psiH_mk, psiH_mk, psiH_mk, Functor.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

lemma psiH_id (x : (X : Type u)) : psiH X W n (homId X (n + 1) x) = 𝟙 _ := by
  unfold psiH
  change _ ≫ (psiP X W n).map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- **`Ψ : R_n C ⥤ Path(Mx ⊔ Ex)`**, identity on objects. -/
def psi : A X n ⥤ Fr X W n where
  obj x := mq X W n (x : (X : Type u))
  map {x y} f := psiH X W n (f : HomAt X (n + 1) _ _)
  map_id x := psiH_id X W n x
  map_comp {x y z} f g := psiH_comp X W n f g

/-! ### The two composites -/

/-- A path of generators as an arrow of `F^{n+1} C`. -/
def toF {a b : NonId (Fpow n X)} (p : Path a b) :
    @Quiver.Hom (Fpow (n + 1) X) _ a b := p

lemma psiH_mk' (a b : Fpow (n + 1) X) (p : a ⟶ b) :
    psiH X W n (⟨⟨a, b, p⟩, rfl, rfl⟩ : HomAt X (n + 1) (toX X a) (toX X b)) =
      (psiP X W n).map p := by
  rw [psiH_mk]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma phi_letter {b c : NonId (Fpow n X)} (e : b ⟶ c) :
    (phi X W n).map ((psiL X W n).map e).toPath =
      (⟨⟨b, c, toF X n e.toPath⟩, rfl, rfl⟩ :
        HomAt X (n + 1) (toX X (n := n) (b : Fpow n X)) (toX X (n := n) (c : Fpow n X))) := by
  change (Paths.lift (phiQ X W n)).map _ = _
  rw [Paths.lift_toPath]
  dsimp only [psiL]
  split_ifs <;> rfl

lemma phi_psiP (a b : NonId (Fpow n X)) (p : Path a b) :
    (phi X W n).map ((psiP X W n).map (toF X n p)) =
      (⟨⟨a, b, toF X n p⟩, rfl, rfl⟩ :
        HomAt X (n + 1) (toX X (n := n) (a : Fpow n X)) (toX X (n := n) (b : Fpow n X))) := by
  induction p with
  | nil =>
    apply homMap_ext
    exact mk_id_congr (ofX_toX X _)
  | @cons b' c' p e ih =>
    change (phi X W n).map ((psiP X W n).map (toF X n p) ≫
      ((psiL X W n).map e).toPath) = _
    erw [CategoryTheory.Functor.map_comp, ih, phi_letter]
    exact homComp_mk X n (toF X n p) (toF X n e.toPath)

lemma phi_psiH {x y : (X : Type u)} (f : HomAt X (n + 1) x y) :
    (phi X W n).map (psiH X W n f) = f := by
  obtain ⟨⟨a, b, p⟩, rfl, rfl⟩ := f
  rw [psiH_mk']
  exact phi_psiP X W n a b p

theorem psi_phi : psi X W n ⋙ phi X W n = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (phi_psiH X W n f)

lemma psiP_of {a b : NonId (Fpow n X)} (e : a ⟶ b) :
    (psiP X W n).map (toF X n e.toPath) = ((psiL X W n).map e).toPath := by
  change (Paths.lift (psiL X W n ⋙q Paths.of _)).map e.toPath = _
  rw [Paths.lift_toPath]
  rfl

lemma psiH_phiQ {x y : MEQ (Mx X W n) (Ex X W n)} (l : x ⟶ y) :
    psiH X W n ((phiQ X W n).map l) = l.toPath := by
  rcases l with ⟨⟨a, b, e⟩, ha, hb, hm⟩ | ⟨⟨a, b, e⟩, ha, hb, hm⟩
  · subst ha hb
    change psiH X W n (⟨⟨a, b, toF X n (@Quiver.Hom.toPath (NonId (Fpow n X)) _ a b e)⟩,
      rfl, rfl⟩ : HomAt X (n + 1) _ _) = _
    refine (psiH_mk' X W n a b (toF X n _)).trans ((psiP_of X W n e).trans ?_)
    dsimp only [psiL]
    rw [dite_eq_left hm]
  · subst ha hb
    change psiH X W n (⟨⟨a, b, toF X n (@Quiver.Hom.toPath (NonId (Fpow n X)) _ a b e)⟩,
      rfl, rfl⟩ : HomAt X (n + 1) _ _) = _
    refine (psiH_mk' X W n a b (toF X n _)).trans ((psiP_of X W n e).trans ?_)
    dsimp only [psiL]
    rw [dite_eq_right hm]

theorem phi_psi : phi X W n ⋙ psi X W n = 𝟭 _ := by
  refine Paths.ext_functor rfl fun x y l => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (congrArg (psiH X W n) (Paths.lift_toPath (phiQ X W n) l)).trans (psiH_phiQ X W n l)

/-! ### The markings correspond -/

lemma isM_psiP (a b : NonId (Fpow n X)) (p : Path a b) (hp : AllIn (mark W n) p) :
    IsM ((psiP X W n).map (toF X n p)) := by
  induction p with
  | nil => rfl
  | @cons b' c' p e ih =>
    change IsM (((psiP X W n).map (toF X n p)).comp ((psiL X W n).map e).toPath)
    refine (isM_comp _ _).2 ⟨ih hp.1, ?_⟩
    dsimp only [psiL]
    rw [dite_eq_left hp.2]
    rfl

lemma isM_psiH {x y : (X : Type u)} (f : HomAt X (n + 1) x y) (hf : IsW W f) :
    IsM (psiH X W n f) := by
  obtain ⟨⟨a, b, p⟩, rfl, rfl⟩ := f
  rw [psiH_mk']
  exact isM_psiP X W n a b p hf

/-- **`Ψ` carries `R_n W` into `Path(Mx)`.** -/
lemma psi_rel : UA X W n ≤ (Wr X W n).inverseImage (psi X W n) :=
  fun _ _ f hf => isM_psiH X W n f hf

omit [W.IsMultiplicative] in
lemma isW_genA {x y : (X : Type u)} (m : Mx X W n x y) : IsW W (genA X n m.1 m.2.1 m.2.2.1) :=
  ⟨trivial, m.2.2.2⟩

lemma isW_phi {x y : MEQ (Mx X W n) (Ex X W n)} (p : Path x y) (hp : IsM p) :
    (UA X W n) ((phi X W n).map p) := by
  induction p with
  | nil => exact isW_id X W (n + 1) _
  | @cons b' c' p l ih =>
    rcases hom_cases l with ⟨m, rfl⟩ | ⟨e, rfl⟩
    · exact isW_comp X W (ih ((isM_cons_m p m).1 hp)) (isW_genA X W n m)
    · exact absurd hp (not_isM_cons_e p e)

/-- **`Φ` carries `Path(Mx)` into `R_n W`.** -/
lemma phi_rel : Wr X W n ≤ (UA X W n).inverseImage (phi X W n) :=
  fun _ _ p hp => isW_phi X W n p hp

/-! ### Transport of row evaluation -/

lemma map_bijective_of_inv {A₁ A₂ : Type*} [Category A₁] [Category A₂] (F : A₁ ⥤ A₂)
    (G : A₂ ⥤ A₁) (h1 : F ⋙ G = 𝟭 A₁) (h2 : G ⋙ F = 𝟭 A₂) (a a' : A₁) :
    Function.Bijective (F.map : (a ⟶ a') → (F.obj a ⟶ F.obj a')) :=
  (CategoryTheory.Equivalence.mk F G (eqToIso h1.symm) (eqToIso h2)).fullyFaithfulFunctor.map_bijective a a'

/-- `Ψ` on localizations. -/
abbrev Lpsi : (UA X W n).Localization ⥤ (Wr X W n).Localization :=
  Localization.Construction.lift (psi X W n ⋙ (Wr X W n).Q) (inverts_of_rel _ (psi_rel X W n))

/-- `Φ` on localizations. -/
abbrev Lphi : (Wr X W n).Localization ⥤ (UA X W n).Localization :=
  Localization.Construction.lift (phi X W n ⋙ (UA X W n).Q) (inverts_of_rel _ (phi_rel X W n))

lemma Lpsi_Lphi : Lpsi X W n ⋙ Lphi X W n = 𝟭 _ := by
  apply Localization.Construction.uniq
  rw [← Functor.assoc, Localization.Construction.fac, Functor.assoc,
    Localization.Construction.fac, ← Functor.assoc, psi_phi, Functor.id_comp, Functor.comp_id]

lemma Lphi_Lpsi : Lphi X W n ⋙ Lpsi X W n = 𝟭 _ := by
  apply Localization.Construction.uniq
  rw [← Functor.assoc, Localization.Construction.fac, Functor.assoc,
    Localization.Construction.fac, ← Functor.assoc, phi_psi, Functor.id_comp, Functor.comp_id]

/-- The localization bijection `R_n C[R_n W⁻¹](x, y) ≃ Path(Mx ⊔ Ex)[Path(Mx)⁻¹](x, y)`. -/
def locE (x y : A X n) :
    ((UA X W n).Q.obj x ⟶ (UA X W n).Q.obj y) ≃
      ((Wr X W n).Q.obj ((psi X W n).obj x) ⟶ (Wr X W n).Q.obj ((psi X W n).obj y)) :=
  Equiv.ofBijective _ (map_bijective_of_inv (Lpsi X W n) (Lphi X W n) (Lpsi_Lphi X W n)
    (Lphi_Lpsi X W n) _ _)

lemma homMap_psi_bijective (x y : A X n) (k : SimplexCategoryᵒᵖ) :
    Function.Bijective ((homMap (psi X W n) (psi_rel X W n) x y).app k) := by
  have h1 : ∀ w : RWord (UA X W n) k.unop.len x y,
      (w.map (psi X W n) (psi_rel X W n)).map (phi X W n) (phi_rel X W n) = w := fun w =>
    (RWord.map_map _ _ _ _ w).symm.trans (eq_of_heq ((map_heq_of_eq w (V'' := UA X W n)
      (F := psi X W n ⋙ phi X W n) (G := 𝟭 _) (fun _ _ _ h => phi_rel X W n _ (psi_rel X W n _ h)) (fun _ _ _ h => h)
      (psi_phi X W n)).trans (heq_of_eq (RWord.map_id w))))
  have h2 : ∀ w : RWord (Wr X W n) k.unop.len ((psi X W n).obj x) ((psi X W n).obj y),
      (w.map (phi X W n) (phi_rel X W n)).map (psi X W n) (psi_rel X W n) = w := fun w =>
    (RWord.map_map _ _ _ _ w).symm.trans (eq_of_heq ((map_heq_of_eq w (V'' := Wr X W n)
      (F := phi X W n ⋙ psi X W n) (G := 𝟭 _) (fun _ _ _ h => psi_rel X W n _ (phi_rel X W n _ h)) (fun _ _ _ h => h)
      (phi_psi X W n)).trans (heq_of_eq (RWord.map_id w))))
  constructor
  · intro w w' h
    have := congrArg (fun v : RWord (Wr X W n) k.unop.len ((psi X W n).obj x)
      ((psi X W n).obj y) => v.map (phi X W n) (phi_rel X W n)) h
    exact (h1 w).symm.trans (this.trans (h1 w'))
  · intro w
    exact ⟨_, h2 w⟩

/-- **Row evaluation in each degree of the free resolution is weak**: the actual map
`H(R_n C, R_n W)(x, y) → R_n C[(R_n W)⁻¹](x, y)_disc`. -/
theorem weak_evMap_deg (x y : A X n) : SSetW.IsWeakEquivalence (evMap (UA X W n) x y) := by
  have hsq : evMap (UA X W n) x y ≫ (discIso (locE X W n x y)).hom =
      homMap (psi X W n) (psi_rel X W n) x y ≫
        evMap (Wr X W n) ((psi X W n).obj x) ((psi X W n).obj y) := by
    ext k w
    exact (evRow_rmap (psi X W n) (psi_rel X W n) 0 w).symm
  have hiso : IsIso (homMap (psi X W n) (psi_rel X W n) x y) :=
    AugW.isIso_of_bijective_app _ (homMap_psi_bijective X W n x y)
  have hw : SSetW.IsWeakEquivalence
      (evMap (Wr X W n) ((psi X W n).obj x) ((psi X W n).obj y)) :=
    free_factor_hammock_row_evaluation_weak (M := Mx X W n) (E := Ex X W n) x y
  have e : evMap (UA X W n) x y = homMap (psi X W n) (psi_rel X W n) x y ≫
      evMap (Wr X W n) ((psi X W n).obj x) ((psi X W n).obj y) ≫
        (discIso (locE X W n x y)).inv := by
    rw [← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hw.comp (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionHammockComparison.FreeDeg
