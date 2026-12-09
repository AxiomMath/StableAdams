module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.NerveMarking
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.StdSimplexZero
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ComparisonFactorization
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeRetraction
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.RowEvaluationWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.DegreewiseFree
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Total localizations of contractible categories

For `X : Cat.{u, u}` with an object `c` and a natural transformation `α : const c ⟶ 𝟭 X`
(for instance `X` with an initial object, or any codiscrete category), and `W = ⊤`:

* **`ham_top_wcontr`**: every hammock `H(X, ⊤)(x, y)` is weakly contractible (a relative
  retraction onto the free path category on the empty quiver over one vertex, whose
  hammocks are computed by `weak_evMap_paths`);
* **`stdLoc_top_wcontr`**: every hom of the standard localization `S(X, ⊤)` is weakly
  contractible (`a : D ⥤ H` and `b : D ⥤ S` homwise weak);
* **`totN_wcontr`**: every hom of the total degreewise localization `S(𝔖 N X, 𝔖 N X)`
  (marking `markN X ⊤`) is weakly contractible (`sigmaN_weak`);
* `JU`: the walking isomorphism `𝒥` with homs lifted to universe `u` (an object of
  `Cat.{u, u}`), with the cone `juCone` from its object `ju0`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization

open StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

/-! ### Generic contractibility helpers -/

lemma wcontr_of_weak' {A B : SSet.{u}} (f : A ⟶ B) (hf : SSetW.IsWeakEquivalence f)
    (hA : WContr A) : WContr B := by
  have : toPt A = f ≫ toPt B := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold WContr at hA ⊢
  rw [this] at hA
  exact SSetW.IsWeakEquivalence.of_comp_right hf hA

lemma weak_of_wcontr {A B : SSet.{u}} (f : A ⟶ B) (hA : WContr A) (hB : WContr B) :
    SSetW.IsWeakEquivalence f := by
  have : toPt A = f ≫ toPt B := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold WContr at hA hB
  rw [this] at hA
  exact SSetW.IsWeakEquivalence.of_comp_left hB hA

/-- A constant simplicial set on a one-point type is weakly contractible. -/
lemma wcontr_const {T : Type u} [Subsingleton T] (t : T) :
    WContr ((Functor.const SimplexCategoryᵒᵖ).obj T) := by
  have : IsIso (toPt ((Functor.const SimplexCategoryᵒᵖ).obj T)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => Subsingleton.elim (α := T) a b, fun z => ⟨t, Subsingleton.elim _ _⟩⟩
  exact SSetW.isWeakEquivalence_of_isIso _

/-- Localizing at isomorphisms is bijective on homs (ordinary categories). -/
lemma Q_bijective_of_iso {C : Type u} [Category.{u} C] (V : MorphismProperty C)
    (hiso : ∀ {x y : C} (f : x ⟶ y), V f → IsIso f) (x y : C) :
    Function.Bijective (fun f : x ⟶ y => V.Q.map f) := by
  have hinv : V.IsInvertedBy (𝟭 C) := fun _ _ f hf => hiso f hf
  let L := Localization.Construction.lift (𝟭 C) hinv
  have h1 : V.Q ⋙ L = 𝟭 _ := Localization.Construction.fac _ _
  have h2 : L ⋙ V.Q = 𝟭 _ := by
    apply Localization.Construction.uniq
    rw [← Functor.assoc, h1, Functor.id_comp, Functor.comp_id]
  exact FreeResolutionHammockComparison.FreeDeg.map_bijective_of_inv V.Q L h1 h2 x y

/-! ### The base: paths in the empty quiver on one vertex -/

/-- One vertex, no arrows. -/
def Pt0 : Type u := PUnit.{u + 1}

instance instQuiverPt0 : Quiver Pt0.{u} where
  Hom _ _ := PEmpty.{u + 1}

/-- The vertex. -/
def pt0 : Paths Pt0.{u} := (PUnit.unit : Pt0.{u})

lemma pt0_eq (x : Paths Pt0.{u}) : x = pt0 := rfl

lemma path_heq_nil : ∀ {a b : Pt0.{u}} (p : Quiver.Path a b),
    HEq p (Quiver.Path.nil : Quiver.Path a a) := by
  intro a b p
  cases p with
  | nil => exact HEq.rfl
  | cons _ e => exact (e : PEmpty).elim

instance pt0_hom_subsingleton (x y : Paths Pt0.{u}) : Subsingleton (x ⟶ y) :=
  ⟨fun p q => eq_of_heq ((path_heq_nil (a := (x : Pt0.{u})) (b := (y : Pt0.{u})) p).trans
    (path_heq_nil (a := (x : Pt0.{u})) (b := (y : Pt0.{u})) q).symm)⟩

lemma pt0_isIso {x y : Paths Pt0.{u}} (f : x ⟶ y) : IsIso f := by
  have hxy : x = y := rfl
  subst hxy
  rw [Subsingleton.elim f (𝟙 x)]
  infer_instance

/-- **The hammock of the one-vertex free category is weakly contractible.** -/
lemma ham_pt0_wcontr :
    WContr (hom (⊤ : MorphismProperty (Paths Pt0.{u})) pt0.{u} pt0.{u}) := by
  refine wcontr_of_weak _ (weak_evMap_paths (Q := Pt0.{u}) (pt0.{u} : Pt0.{u}) (pt0.{u} : Pt0.{u})) ?_
  have : Subsingleton (((⊤ : MorphismProperty (Paths Pt0.{u})).Q.obj pt0.{u}) ⟶
      ((⊤ : MorphismProperty (Paths Pt0.{u})).Q.obj pt0.{u})) := by
    constructor
    intro a b
    obtain ⟨a', rfl⟩ := (Q_bijective_of_iso _ (fun f _ => pt0_isIso f) pt0.{u} pt0.{u}).2 a
    obtain ⟨b', rfl⟩ := (Q_bijective_of_iso _ (fun f _ => pt0_isIso f) pt0.{u} pt0.{u}).2 b
    rw [Subsingleton.elim a' b']
  exact wcontr_const (𝟙 _)

/-! ### Hammocks of categories with a natural cone from one object -/

variable (X : Cat.{u, u})

/-- `X ⥤ Path(∅)`, constant. -/
def rPt : (X : Type u) ⥤ Paths Pt0.{u} := (Functor.const (X : Type u)).obj pt0

/-- `Path(∅) ⥤ X`, the object `c`. -/
def jPt (c : X) : Paths Pt0.{u} ⥤ (X : Type u) := (Functor.const (Paths Pt0.{u})).obj c

lemma jPt_rPt (c : X) : jPt X c ⋙ rPt X = 𝟭 (Paths Pt0.{u}) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- The cone `α` as `rPt ⋙ jPt ⟶ 𝟭`. -/
def alphaPt (c : X) (α : (Functor.const (X : Type u)).obj c ⟶ 𝟭 (X : Type u)) : rPt X ⋙ jPt X c ⟶ 𝟭 (X : Type u) where
  app x := α.app x
  naturality _ _ f := α.naturality f

lemma rPt_rel : (⊤ : MorphismProperty (X : Type u)) ≤
    (⊤ : MorphismProperty (Paths Pt0.{u})).inverseImage (rPt X) := fun _ _ _ _ => trivial

lemma jPt_rel (c : X) : (⊤ : MorphismProperty (Paths Pt0.{u})) ≤
    (⊤ : MorphismProperty (X : Type u)).inverseImage (jPt X c) := fun _ _ _ _ => trivial

/-- **Hammocks at all arrows of a category with a natural cone are weakly contractible.** -/
theorem ham_top_wcontr (c : X) (α : (Functor.const (X : Type u)).obj c ⟶ 𝟭 (X : Type u))
    (x y : (X : Type u)) :
    WContr (hom (⊤ : MorphismProperty (X : Type u)) x y) :=
  wcontr_of_weak _ (SimplicialIndexBarEvaluation.LeafCollapse.weak_homMap_of_retraction (rPt X) (rPt_rel X) (jPt X c)
    (jPt_rel X c) (jPt_rPt X c) (alphaPt X c α) (fun _ => trivial) x y) ham_pt0_wcontr

/-- **The standard localization `S(X, ⊤)` has weakly contractible homs.** -/
theorem stdLoc_top_wcontr (c : X) (α : (Functor.const (X : Type u)).obj c ⟶ 𝟭 (X : Type u))
    (a b : SC X ⊤) : WContr (SimplicialCategory.sHom a b) := by
  have hD : WContr (SimplicialCategory.sHom (show DC X ⊤ from a) (show DC X ⊤ from b)) :=
    wcontr_of_weak _ (FreeResolutionHammockComparison.AugW.weak_aFun X ⊤ a b) (ham_top_wcontr X c α a b)
  exact wcontr_of_weak' _ (FreeResolutionHammockComparison.BW.weak_bFun X ⊤ a b) hD

/-- **The total degreewise localization `S(𝔖 N X, 𝔖 N X)` has weakly contractible homs.** -/
theorem totN_wcontr (c : X) (α : (Functor.const (X : Type u)).obj c ⟶ 𝟭 (X : Type u))
    (a b : SCatM (RigidificationFreePair.markN X ⊤)) :
    WContr (SimplicialCategory.sHom a b) :=
  wcontr_of_weak _ (RigidificationFreePair.sigmaN_weak X ⊤ a b) (stdLoc_top_wcontr X c α _ _)

/-! ### The walking isomorphism -/

/-- **The walking isomorphism `𝒥` in `Cat.{u, u}`** (homs lifted to universe `u`). -/
abbrev JU : Cat.{u, u} := Cat.of (ULiftHom.{u} StableAdams.SectionedFibrationClassification.QCat.𝒥.{u})

/-- The object `0` of `JU`. -/
def ju0 : (JU.{u} : Type u) :=
  show ULiftHom.{u} StableAdams.SectionedFibrationClassification.QCat.𝒥.{u} from (Codiscrete.mk (ULift.up 0) : StableAdams.SectionedFibrationClassification.QCat.𝒥.{u})

/-- The cone from `0`. -/
def juCone : (Functor.const (JU.{u} : Type u)).obj ju0 ⟶ 𝟭 (JU.{u} : Type u) where
  app _ := ULift.up ⟨⟩
  naturality _ _ _ := ULift.ext (Subsingleton.elim _ _)

end StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization
