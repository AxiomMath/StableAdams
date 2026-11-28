module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The subset formula for `sk_{<b}`


For every `n`, `(sk_{<b} A)(n₊)` is the colimit over the poset `SubIdx n b` of pointed subsets
`S ⊆ n₊` (`0 ∈ S`) with `|S| - 1 < b`, of `A(S)`, where `S` is identified with the rank
skeleton `(|S|-1)₊` by the increasing order of its elements (`SubIdx.label`), and the induced
maps are the conjugated pointed maps `SubIdx.factorHom`.

Proof: the functor `toCostrFunctor` from subsets to the comma category
`(k₊ → n₊)` has a left adjoint (the pointed image), hence is final.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

/-- Pointed subsets `S ⊆ n₊` (`0 ∈ S`) with `|S| ≤ b`, i.e. rank `|S| - 1 < b`, ordered by
inclusion. -/
abbrev SubIdx (n b : ℕ) : Type := {S : Finset (Fin (n + 1)) // 0 ∈ S ∧ S.card ≤ b}

namespace SubIdx

variable {n b : ℕ}

lemma le_iff (S T : SubIdx n b) : S ≤ T ↔ S.1 ⊆ T.1 := Iff.rfl

/-- The rank `|S| - 1`. -/
def rank (S : SubIdx n b) : ℕ := S.1.card - 1

lemma card_eq (S : SubIdx n b) : S.1.card = S.rank + 1 := by
  have := Finset.card_pos.mpr ⟨0, S.2.1⟩
  unfold rank; omega

lemma rank_lt (S : SubIdx n b) : S.rank < b := by
  have := S.2.2; have := card_eq S; omega

/-- The increasing labelling `(|S|-1)₊ ≅ S ⊆ n₊`. -/
def label (S : SubIdx n b) : Fin (S.rank + 1) ↪o Fin (n + 1) := S.1.orderEmbOfFin (card_eq S)

lemma label_zero (S : SubIdx n b) : S.label 0 = 0 := by
  rw [show (0 : Fin (S.rank + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl, label,
    Finset.orderEmbOfFin_zero]
  exact le_antisymm (Finset.min'_le _ _ S.2.1) (Fin.zero_le _)

lemma label_mem (S : SubIdx n b) (j : Fin (S.rank + 1)) : S.label j ∈ S.1 :=
  Finset.orderEmbOfFin_mem _ _ _

/-- Factor a function with values in `S` through the labelling. -/
def factor (S : SubIdx n b) {k : ℕ} (f : Fin (k + 1) → Fin (n + 1)) (hf : ∀ x, f x ∈ S.1) :
    Fin (k + 1) → Fin (S.rank + 1) :=
  fun x => (S.1.orderIsoOfFin (card_eq S)).symm ⟨f x, hf x⟩

@[simp] lemma label_factor (S : SubIdx n b) {k : ℕ} (f : Fin (k + 1) → Fin (n + 1))
    (hf : ∀ x, f x ∈ S.1) (x : Fin (k + 1)) : S.label (S.factor f hf x) = f x := by
  change (((S.1.orderIsoOfFin (card_eq S)) ((S.1.orderIsoOfFin (card_eq S)).symm
    ⟨f x, hf x⟩) : S.1) : Fin (n + 1)) = f x
  simp

/-- The pointed inclusion `(|S|-1)₊ → n₊`. -/
def inclS (S : SubIdx n b) : FinPt.of S.rank ⟶ FinPt.of n := ⟨S.label, S.label_zero⟩

/-- The truncation object `(|S|-1)₊`. -/
abbrev obj' (S : SubIdx n b) : FinPtLT b := tobj b S.rank S.rank_lt

/-- `S` as an object of the comma category `(k₊ → n₊)`. -/
def toCostr (S : SubIdx n b) : CostructuredArrow (incl b) (FinPt.of n) :=
  CostructuredArrow.mk (Y := S.obj') S.inclS

/-- The conjugated pointed map factoring `f` through `S`. -/
def factorHom (S : SubIdx n b) (X : FinPtLT b) (f : X.obj ⟶ FinPt.of n)
    (hf : ∀ x, f.toFun x ∈ S.1) : X ⟶ S.obj' :=
  ObjectProperty.homMk ⟨S.factor f.toFun hf, by
    apply S.label.injective
    rw [label_factor, f.map_zero, label_zero]⟩

@[simp] lemma factorHom_w (S : SubIdx n b) (X : FinPtLT b) (f : X.obj ⟶ FinPt.of n)
    (hf : ∀ x, f.toFun x ∈ S.1) : (incl b).map (S.factorHom X f hf) ≫ S.inclS = f :=
  FinPt.hom_ext fun x => label_factor S f.toFun hf x

lemma hom_ext_toCostr (S : SubIdx n b) {X : CostructuredArrow (incl b) (FinPt.of n)}
    (φ ψ : X ⟶ S.toCostr) : φ = ψ := by
  apply CostructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  refine FinPt.hom_ext fun x => ?_
  apply S.label.injective
  have h1 := congrArg (fun g => FinPt.Hom.toFun g x) (CostructuredArrow.w φ)
  have h2 := congrArg (fun g => FinPt.Hom.toFun g x) (CostructuredArrow.w ψ)
  exact h1.trans h2.symm

instance (S : SubIdx n b) (X : CostructuredArrow (incl b) (FinPt.of n)) :
    Subsingleton (X ⟶ S.toCostr) := ⟨hom_ext_toCostr S⟩

/-- The comma-category arrow for `S ≤ T`. -/
def toCostrMap {S T : SubIdx n b} (h : S ≤ T) : S.toCostr ⟶ T.toCostr :=
  CostructuredArrow.homMk (T.factorHom S.obj' S.inclS (fun x => h (S.label_mem x)))
    (T.factorHom_w _ _ _)

end SubIdx

open SubIdx

variable (n b : ℕ)

/-- Subsets as objects of the comma category `(k₊ → n₊)`, `k < b`. -/
def toCostrFunctor : SubIdx n b ⥤ CostructuredArrow (incl b) (FinPt.of n) where
  obj S := S.toCostr
  map h := toCostrMap (leOfHom h)
  map_id _ := hom_ext_toCostr _ _ _
  map_comp _ _ := hom_ext_toCostr _ _ _

/-- The pointed image of an incoming map. -/
def imageSub (X : CostructuredArrow (incl b) (FinPt.of n)) : SubIdx n b :=
  ⟨Finset.univ.image X.hom.toFun, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, X.hom.map_zero⟩,
    Finset.card_image_le.trans (by
      have := X.left.property
      simp only [Finset.card_univ, Fintype.card_fin]
      exact this)⟩

lemma imageSub_mono {X Y : CostructuredArrow (incl b) (FinPt.of n)} (φ : X ⟶ Y) :
    imageSub n b X ≤ imageSub n b Y := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  refine Finset.mem_image.mpr ⟨φ.left.hom.toFun a, Finset.mem_univ _, ?_⟩
  exact congrArg (fun g => FinPt.Hom.toFun g a) (CostructuredArrow.w φ)

/-- The pointed image functor. -/
def imageFunctor : CostructuredArrow (incl b) (FinPt.of n) ⥤ SubIdx n b where
  obj := imageSub n b
  map φ := homOfLE (imageSub_mono n b φ)

lemma image_le_of_hom {X : CostructuredArrow (incl b) (FinPt.of n)} {S : SubIdx n b}
    (φ : X ⟶ S.toCostr) : imageSub n b X ≤ S := by
  intro x hx
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  have h1 := congrArg (fun g => FinPt.Hom.toFun g a) (CostructuredArrow.w φ)
  rw [← h1]
  exact S.label_mem _

lemma mem_of_image_le {X : CostructuredArrow (incl b) (FinPt.of n)} {S : SubIdx n b}
    (h : imageSub n b X ≤ S) (x : X.left.obj.Elt) : X.hom.toFun x ∈ S.1 :=
  h (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)

/-- The image is left adjoint to the subset embedding. -/
def imageAdj : imageFunctor n b ⊣ toCostrFunctor n b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X S =>
        { toFun := fun h => CostructuredArrow.homMk
            (S.factorHom X.left X.hom (mem_of_image_le n b (leOfHom h))) (S.factorHom_w _ _ _)
          invFun := fun φ => homOfLE (image_le_of_hom n b φ)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => hom_ext_toCostr _ _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => hom_ext_toCostr _ _ _ }

instance : (toCostrFunctor n b).Final := Functor.final_of_adjunction (imageAdj n b)

/-- The subset diagram `S ↦ A(S)` with the conjugated pointed maps. -/
abbrev subsetDiagram (A : FinPtLT b ⥤ PtSSet.{u}) : SubIdx n b ⥤ PtSSet.{u} :=
  toCostrFunctor n b ⋙ (CostructuredArrow.proj (incl b) (FinPt.of n) ⋙ A)

lemma subsetDiagram_obj (A : FinPtLT b ⥤ PtSSet.{u}) (S : SubIdx n b) :
    (subsetDiagram n b A).obj S = A.obj S.obj' := rfl

lemma subsetDiagram_map (A : FinPtLT b ⥤ PtSSet.{u}) {S T : SubIdx n b} (h : S ⟶ T) :
    (subsetDiagram n b A).map h =
      A.map (T.factorHom S.obj' S.inclS (fun x => leOfHom h (S.label_mem x))) := rfl

/-- The subset cocone on `(sk_{<b} A)(n₊)`. -/
def subsetCocone (A : FinPtLT b ⥤ PtSSet.{u}) : Cocone (subsetDiagram n b A) :=
  ((Functor.LeftExtension.mk _ ((incl b).leftKanExtensionUnit A)).coconeAt
    (FinPt.of n)).whisker (toCostrFunctor n b)

lemma subsetCocone_pt (A : FinPtLT b ⥤ PtSSet.{u}) :
    (subsetCocone n b A).pt = ((skLT b).obj A).obj (FinPt.of n) := rfl

/-- The actual leg `A(S) → (sk_{<b} A)(n₊)`: the unit followed by the structure map of the
labelled inclusion. -/
def subsetLeg (A : FinPtLT b ⥤ PtSSet.{u}) (S : SubIdx n b) :
    A.obj S.obj' ⟶ ((skLT b).obj A).obj (FinPt.of n) :=
  ((skAdj.{u} b).unit.app A).app S.obj' ≫ ((skLT b).obj A).map S.inclS

/-- The legs of the subset cocone are the actual unit-and-structure maps. -/
lemma subsetCocone_ι_app (A : FinPtLT b ⥤ PtSSet.{u}) (S : SubIdx n b) :
    (subsetCocone n b A).ι.app S = subsetLeg n b A S := by
  rw [subsetLeg, Functor.lanAdjunction_unit]
  rfl

/-- **Subset formula**: `(sk_{<b} A)(n₊) = colim_{S ⊆ n₊, 0 ∈ S, |S|-1 < b} A(S)`. -/
def isColimitSubsetCocone (A : FinPtLT b ⥤ PtSSet.{u}) : IsColimit (subsetCocone n b A) :=
  (Functor.Final.isColimitWhiskerEquiv (toCostrFunctor n b) _).symm
    ((incl b).isPointwiseLeftKanExtensionLeftKanExtensionUnit A (FinPt.of n))

/-- Naturality of the subset formula in the diagram. -/
lemma subsetLeg_naturality {A A' : FinPtLT b ⥤ PtSSet.{u}} (φ : A ⟶ A') (S : SubIdx n b) :
    subsetLeg n b A S ≫ ((skLT b).map φ).app (FinPt.of n) =
      φ.app S.obj' ≫ subsetLeg n b A' S := by
  unfold subsetLeg
  rw [Category.assoc, ((skLT b).map φ).naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  exact (congrArg (fun ψ => NatTrans.app ψ S.obj') ((skAdj.{u} b).unit.naturality φ)).symm

/-! ### The `Σₙ` action on subsets -/

/-! ### Latching objects as proper-subset colimits -/

end

end StableAdams.SectionedFibrationClassification.BFGamma
