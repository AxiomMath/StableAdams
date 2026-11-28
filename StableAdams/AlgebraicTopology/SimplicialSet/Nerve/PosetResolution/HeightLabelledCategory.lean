module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.NatTransZigzag
public import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CommaNerveCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The height-labelled category resolving a small category

For a small category `C`, the category `D C` has objects `(c, n)` with `c : C` and `n : ℕ`. An arrow
`(c, n) ⟶ (d, m)` is an arrow `c ⟶ d` of `C` subject to: either `n < m` (then every arrow of `C`
is allowed), or `(c, n) = (d, m)` and the arrow is the identity. Composition and identities are
those of `C`. The functor `π C : D C ⥤ C` forgets the height. Every arrow that is not an identity
strictly raises the height, and `N(π C) : N(D C) ⟶ N C` is a weak equivalence.

A full subcategory of `C`, given by `P : ObjectProperty C`, yields the full subcategory of `D C` on
the objects labelled by `P`; it is isomorphic (with strictly inverse functors) to `D` of the full
subcategory, compatibly with the projections and the inclusions. Labelling preserves arbitrary
intersections, and an empty `C` gives an empty `D C`.
-/

open CategoryTheory Limits Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace HeightLabelled

open StableAdams.GammaSpaceHomotopyTheory SSet

/-- Objects of the height-labelled category: an object of `C` together with a height in `ℕ`. -/
@[ext]
structure D (C : Type u) where
  /-- The underlying object of `C`. -/
  obj : C
  /-- The height. -/
  height : ℕ

section Basic

variable {C : Type u} [SmallCategory C]

/-- The admissibility condition on an arrow `x.obj ⟶ y.obj` of `C`: either the height strictly
increases, or the objects coincide and the arrow is the identity. -/
def Admissible (x y : D C) (f : x.obj ⟶ y.obj) : Prop :=
  x.height < y.height ∨ ∃ h : x = y, f = eqToHom (congrArg D.obj h)

lemma admissible_id (x : D C) : Admissible x x (𝟙 x.obj) := Or.inr ⟨rfl, rfl⟩

lemma admissible_comp {x y z : D C} {f : x.obj ⟶ y.obj} {g : y.obj ⟶ z.obj}
    (hf : Admissible x y f) (hg : Admissible y z g) : Admissible x z (f ≫ g) := by
  rcases hf with hf | ⟨rfl, rfl⟩
  · rcases hg with hg | ⟨rfl, rfl⟩
    · exact Or.inl (hf.trans hg)
    · exact Or.inl hf
  · simpa using hg

lemma Admissible.height_le {x y : D C} {f : x.obj ⟶ y.obj} (hf : Admissible x y f) :
    x.height ≤ y.height := by
  rcases hf with hf | ⟨rfl, -⟩
  · exact hf.le
  · exact le_rfl

instance category : SmallCategory (D C) where
  Hom x y := { f : x.obj ⟶ y.obj // Admissible x y f }
  id x := ⟨𝟙 x.obj, admissible_id x⟩
  comp f g := ⟨f.1 ≫ g.1, admissible_comp f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

@[ext]
lemma hom_ext {x y : D C} {f g : x ⟶ y} (h : f.1 = g.1) : f = g := Subtype.ext h

@[simp]
lemma id_val (x : D C) : (𝟙 x : x ⟶ x).1 = 𝟙 x.obj := rfl

@[simp]
lemma comp_val {x y z : D C} (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- An arrow of `C` between objects of strictly increasing height. -/
def homOfLT {x y : D C} (f : x.obj ⟶ y.obj) (h : x.height < y.height) : x ⟶ y := ⟨f, Or.inl h⟩

@[simp]
lemma homOfLT_val {x y : D C} (f : x.obj ⟶ y.obj) (h : x.height < y.height) :
    (homOfLT f h).1 = f := rfl

/-- The identity of `c`, from height `n` to height `m ≥ n`. -/
def raise (c : C) {n m : ℕ} (h : n ≤ m) : (⟨c, n⟩ : D C) ⟶ ⟨c, m⟩ :=
  ⟨𝟙 c, by
    rcases h.lt_or_eq with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨rfl, rfl⟩⟩

@[simp]
lemma raise_val (c : C) {n m : ℕ} (h : n ≤ m) : (raise c h).1 = 𝟙 c := rfl

/-- **Hom-sets, equal objects at equal height.** The only endomorphism is the identity. -/
lemma endo_eq_id {x : D C} (f : x ⟶ x) : f = 𝟙 x := by
  rcases f with ⟨f, hf | ⟨h, rfl⟩⟩
  · exact absurd hf (lt_irrefl _)
  · rfl

instance (x : D C) : Unique (x ⟶ x) where
  default := 𝟙 x
  uniq := endo_eq_id

/-- Every arrow weakly increases the height. -/
lemma height_le {x y : D C} (f : x ⟶ y) : x.height ≤ y.height := f.2.height_le

/-- **Every nonidentity arrow strictly increases the height.** An arrow `f : x ⟶ y` which is not
an identity (for no `h : x = y` is `f = eqToHom h`) satisfies `x.height < y.height`. -/
lemma height_lt_of_ne_id {x y : D C} (f : x ⟶ y) (hf : ∀ h : x = y, f ≠ eqToHom h) :
    x.height < y.height := by
  rcases f with ⟨f, hlt | ⟨h, rfl⟩⟩
  · exact hlt
  · subst h
    exact absurd rfl (hf rfl)

end Basic

/-- The projection `π C : D C ⥤ C`, forgetting the height. -/
def π (C : Type u) [SmallCategory C] : D C ⥤ C where
  obj x := x.obj
  map f := f.1

@[simp] lemma π_obj {C : Type u} [SmallCategory C] (x : D C) : (π C).obj x = x.obj := rfl

@[simp] lemma π_map {C : Type u} [SmallCategory C] {x y : D C} (f : x ⟶ y) :
    (π C).map f = f.1 := rfl

instance {C : Type u} [SmallCategory C] : (π C).Faithful where
  map_injective h := Subtype.ext h

/-! ### Functoriality in `C` -/

/-! ### The comma categories `π C ↓ c` are weakly contractible -/

section Comma

variable {C : Type u} [SmallCategory C] (c : C)

/-- The comma category `E = π C ↓ c`: objects `(d, n, f : d ⟶ c)`. -/
abbrev E := CostructuredArrow (π C) c

/-- The object `(c, n, 𝟙 c)` of `E`. -/
abbrev top (n : ℕ) : E c := CostructuredArrow.mk (Y := (⟨c, n⟩ : D C)) (𝟙 c)

/-- The endofunctor `T (d, n, f) = (c, n + 1, 𝟙 c)` of `E`; an arrow of height `n ⟶ m` goes to the
identity of `c` from height `n + 1` to height `m + 1`. -/
def T : E c ⥤ E c where
  obj Y := top c (Y.left.height + 1)
  map {_ _} g := CostructuredArrow.homMk (raise c (Nat.succ_le_succ (height_le g.left)))
    (Category.id_comp _)
  map_id _ := CostructuredArrow.hom_ext _ _ (hom_ext rfl)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (hom_ext (Category.id_comp _).symm)

/-- The transformation `𝟭 E ⟶ T`, given at `(d, n, f)` by `f : (d, n) ⟶ (c, n + 1)`; naturality
is the comma equation. -/
def toT : 𝟭 (E c) ⟶ T c where
  app Y := CostructuredArrow.homMk
    (homOfLT (y := ⟨c, Y.left.height + 1⟩) Y.hom (Nat.lt_succ_self _)) (Category.comp_id _)
  naturality Y Y' g := by
    apply CostructuredArrow.hom_ext
    apply hom_ext
    exact (CostructuredArrow.w g).trans (Category.comp_id _).symm

/-- The transformation from the constant functor at `(c, 0, 𝟙 c)` to `T`, given by the identity of
`c` from height `0` to height `n + 1`. -/
def fromBottom : (Functor.const (E c)).obj (top c 0) ⟶ T c where
  app Y := CostructuredArrow.homMk (raise c (Nat.zero_le (Y.left.height + 1)))
    (Category.id_comp _)
  naturality Y Y' g := by
    apply CostructuredArrow.hom_ext
    apply hom_ext
    rfl

lemma natTransZigzag : SimplicialModel.NatTransZigzag (E c) (E c) (𝟭 (E c))
    ((Functor.const (E c)).obj (top c 0)) :=
  Relation.EqvGen.trans _ (T c) _
    (Relation.EqvGen.rel _ _ (⟨toT c⟩ : Nonempty (𝟭 (E c) ⟶ T c)))
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (⟨fromBottom c⟩ : Nonempty ((Functor.const (E c)).obj (top c 0) ⟶ T c))))

/-- The nerve of `π C ↓ c` is weakly contractible. -/
theorem isWeakEquivalence_nerve_comma :
    SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (nerve (CostructuredArrow (π C) c))) :=
  SimplicialModel.isWeakEquivalence_nerveToPoint_of_zigzag (top c 0) (natTransZigzag c)

end Comma

/-- **`N(π C) : N(D C) ⟶ N C` is a weak equivalence.** -/
theorem isWeakEquivalence_nerveMap_π (C : Type u) [SmallCategory C] :
    SSetW.IsWeakEquivalence (nerveMap (π C)) :=
  CommaNerve.comma_nerve_weak_equivalence_criterion (π C) fun c => isWeakEquivalence_nerve_comma c

/-! ### Full subcategories -/

section Full

variable {C : Type u} [SmallCategory C]

/-- The objects of `D C` whose underlying object satisfies `P`. -/
def labelled (P : ObjectProperty C) : ObjectProperty (D C) := fun x => P x.obj

@[simp] lemma labelled_apply (P : ObjectProperty C) (x : D C) : labelled P x ↔ P x.obj := Iff.rfl

variable (P : ObjectProperty C)

/-- `D` of the full subcategory on `P`, into the full subcategory of `D C` on labelled objects. -/
def toLabelled : D P.FullSubcategory ⥤ (labelled P).FullSubcategory where
  obj x := ⟨⟨x.obj.obj, x.height⟩, x.obj.property⟩
  map {x y} f := ObjectProperty.homMk ⟨f.1.hom, by
    rcases f with ⟨f, hf | ⟨rfl, rfl⟩⟩
    · exact Or.inl hf
    · exact Or.inr ⟨rfl, rfl⟩⟩
  map_id _ := ObjectProperty.hom_ext _ (hom_ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (hom_ext rfl)

/-- The inverse: the full subcategory of `D C` on labelled objects, into `D` of the full
subcategory. -/
def fromLabelled : (labelled P).FullSubcategory ⥤ D P.FullSubcategory where
  obj x := ⟨⟨x.obj.obj, x.property⟩, x.obj.height⟩
  map {x y} f := ⟨ObjectProperty.homMk f.hom.1, by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rcases f with ⟨⟨f, hf | ⟨h, hf⟩⟩⟩
    · exact Or.inl hf
    · change x = y at h
      subst h
      subst hf
      exact Or.inr ⟨rfl, rfl⟩⟩
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

lemma toLabelled_fromLabelled : toLabelled P ⋙ fromLabelled P = 𝟭 _ := rfl

lemma fromLabelled_toLabelled : fromLabelled P ⋙ toLabelled P = 𝟭 _ := rfl

/-- Compatibility with the projections. -/
lemma toLabelled_comp_ι_comp_π :
    toLabelled P ⋙ (labelled P).ι ⋙ π C = π P.FullSubcategory ⋙ P.ι := rfl

/-- Labelling preserves binary intersections, literally. -/
lemma labelled_inf (Q : ObjectProperty C) : labelled (P ⊓ Q) = labelled P ⊓ labelled Q := rfl

lemma labelled_top : labelled (⊤ : ObjectProperty C) = ⊤ := rfl

lemma labelled_bot : labelled (⊥ : ObjectProperty C) = ⊥ := rfl

end Full

/-- An empty category gives an empty height-labelled category. -/
instance isEmpty_D {C : Type u} [IsEmpty C] : IsEmpty (D C) := ⟨fun x => isEmptyElim x.obj⟩

/-! ### Package -/

end HeightLabelled

end StableAdams.ArithmeticFractureSquare
