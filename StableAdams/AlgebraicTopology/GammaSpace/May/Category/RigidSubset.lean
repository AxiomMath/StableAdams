module

public import Mathlib.AlgebraicTopology.Reedy.Basic
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The rigid category of pointed subsets

For a type `A` with basepoint `a₀`, the objects of `RigidSubset A a₀` are finite subsets
containing `a₀`; a morphism `S ⟶ T` is a pointed support `U ⊆ S ∩ T`, acting as the
partial identity `p_U` (identity on `U`, basepoint elsewhere). Composition is intersection.
-/

open CategoryTheory Finset

namespace StableAdams.SectionedFibrationClassification

universe u

variable {A : Type u} [DecidableEq A] {a₀ : A}

variable (A a₀) in
/-- Pointed finite subsets of `A`, the objects of the rigid category `R_A`. -/
@[ext]
structure RigidSubset where
  /-- the underlying finite subset -/
  carrier : Finset A
  base_mem : a₀ ∈ carrier

namespace RigidSubset

/-- A pointed support `U ⊆ S ∩ T`: a morphism `S ⟶ T` of the rigid category. -/
@[ext]
structure Hom (S T : RigidSubset A a₀) where
  /-- the support of the partial identity -/
  supp : Finset A
  base_mem : a₀ ∈ supp
  le_src : supp ⊆ S.carrier
  le_tgt : supp ⊆ T.carrier

instance : Category (RigidSubset A a₀) where
  Hom := Hom
  id S := ⟨S.carrier, S.base_mem, subset_rfl, subset_rfl⟩
  comp f g := ⟨f.supp ∩ g.supp, mem_inter.2 ⟨f.base_mem, g.base_mem⟩,
    inter_subset_left.trans f.le_src, inter_subset_right.trans g.le_tgt⟩
  id_comp f := Hom.ext (inter_eq_right.2 f.le_src)
  comp_id f := Hom.ext (inter_eq_left.2 f.le_tgt)
  assoc _ _ _ := Hom.ext (inter_assoc _ _ _)

@[ext] lemma hom_ext {S T : RigidSubset A a₀} {f g : S ⟶ T} (h : f.supp = g.supp) : f = g :=
  Hom.ext h

@[simp] lemma id_supp (S : RigidSubset A a₀) : (𝟙 S : S ⟶ S).supp = S.carrier := rfl

@[simp] lemma comp_supp {S T W : RigidSubset A a₀} (f : S ⟶ T) (g : T ⟶ W) :
    (f ≫ g).supp = f.supp ∩ g.supp := rfl

/-- The pointed finite set underlying a rigid subset. -/
abbrev toPointed (S : RigidSubset A a₀) : Pointed.{u} := ⟨S.carrier, ⟨a₀, S.base_mem⟩⟩

/-! ### Direct and inverse maps -/

/-- Direct maps: support equal to the source, i.e. inclusions `S ⊆ T`. -/
def direct : MorphismProperty (RigidSubset A a₀) := fun S _ f => f.supp = S.carrier

/-- Inverse maps: support equal to the target, i.e. retractions collapsing `S \ T`. -/
def inverse : MorphismProperty (RigidSubset A a₀) := fun _ T f => f.supp = T.carrier

instance : (direct : MorphismProperty (RigidSubset A a₀)).IsMultiplicative where
  id_mem _ := rfl
  comp_mem {S T W} f g hf hg := by
    change f.supp ∩ g.supp = S.carrier
    have hf' : f.supp = S.carrier := hf
    have hg' : g.supp = T.carrier := hg
    rw [hf', hg', inter_eq_left]; exact hf' ▸ f.le_tgt

instance : (inverse : MorphismProperty (RigidSubset A a₀)).IsMultiplicative where
  id_mem _ := rfl
  comp_mem {S T W} f g hf hg := by
    change f.supp ∩ g.supp = W.carrier
    have hf' : f.supp = T.carrier := hf
    have hg' : g.supp = W.carrier := hg
    rw [hf', hg', inter_eq_right]; exact hg' ▸ g.le_src

lemma direct_iff {S T : RigidSubset A a₀} (f : S ⟶ T) : direct f ↔ f.supp = S.carrier := Iff.rfl

lemma inverse_iff {S T : RigidSubset A a₀} (f : S ⟶ T) : inverse f ↔ f.supp = T.carrier :=
  Iff.rfl

/-- The inclusion `S ⟶ T` for `S ⊆ T`. -/
def incl {S T : RigidSubset A a₀} (h : S.carrier ⊆ T.carrier) : S ⟶ T :=
  ⟨S.carrier, S.base_mem, subset_rfl, h⟩

/-- The retraction `S ⟶ T` collapsing `S \ T`, for `T ⊆ S`. -/
def retr {S T : RigidSubset A a₀} (h : T.carrier ⊆ S.carrier) : S ⟶ T :=
  ⟨T.carrier, T.base_mem, h, subset_rfl⟩

lemma incl_direct {S T : RigidSubset A a₀} (h : S.carrier ⊆ T.carrier) : direct (incl h) := rfl

lemma retr_inverse {S T : RigidSubset A a₀} (h : T.carrier ⊆ S.carrier) :
    inverse (retr h) := rfl

/-- An inverse map is the retraction. -/
lemma eq_retr_of_inverse {S T : RigidSubset A a₀} (f : S ⟶ T) (hf : inverse f) :
    f = retr (hf ▸ f.le_src) := hom_ext hf

/-- The support object of a morphism. -/
def suppObj {S T : RigidSubset A a₀} (f : S ⟶ T) : RigidSubset A a₀ := ⟨f.supp, f.base_mem⟩

/-- Every morphism is the retraction onto its support followed by the inclusion. -/
lemma retr_comp_incl {S T : RigidSubset A a₀} (f : S ⟶ T) :
    (retr f.le_src : S ⟶ suppObj f) ≫ incl f.le_tgt = f :=
  hom_ext (by simp [retr, incl, suppObj])

/-! ### The Reedy structure -/

/-- The Reedy degree `|S \ {a₀}|`. -/
def deg (S : RigidSubset A a₀) : ℕ := (S.carrier.erase a₀).card

lemma deg_lt_of_ssubset {S T : RigidSubset A a₀} (h : S.carrier ⊂ T.carrier) : deg S < deg T := by
  unfold deg
  apply card_lt_card
  refine ⟨erase_subset_erase _ h.1, fun hle => h.2 ?_⟩
  intro x hx
  by_cases hx0 : x = a₀
  · subst hx0; exact S.base_mem
  · exact (mem_erase.1 (hle (mem_erase.2 ⟨hx0, hx⟩))).2

lemma identities_of_eq {S T : RigidSubset A a₀} (f : S ⟶ T) (hS : f.supp = S.carrier)
    (hT : f.supp = T.carrier) : MorphismProperty.identities _ f := by
  obtain rfl : S = T := RigidSubset.ext (hS.symm.trans hT)
  obtain rfl : f = 𝟙 S := hom_ext hS
  exact MorphismProperty.ofHoms.mk _

/-- A map factors uniquely as a retraction followed by an inclusion. -/
def factorization {S T : RigidSubset A a₀} (f : S ⟶ T) :
    (inverse : MorphismProperty (RigidSubset A a₀)).MapFactorizationData direct f where
  Z := suppObj f
  i := retr f.le_src
  p := incl f.le_tgt
  fac := retr_comp_incl f
  hi := retr_inverse _
  hp := incl_direct _

lemma factorization_unique {S T : RigidSubset A a₀} {f : S ⟶ T}
    (φ : (inverse : MorphismProperty (RigidSubset A a₀)).MapFactorizationData direct f) :
    φ = factorization f := by
  obtain ⟨Z, i, p, fac, hi, hp⟩ := φ
  have hi' : i.supp = Z.carrier := hi
  have hp' : p.supp = Z.carrier := hp
  have hZ : Z.carrier = f.supp := by
    rw [← fac]; simp [hi', hp']
  obtain rfl : Z = suppObj f := RigidSubset.ext hZ
  obtain rfl : i = retr f.le_src := hom_ext hi'
  obtain rfl : p = incl f.le_tgt := hom_ext hp'
  rfl

/-- `R_A` is an ordinary Reedy category with degree `|S \ {a₀}|`, inverse maps the
retractions and direct maps the inclusions. -/
def reedyStructure : HomotopicalAlgebra.ReedyStructure
    (inverse : MorphismProperty (RigidSubset A a₀)) direct ℕ where
  deg := deg
  lt₁ {S T} f hf hf' := by
    have hf'' : f.supp = T.carrier := hf
    refine deg_lt_of_ssubset ⟨hf'' ▸ f.le_src, fun hle => hf' ?_⟩
    exact identities_of_eq f (le_antisymm f.le_src (hf'' ▸ hle)) hf''
  lt₂ {S T} f hf hf' := by
    have hf'' : f.supp = S.carrier := hf
    refine deg_lt_of_ssubset ⟨hf'' ▸ f.le_tgt, fun hle => hf' ?_⟩
    exact identities_of_eq f hf'' (le_antisymm f.le_tgt (hf'' ▸ hle))
  nonempty_unique f := ⟨⟨⟨factorization f⟩, factorization_unique⟩⟩

end RigidSubset

end StableAdams.SectionedFibrationClassification
