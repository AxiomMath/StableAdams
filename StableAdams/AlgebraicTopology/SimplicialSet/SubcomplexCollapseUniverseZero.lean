module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Collapsing a subcomplex to a point

For a subcomplex `A ⊆ Z`, `Z/A` is the pushout `Z ⊔_A *` (`Coll A`, degreewise the quotient of
`Option Z` identifying `none` with all of `A`), pointed at the collapsed point (`CollPt A`).

* `isPushout`: the square `A ↪ Z`, `A ⟶ Δ[0]`, `Z ⟶ Z/A`, `Δ[0] ⟶ Z/A` is a pushout;
* `coll_weak`: if `A` is weakly contractible, `Z ⟶ Z/A` is a weak equivalence (left properness);
* `collMap`: functoriality in maps carrying subcomplexes into subcomplexes.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.Collapse

variable {Z : SSet.{0}} (A : Z.Subcomplex)

/-- Membership in the collapsed part (`none` is the new point). -/
def inA (k : SimplexCategoryᵒᵖ) (x : Option (Z.obj k)) : Prop :=
  x.elim True fun z => z ∈ A.obj k

/-- The collapsing relation. -/
def collSetoid (k : SimplexCategoryᵒᵖ) : Setoid (Option (Z.obj k)) where
  r x y := x = y ∨ (inA A k x ∧ inA A k y)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.2, h.1⟩
      trans := by
        rintro x y z (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h4⟩ }

lemma inA_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (x : Option (Z.obj k)) (h : inA A k x) :
    inA A l (x.map (Z.map θ)) := by
  cases x with
  | none => trivial
  | some z => exact A.map θ h

/-- **`Z/A`**. -/
def Coll : SSet.{0} where
  obj k := Quotient (collSetoid A k)
  map θ := TypeCat.ofHom (Quotient.map (Option.map (Z.map θ)) fun x y h => h.elim
    (fun h => Or.inl (h ▸ rfl)) fun h => Or.inr ⟨inA_map A θ x h.1, inA_map A θ y h.2⟩)
  map_id k := by
    ext x
    induction x using Quotient.inductionOn with
    | h x =>
      change Quotient.mk _ (x.map (Z.map (𝟙 k))) = Quotient.mk _ x
      cases x <;> simp
  map_comp θ θ' := by
    ext x
    induction x using Quotient.inductionOn with
    | h x =>
      change Quotient.mk _ (x.map (Z.map (θ ≫ θ'))) =
        Quotient.mk _ ((x.map (Z.map θ)).map (Z.map θ'))
      cases x <;> simp

/-- The quotient map `Z ⟶ Z/A`. -/
def coll : Z ⟶ Coll A where
  app k := TypeCat.ofHom fun z => Quotient.mk _ (some z)
  naturality _ _ _ := rfl

/-- The collapsed point `Δ[0] ⟶ Z/A`. -/
def pt : Δ[0] ⟶ Coll A where
  app k := TypeCat.ofHom fun _ => Quotient.mk _ none
  naturality _ _ _ := rfl

lemma coll_eq_iff {k : SimplexCategoryᵒᵖ} (z z' : Z.obj k) :
    (coll A).app k z = (coll A).app k z' ↔ z = z' ∨ (z ∈ A.obj k ∧ z' ∈ A.obj k) := by
  change Quotient.mk _ (some z) = Quotient.mk _ (some z') ↔ _
  rw [Quotient.eq]
  change some z = some z' ∨ _ ↔ _
  simp only [Option.some.injEq]
  rfl

lemma coll_eq_pt_iff {k : SimplexCategoryᵒᵖ} (z : Z.obj k) (u : (Δ[0] : SSet.{0}).obj k) :
    (coll A).app k z = (pt A).app k u ↔ z ∈ A.obj k := by
  change Quotient.mk _ (some z) = Quotient.mk _ none ↔ _
  rw [Quotient.eq]
  change some z = none ∨ (z ∈ A.obj k ∧ True) ↔ _
  simp

lemma d0_eq {k : SimplexCategoryᵒᵖ} (u u' : (Δ[0] : SSet.{0}).obj k) : u = u' := by
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  exact Subsingleton.elim (α := Fin 1) _ _

lemma isPushout_of_app {P B C D : SSet.{0}} {t : P ⟶ B} {l : P ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (w : t ≫ r = l ≫ b) (h : ∀ kk, IsPushout (t.app kk) (l.app kk) (r.app kk) (b.app kk)) :
    IsPushout t l r b :=
  ⟨⟨w⟩, ⟨evaluationJointlyReflectsColimits _ fun kk =>
    (isColimitMapCoconePushoutCoconeEquiv _ w).2 (h kk).isColimit⟩⟩

lemma w : A.ι ≫ coll A = SignedWordHammockDiagram.ThmA.toPt (A : SSet.{0}) ≫ pt A := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_)
  change Quotient.mk _ (some z.1) = Quotient.mk _ none
  rw [Quotient.eq]
  exact Or.inr ⟨z.2, trivial⟩

/-- **`Z/A` is the pushout `Z ⊔_A *`.** -/
theorem isPushout : IsPushout A.ι (SignedWordHammockDiagram.ThmA.toPt (A : SSet.{0})) (coll A) (pt A) := by
  refine (isPushout_of_app (w A).symm fun k => ?_).flip
  have hb : Mono ((pt A).app k) := (CategoryTheory.mono_iff_injective _).2 fun u u' _ =>
    d0_eq u u'
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨congrArg (fun f => f.app k) (w A).symm, fun x y h => Subtype.ext h.2, fun u z h => ?_⟩
    have hz : z ∈ A.obj k := (coll_eq_pt_iff A z u).1 h.symm
    exact ⟨⟨z, hz⟩, d0_eq _ _, rfl⟩
  · ext y
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    induction y using Quotient.inductionOn with
    | h y =>
      cases y with
      | none => exact Or.inl ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), rfl⟩
      | some z => exact Or.inr ⟨z, rfl⟩
  · intro z z' hz hz' h
    rcases (coll_eq_iff A z z').1 h with h | ⟨h1, _⟩
    · exact h
    · exact absurd ⟨⟨z, h1⟩, rfl⟩ hz

/-- **Collapsing a weakly contractible subcomplex is a weak equivalence.** -/
theorem coll_weak (hA : SSetW.IsWeakEquivalence (SignedWordHammockDiagram.ThmA.toPt (A : SSet.{0}))) :
    SSetW.IsWeakEquivalence (coll A) :=
  SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout_of_mono (isPushout A) hA

/-! ### Functoriality -/

variable {A} {Z' : SSet.{0}} {A' : Z'.Subcomplex}

end StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.Collapse
