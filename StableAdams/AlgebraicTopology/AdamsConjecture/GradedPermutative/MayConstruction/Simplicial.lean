module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.Simplicial
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.RepresentingScheme
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The algebraic May construction is simplicial
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) {s s' s'' : SimplexCategoryᵒᵖ} {W : Scheme.{0}}
  (t : W ⟶ B)

section points

variable (α : s ⟶ s') {t}

/-- The simplicial operator on object points. -/
noncomputable abbrev simpO (x : P.PtO s t) : P.PtO s' t := ⟨x.1 ≫ P.TOmap α, by rw [Category.assoc, TOmap_pO, x.2]⟩

/-- The simplicial operator on arrow points. -/
noncomputable abbrev simpM (f : P.PtM s t) : P.PtM s' t := ⟨f.1 ≫ P.TMmap α, by rw [Category.assoc, TMmap_pM, f.2]⟩

lemma simp_src (f : P.PtM s t) : srcW (P.simpM α f) = P.simpO α (srcW f) := Subtype.ext (by
  show (f.1 ≫ P.TMmap α) ≫ P.srcT s' = (f.1 ≫ P.srcT s) ≫ P.TOmap α
  rw [Category.assoc, Category.assoc, srcT_simp])

lemma simp_tgt (f : P.PtM s t) : tgtW (P.simpM α f) = P.simpO α (tgtW f) := Subtype.ext (by
  show (f.1 ≫ P.TMmap α) ≫ P.tgtT s' = (f.1 ≫ P.tgtT s) ≫ P.TOmap α
  rw [Category.assoc, Category.assoc, tgtT_simp])

lemma simp_ident (a : P.PtO s t) : P.simpM α (identW a) = identW (P.simpO α a) := Subtype.ext (by
  show (a.1 ≫ P.identT s) ≫ P.TMmap α = (a.1 ≫ P.TOmap α) ≫ P.identT s'
  rw [Category.assoc, Category.assoc, identT_simp])

lemma simp_comp (f g : P.PtM s t) (h : tgtW f = srcW g) :
    P.simpM α (compW f g h) = compW (P.simpM α f) (P.simpM α g) (by rw [simp_tgt, h, simp_src]) := by
  apply Subtype.ext
  show (pullback.lift f.1 g.1 (condW h) ≫ P.compT s) ≫ P.TMmap α =
    pullback.lift (f.1 ≫ P.TMmap α) (g.1 ≫ P.TMmap α) _ ≫ P.compT s'
  have e : pullback.lift (f.1 ≫ P.TMmap α) (g.1 ≫ P.TMmap α)
      (condW (by rw [simp_tgt, h, simp_src] : tgtW (P.simpM α f) = srcW (P.simpM α g))) =
      pullback.lift f.1 g.1 (condW h) ≫ P.Cmap α := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, compT_simp]

lemma simp_unit : P.simpO α (unitW P s t) = unitW P s' t := Subtype.ext (by
  show (t ≫ P.unitT s) ≫ P.TOmap α = t ≫ P.unitT s'
  rw [Category.assoc, unitT_simp])

lemma simp_tensO (a b : P.PtO s t) : P.simpO α (tensObW a b) = tensObW (P.simpO α a) (P.simpO α b) := by
  apply Subtype.ext
  show (ptPairO a b ≫ P.tensO s) ≫ P.TOmap α = ptPairO (P.simpO α a) (P.simpO α b) ≫ P.tensO s'
  have e : ptPairO (P.simpO α a) (P.simpO α b) = ptPairO a b ≫ P.OOmap α := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, tensO_simp]

lemma simp_tensM (f g : P.PtM s t) : P.simpM α (tensMorW f g) = tensMorW (P.simpM α f) (P.simpM α g) := by
  apply Subtype.ext
  show (ptPairM f g ≫ P.tensM s) ≫ P.TMmap α = ptPairM (P.simpM α f) (P.simpM α g) ≫ P.tensM s'
  have e : ptPairM (P.simpM α f) (P.simpM α g) = ptPairM f g ≫ P.MMmap α := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, tensM_simp]

lemma simp_sym (a b : P.PtO s t) : P.simpM α (symW a b) = symW (P.simpO α a) (P.simpO α b) := by
  apply Subtype.ext
  show (ptPairO a b ≫ P.symT s) ≫ P.TMmap α = ptPairO (P.simpO α a) (P.simpO α b) ≫ P.symT s'
  have e : ptPairO (P.simpO α a) (P.simpO α b) = ptPairO a b ≫ P.OOmap α := by
    apply pullback.hom_ext <;> simp
  rw [e, Category.assoc, Category.assoc, symT_simp]

variable (t) in
/-- The simplicial operator on points, as a strict functor. -/
noncomputable def simpW : StrictPermFunctor (P.pointCatW s t) (P.pointCatW s' t) where
  obj := P.simpO α
  map := P.simpM α
  map_src := P.simp_src α
  map_tgt := P.simp_tgt α
  map_ident := P.simp_ident α
  map_comp := P.simp_comp α
  obj_unit := P.simp_unit α
  obj_tensor := P.simp_tensO α
  map_tensor := P.simp_tensM α
  map_sym := P.simp_sym α

end points

/-- The simplicial operator on the points of a test object over `B`. -/
noncomputable abbrev simpT (T : Over B) (α : s ⟶ s') : StrictPermFunctor (P.PC s T) (P.PC s' T) :=
  P.simpW T.hom α

/-! ### Commutation with base change -/

/-! ### The simplicial maps of `𝒜(n)` -/

variable (n : ℕ) (α : s ⟶ s')

variable {P n α}

variable (P n α)

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
