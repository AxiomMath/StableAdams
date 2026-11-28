module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingArrow
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid fixed-grading subcategories
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {n : ℕ}
  {I : Fin n → ℕ}

variable (P) in
/-- Every basepoint is fixed by its group action. -/
def BasepointFixed : Prop :=
  ∀ i s {T : Over B} (g : T ⟶ P.G i), lift (toUnit T ≫ P.pt i s) g ≫ (P.act i s).act = toUnit T ≫ P.pt i s

lemma pt_castX {X : Over B} {a b : Fin n} (e : a = b) :
    toUnit X ≫ P.pt (I a) s ≫ P.castX I s e = toUnit X ≫ P.pt (I b) s := by
  subst e; simp

lemma comp_toUnit_assoc' {X Y Z : Over B} (f : X ⟶ Y) (q : 𝟙_ (Over B) ⟶ Z) : f ≫ toUnit Y ≫ q = toUnit X ≫ q := by
  rw [← Category.assoc, toUnit_unique (f ≫ toUnit Y) (toUnit X)]

lemma actX_cast' {a b : Fin n} (e : a = b) (x : T ⟶ P.Xs s (I a)) (g : T ⟶ P.G (I a)) :
    lift x g ≫ (P.act (I a) s).act ≫ P.castX I s e =
      lift (x ≫ P.castX I s e) (g ≫ eqToHom (congrArg (fun t => P.G (I t)) e)) ≫ (P.act (I b) s).act := by
  rw [← Category.assoc, actX_cast]

lemma gc_cast {a b : Fin n} (e : a = b) (k : T ⟶ P.KI I) :
    (k ≫ P.gc I a) ≫ eqToHom (congrArg (fun t => P.G (I t)) e) = k ≫ P.gc I b := by
  subst e; simp

lemma yOf_sEnum (o : T ⟶ P.OI I s) (k : Fin Finset.univ.card) :
    yOf o (sEnum Finset.univ k) = o ≫ P.xc I s Finset.univ k :=
  congrArg (o ≫ ·) (P.xc_cast I s (idx_sEnum Finset.univ k))

lemma actMap_xc' {S : Finset (Fin n)} (o : T ⟶ P.OIS I s S) (g : T ⟶ P.KI I) (k : Fin S.card) {Z : Over B}
    (h : (P.X (I (sEnum S k))).obj s ⟶ Z) :
    lift o g ≫ P.actMap I s S ≫ P.xc I s S k ≫ h =
      lift (o ≫ P.xc I s S k) (g ≫ P.gc I (sEnum S k)) ≫ (P.act _ s).act ≫ h := by
  rw [← Category.assoc (P.actMap I s S), ← Category.assoc (lift o g), P.actMap_xc I o g k, Category.assoc]

lemma ins_cc (R S : Finset (Fin n)) : P.ins I s R S ≫ P.cc I s S = P.cc I s R := by simp [ins, cc]

lemma retr_cc {R S : Finset (Fin n)} (hRS : R ⊆ S) : P.retr I s hRS ≫ P.cc I s R = P.cc I s S := by
  simp [retr, cc]

/-! ### Equivariance of the insertions and retractions -/

variable (I s) in
/-- The retraction onto a smaller subset is equivariant. -/
theorem retr_act {R S : Finset (Fin n)} (hRS : R ⊆ S) (o : T ⟶ P.OIS I s S) (k : T ⟶ P.KI I) :
    (lift o k ≫ P.actMap I s S) ≫ P.retr I s hRS = lift (o ≫ P.retr I s hRS) k ≫ P.actMap I s R := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · have hj := hRS (Finset.orderEmbOfFin_mem R rfl j)
    rw [Category.assoc (lift o k ≫ P.actMap I s S), retr_xc, Category.assoc (lift o k), actMap_xc', actX_cast',
      gc_cast (sEnum_idx hj), Category.assoc (lift (o ≫ P.retr I s hRS) k), actMap_xc,
      Category.assoc o (P.retr I s hRS) (P.xc I s R j), retr_xc,
      Category.assoc o (P.xc I s S (idx hj)) (P.castX I s (sEnum_idx hj))]
  · rw [Category.assoc (lift o k ≫ P.actMap I s S), retr_cc, Category.assoc (lift o k), actMap_cc,
      Category.assoc (lift (o ≫ P.retr I s hRS) k), actMap_cc, Category.assoc o (P.retr I s hRS) (P.cc I s R),
      retr_cc]

variable (I s) in
/-- With fixed basepoints, the basepoint insertion is equivariant for all of `K_I`. -/
theorem ins_act (hpt : P.BasepointFixed) (R S : Finset (Fin n)) (o : T ⟶ P.OIS I s R) (k : T ⟶ P.KI I) :
    lift (o ≫ P.ins I s R S) k ≫ P.actMap I s S = (lift o k ≫ P.actMap I s R) ≫ P.ins I s R S := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc (lift (o ≫ P.ins I s R S) k), actMap_xc,
      Category.assoc (lift o k ≫ P.actMap I s R) (P.ins I s R S) (P.xc I s S j),
      Category.assoc o (P.ins I s R S) (P.xc I s S j)]
    by_cases h : sEnum S j ∈ R
    · rw [ins_xc_mem _ _ _ _ _ _ h, Category.assoc (lift o k), actMap_xc', actX_cast', gc_cast (sEnum_idx h),
        Category.assoc o (P.xc I s R (idx h)) (P.castX I s (sEnum_idx h))]
    · rw [ins_xc_not_mem _ _ _ _ _ _ h, comp_toUnit_assoc' o, hpt, comp_toUnit_assoc']
  · rw [Category.assoc (lift (o ≫ P.ins I s R S) k), actMap_cc, Category.assoc o (P.ins I s R S) (P.cc I s S),
      ins_cc, Category.assoc (lift o k ≫ P.actMap I s R) (P.ins I s R S) (P.cc I s S), ins_cc,
      Category.assoc (lift o k), actMap_cc]

/-! ### Rigid objects -/

variable (P s T I) in
/-- Fixed-grading May objects rigid at `S`: the singleton objects outside `S` are the basepoints. -/
def RigidOb (S : Finset (Fin n)) : Type :=
  {a : FixedOb P s T I // ∀ u ∉ S, a.1.a {u} = rkO (I u) (toUnit T ≫ P.pt (I u) s)}

lemma fixedObEquiv_sing (a : FixedOb P s T I) (u : Fin n) :
    a.1.a {u} = rkO (I u) (yOf (fixedObEquiv P s T I a) u) := by
  conv_lhs => rw [← (fixedObEquiv P s T I).symm_apply_apply a]
  exact fixedOb_sing _ u

lemma rigid_point (S : Finset (Fin n)) (a : RigidOb P s T I S) :
    (fixedObEquiv P s T I a.1 ≫ P.retr I s (Finset.subset_univ S)) ≫ P.ins I s S Finset.univ =
      fixedObEquiv P s T I a.1 := by
  set o := fixedObEquiv P s T I a.1
  refine P.OIS_ext I (fun k => ?_) ?_
  · simp only [Category.assoc]
    by_cases h : sEnum Finset.univ k ∈ S
    · rw [ins_xc_mem _ _ _ _ _ _ h, ← Category.assoc (P.retr I s _), retr_xc]
      simp only [Category.assoc, eqToHom_trans]
      have e : idx (Finset.subset_univ S (Finset.orderEmbOfFin_mem S rfl (idx h))) = k :=
        (Finset.univ.orderEmbOfFin rfl).injective ((sEnum_idx _).trans (sEnum_idx h))
      rw [← P.xc_cast I s e]
      rfl
    · rw [ins_xc_not_mem _ _ _ _ _ _ h, comp_toUnit_assoc', comp_toUnit_assoc', ← yOf_sEnum]
      have hr := a.2 _ h
      rw [fixedObEquiv_sing] at hr
      rw [rkO_injective hr]
  · simp only [Category.assoc]
    rw [ins_cc, retr_cc]

/-! ### Rigid arrows -/

lemma fixedMorEquiv_fst (f : FixedMor P s T I) :
    fixedMorEquiv P s T I f ≫ fst _ _ = fixedObEquiv P s T I ⟨f.1.src, f.2⟩ := by
  have h2 := fixedMorEquiv_symm_src (fixedMorEquiv P s T I f)
  rw [Equiv.symm_apply_apply] at h2
  have : (⟨f.1.src, f.2⟩ : FixedOb P s T I) = (fixedObEquiv P s T I).symm (fixedMorEquiv P s T I f ≫ fst _ _) :=
    Subtype.ext h2
  rw [this, Equiv.apply_symm_apply]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
