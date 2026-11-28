module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ConeProduct.Basic
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite coordinate pieces in each sphere degree
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}}

variable (B) in
/-- Finite coproducts (over `B`) of schemes satisfying `P`, up to isomorphism over `B`. -/
inductive IsFinCoprod (P : ∀ {X : Scheme.{0}}, (X ⟶ B) → Prop) : ∀ {X : Scheme.{0}}, (X ⟶ B) → Prop
  | piece {X : Scheme.{0}} {p : X ⟶ B} : P p → IsFinCoprod P p
  | sigma {ι : Type} [Finite ι] {X : ι → Scheme.{0}} (p : ∀ i, X i ⟶ B) :
      (∀ i, IsFinCoprod P (p i)) → IsFinCoprod P (Sigma.desc p)
  | coprod {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B} :
      IsFinCoprod P p → IsFinCoprod P q → IsFinCoprod P (coprod.desc p q)
  | iso {X Y : Scheme.{0}} (e : X ≅ Y) {q : Y ⟶ B} : IsFinCoprod P q → IsFinCoprod P (e.hom ≫ q)

section prod

variable {P : ∀ {X : Scheme.{0}}, (X ⟶ B) → Prop}

lemma IsFinCoprod.of_eq {X : Scheme.{0}} {p p' : X ⟶ B} (h : IsFinCoprod B P p) (e : p = p') :
    IsFinCoprod B P p' := e ▸ h

/-- Pulling back along a finite coproduct: the sigma step. -/
lemma IsFinCoprod.sigma_prod {ι : Type} [Finite ι] {X : ι → Scheme.{0}} (p : ∀ i, X i ⟶ B)
    {Y : Scheme.{0}} (q : Y ⟶ B) (h : ∀ i, IsFinCoprod B P (pullback.fst (p i) q ≫ p i)) :
    IsFinCoprod B P (pullback.fst (Sigma.desc p) q ≫ Sigma.desc p) := by
  have hpb : IsPullback (Limits.Sigma.map fun i => pullback.fst (p i) q)
      (Sigma.desc fun i => pullback.snd (p i) q) (Sigma.desc p) q :=
    isPullback_sigma fun i => IsPullback.of_hasPullback (p i) q
  refine (IsFinCoprod.iso hpb.isoPullback.symm (IsFinCoprod.sigma _ h)).of_eq ?_
  have e : (Sigma.desc fun i => pullback.fst (p i) q ≫ p i) =
      (Limits.Sigma.map fun i => pullback.fst (p i) q) ≫ Sigma.desc p := by
    apply Sigma.hom_ext; intro i; simp
  rw [Iso.symm_hom, e, ← Category.assoc, IsPullback.isoPullback_inv_fst]

/-- The binary coproduct step. -/
lemma IsFinCoprod.coprod_prod {X X' Y : Scheme.{0}} (p : X ⟶ B) (p' : X' ⟶ B) (q : Y ⟶ B)
    (h : IsFinCoprod B P (pullback.fst p q ≫ p)) (h' : IsFinCoprod B P (pullback.fst p' q ≫ p')) :
    IsFinCoprod B P (pullback.fst (coprod.desc p p') q ≫ coprod.desc p p') := by
  have hpb := isPullback_coprod (IsPullback.of_hasPullback p q) (IsPullback.of_hasPullback p' q)
  refine (IsFinCoprod.iso hpb.isoPullback.symm (IsFinCoprod.coprod h h')).of_eq ?_
  have e : coprod.desc (pullback.fst p q ≫ p) (pullback.fst p' q ≫ p') =
      coprod.map (pullback.fst p q) (pullback.fst p' q) ≫ coprod.desc p p' := by
    apply coprod.hom_ext <;> simp
  rw [Iso.symm_hom, e, ← Category.assoc, IsPullback.isoPullback_inv_fst]

/-- The isomorphism step. -/
lemma IsFinCoprod.iso_prod {X X' Y : Scheme.{0}} (e : X ≅ X') (p : X' ⟶ B) (q : Y ⟶ B)
    (h : IsFinCoprod B P (pullback.fst p q ≫ p)) :
    IsFinCoprod B P (pullback.fst (e.hom ≫ p) q ≫ e.hom ≫ p) := by
  let φ : pullback (e.hom ≫ p) q ≅ pullback p q :=
    { hom := pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _) (by simp) (by simp)
      inv := pullback.map _ _ _ _ e.inv (𝟙 _) (𝟙 _) (by simp) (by simp)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  refine (IsFinCoprod.iso φ h).of_eq ?_
  simp [φ]

/-- Swapping the factors. -/
lemma IsFinCoprod.swap {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B}
    (h : IsFinCoprod B P (pullback.fst q p ≫ q)) : IsFinCoprod B P (pullback.fst p q ≫ p) := by
  refine (IsFinCoprod.iso (pullbackSymmetry p q) h).of_eq ?_
  rw [← Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.condition]

variable (hP : ∀ {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B}, P p → P q → P (pullback.fst p q ≫ p))
include hP

lemma IsFinCoprod.piece_prod {X : Scheme.{0}} {p : X ⟶ B} (hp : P p) {Y : Scheme.{0}} {q : Y ⟶ B}
    (hq : IsFinCoprod B P q) : IsFinCoprod B P (pullback.fst p q ≫ p) := by
  induction hq with
  | piece h => exact IsFinCoprod.piece (hP hp h)
  | sigma q _ ih => exact IsFinCoprod.swap (IsFinCoprod.sigma_prod q p fun i => (ih i).swap)
  | coprod _ _ ih ih' => exact IsFinCoprod.swap (IsFinCoprod.coprod_prod _ _ p ih.swap ih'.swap)
  | iso e _ ih => exact IsFinCoprod.swap (IsFinCoprod.iso_prod e _ p ih.swap)

/-- Finite coproducts of pieces closed under fiber products are closed under fiber products. -/
theorem IsFinCoprod.prod {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B} (hp : IsFinCoprod B P p)
    (hq : IsFinCoprod B P q) : IsFinCoprod B P (pullback.fst p q ≫ p) := by
  induction hp with
  | piece h => exact IsFinCoprod.piece_prod hP h hq
  | sigma p _ ih => exact IsFinCoprod.sigma_prod p q fun i => ih i
  | coprod _ _ ih ih' => exact IsFinCoprod.coprod_prod _ _ q ih ih'
  | iso e _ ih => exact IsFinCoprod.iso_prod e _ q ih

end prod

variable (B) in
/-- Finite fiber products over `B` of copies of `B`, affine spaces `A_a` and punctured affine spaces
`U_a`, up to isomorphism over `B`. -/
inductive IsBasicProd : ∀ {X : Scheme.{0}}, (X ⟶ B) → Prop
  | base : IsBasicProd (𝟙 B)
  | aff (a : ℕ) : IsBasicProd (pA B a)
  | punct (a : ℕ) : IsBasicProd (pU B a)
  | prod {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B} :
      IsBasicProd p → IsBasicProd q → IsBasicProd (pullback.fst p q ≫ p)
  | iso {X Y : Scheme.{0}} (e : X ≅ Y) {q : Y ⟶ B} : IsBasicProd q → IsBasicProd (e.hom ≫ q)

lemma IsFinCoprod.mono {P Q : ∀ {X : Scheme.{0}}, (X ⟶ B) → Prop}
    (hPQ : ∀ {X : Scheme.{0}} {p : X ⟶ B}, P p → Q p) {X : Scheme.{0}} {p : X ⟶ B}
    (h : IsFinCoprod B P p) : IsFinCoprod B Q p := by
  induction h with
  | piece h => exact IsFinCoprod.piece (hPQ h)
  | sigma p _ ih => exact IsFinCoprod.sigma p ih
  | coprod _ _ ih ih' => exact IsFinCoprod.coprod ih ih'
  | iso e _ ih => exact IsFinCoprod.iso e ih

lemma IsFinCoprod.prod_basic {X Y : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ B}
    (hp : IsFinCoprod B (IsBasicProd B) p) (hq : IsFinCoprod B (IsBasicProd B) q) :
    IsFinCoprod B (IsBasicProd B) (pullback.fst p q ≫ p) :=
  IsFinCoprod.prod (fun h h' => IsBasicProd.prod h h') hp hq

variable (B)

/-- The complements of `D^n_s` are `A_n ⨿ ∐_{mixed} U_n`. -/
lemma degree_D_compl (n : ℕ) (s : SimplexCategory) :
    IsFinCoprod B (IsBasicProd B) ((sphereSplitD B n).p s) :=
  IsFinCoprod.coprod (IsFinCoprod.piece (IsBasicProd.aff n))
    (IsFinCoprod.sigma (fun _ : Mixed s => pU B n) fun _ => IsFinCoprod.piece (IsBasicProd.punct n))

/-- The complements of `S_s` are `B ⨿ ∐_{mixed} U_1`. -/
lemma degree_S_compl (s : SimplexCategory) :
    IsFinCoprod B (IsBasicProd B) ((sphereSplitS B).p s) :=
  IsFinCoprod.coprod (IsFinCoprod.piece IsBasicProd.base)
    (IsFinCoprod.sigma (fun _ : Mixed s => pU B 1) fun _ => IsFinCoprod.piece (IsBasicProd.punct 1))

/-- The complements of smash powers of finite coproducts of basic products. -/
lemma degree_pow_compl {K : SplitSimplicial B} (s : SimplexCategory)
    (hK : IsFinCoprod B (IsBasicProd B) (K.p s)) :
    ∀ m, IsFinCoprod B (IsBasicProd B) ((K.smashPow m).p s)
  | 0 => hK
  | m + 1 => (degree_pow_compl s hK m).prod_basic hK

lemma degree_total {K : SplitSimplicial B} (s : SimplexCategory)
    (hK : IsFinCoprod B (IsBasicProd B) (K.p s)) :
    IsFinCoprod B (IsBasicProd B) (splitStr (K.p s)) :=
  IsFinCoprod.coprod (IsFinCoprod.piece IsBasicProd.base) hK

/-- In each fixed degree `s` and rank, `D^n_s`, `S_s`,
`E^{m+1}_s` and `S^{m+1}_s` are finite coproducts of finite products of `B`, affine spaces and
punctured affine spaces (`D^0 = E^0 = S^0 = B` contributes only `B`). -/
theorem sphere_degree_components (n m : ℕ) (s : SimplexCategory) :
    IsFinCoprod B (IsBasicProd B) (splitStr ((sphereSplitD B n).p s)) ∧
      IsFinCoprod B (IsBasicProd B) (splitStr ((sphereSplitS B).p s)) ∧
      IsFinCoprod B (IsBasicProd B) (splitStr (((sphereSplitD B 1).smashPow m).p s)) ∧
      IsFinCoprod B (IsBasicProd B) (splitStr (((sphereSplitS B).smashPow m).p s)) ∧
      IsFinCoprod B (IsBasicProd B) (𝟙 B) :=
  ⟨degree_total B s (degree_D_compl B n s), degree_total B s (degree_S_compl B s),
    degree_total B s (degree_pow_compl B s (degree_D_compl B 1 s) m),
    degree_total B s (degree_pow_compl B s (degree_S_compl B s) m),
    IsFinCoprod.piece IsBasicProd.base⟩

end StableAdams.AlgebraicPermutativeCategories
