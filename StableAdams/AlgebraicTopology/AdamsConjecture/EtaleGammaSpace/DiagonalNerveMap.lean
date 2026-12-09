module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Functors of graded permutative categories on the full and rigid diagonal nerves

For a functor `F : P ⟶ Q` of graded permutative categories (pointed: `F` preserves the basepoint
sections), the induced maps of rigid models commute with

* the rigid insertions and retractions (`OIShom_ins`, `OIShom_retr`; on nerves `homDiag_ins`,
  `homDiag_retr`), and
* the May maps `(F_d, H_d)` (`homDiag_fd`, from `Fd_hom`, `Φd_hom`),

so they are maps of the full and rigid diagonal nerves compatible with every Γ and rigid structure
map. Applied to `sphereZHom`, `sphereTauHom` this gives the zigzag `z`, `τ̃` on all nerves.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj


namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P Q : GradedPermCat (Over B)} (F : GradedPermCat.Hom P Q) {m n : ℕ}

lemma castX_fX (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) {t t' : Fin n} (e : t = t') :
    P.castX I s e ≫ (F.fX (I t')).app s = (F.fX (I t)).app s ≫ Q.castX I s e := by
  subst e; simp

/-- The model maps commute with the basepoint insertions. -/
theorem OIShom_ins (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (R S : Finset (Fin n)) :
    P.ins I s R S ≫ OIShom F I s S = OIShom F I s R ≫ Q.ins I s R S := by
  refine Q.OIS_ext I (fun k => ?_) ?_
  · have e1 : (P.ins I s R S ≫ OIShom F I s S) ≫ Q.xc I s S k =
        (P.ins I s R S ≫ P.xc I s S k) ≫ (F.fX _).app s := by
      rw [Category.assoc, OIShom_xc]; simp only [Category.assoc]
    have e2 : (OIShom F I s R ≫ Q.ins I s R S) ≫ Q.xc I s S k = OIShom F I s R ≫ (Q.ins I s R S ≫ Q.xc I s S k) :=
      Category.assoc _ _ _
    rw [e1, e2]
    by_cases h : sEnum S k ∈ R
    · rw [P.ins_xc_mem I s R S k h, Q.ins_xc_mem I s R S k h, ← Category.assoc, OIShom_xc,
        Category.assoc, Category.assoc, castX_fX]
      simp only [Category.assoc]
    · rw [P.ins_xc_not_mem I s R S k h, Q.ins_xc_not_mem I s R S k h, Category.assoc, F.pt,
        ← Category.assoc, comp_toUnit]
  · rw [Category.assoc, OIShom_cc, ← Category.assoc, ins_cc', Category.assoc, ins_cc', OIShom_cc]

/-- The model maps commute with the retractions. -/
theorem OIShom_retr (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) {R S : Finset (Fin n)} (h : R ⊆ S) :
    P.retr I s h ≫ OIShom F I s R = OIShom F I s S ≫ Q.retr I s h := by
  refine Q.OIS_ext I (fun j => ?_) ?_
  · have e1 : (P.retr I s h ≫ OIShom F I s R) ≫ Q.xc I s R j = (P.retr I s h ≫ P.xc I s R j) ≫ (F.fX _).app s := by
      rw [Category.assoc, OIShom_xc]; simp only [Category.assoc]
    have e2 : (OIShom F I s S ≫ Q.retr I s h) ≫ Q.xc I s R j = OIShom F I s S ≫ (Q.retr I s h ≫ Q.xc I s R j) :=
      Category.assoc _ _ _
    rw [e1, e2, P.retr_xc I s h j, Q.retr_xc I s h j, ← Category.assoc (OIShom F I s S), OIShom_xc,
      Category.assoc, Category.assoc, Category.assoc, castX_fX]
    simp only [Category.assoc]
  · rw [Category.assoc, OIShom_cc, ← Category.assoc, retr_cc', Category.assoc, retr_cc', OIShom_cc]

variable (I : Fin n → ℕ)

/-- The map of rigid diagonal nerves induced by `F`. -/
noncomputable abbrev homDiag (S : Finset (Fin n)) : rigN P I S ⟶ rigN Q I S := (homSimpCoord F (I := I) S).diagHom

lemma homSimp_F (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) : ((homSimpCoord F (I := I) S).Φ s).F = OIShom F I s S :=
  rfl

lemma homSimp_L (S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    ((homSimpCoord F (I := I) S).Φ s).L = snd _ _ ≫ KIhom F I := rfl

/-- **The induced nerve maps commute with the rigid insertions.** -/
theorem homDiag_ins (hP : P.BasepointFixed) (hQ : Q.BasepointFixed) (R S : Finset (Fin n)) :
    (insSimpCoord P I hP R S).diagHom ≫ homDiag F I S = homDiag F I R ≫ (insSimpCoord Q I hQ R S).diagHom := by
  rw [← SimplicialCoordFunctor.diagHom_comp, ← SimplicialCoordFunctor.diagHom_comp]
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · exact OIShom_ins F I s R S
  · show lift (fst _ _ ≫ _) ((insSimpCoord P I hP R S).Φ s).L ≫ ((homSimpCoord F (I := I) S).Φ s).L =
      lift (fst _ _ ≫ _) ((homSimpCoord F (I := I) R).Φ s).L ≫ ((insSimpCoord Q I hQ R S).Φ s).L
    rw [insSimp_L, insSimp_L, homSimp_L, homSimp_L, lift_snd, ← Category.assoc, lift_snd]

/-- **The induced nerve maps commute with the rigid retractions.** -/
theorem homDiag_retr {R S : Finset (Fin n)} (h : R ⊆ S) :
    (retrSimpCoord P I h).diagHom ≫ homDiag F I R = homDiag F I S ≫ (retrSimpCoord Q I h).diagHom := by
  rw [← SimplicialCoordFunctor.diagHom_comp, ← SimplicialCoordFunctor.diagHom_comp]
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · exact OIShom_retr F I s h
  · show lift (fst _ _ ≫ _) ((retrSimpCoord P I h).Φ s).L ≫ ((homSimpCoord F (I := I) R).Φ s).L =
      lift (fst _ _ ≫ _) ((homSimpCoord F (I := I) S).Φ s).L ≫ ((retrSimpCoord Q I h).Φ s).L
    rw [retrSimp_L, retrSimp_L, homSimp_L, homSimp_L, lift_snd, ← Category.assoc, lift_snd]

/-- **The induced nerve maps commute with the May maps** `(F_d, H_d)`. -/
theorem homDiag_fd (d : PtMap n m) :
    homDiag F I Finset.univ ≫ (fdSimpCoord Q I d).diagHom =
      (fdSimpCoord P I d).diagHom ≫ homDiag F (imgGrading I d) Finset.univ := by
  rw [← SimplicialCoordFunctor.diagHom_comp, ← SimplicialCoordFunctor.diagHom_comp]
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · exact Fd_hom (s := s) d F
  · show lift (fst _ _ ≫ OIShom F I s Finset.univ) (snd _ _ ≫ KIhom F I) ≫ ((fdSimpCoord Q I d).Φ s).L =
      lift (fst _ _ ≫ _) ((fdSimpCoord P I d).Φ s).L ≫ (snd _ _ ≫ KIhom F (imgGrading I d))
    have h := congrArg (· ≫ snd _ _) (Φd_hom (s := s) (I := I) d F)
    simp only [Category.assoc] at h
    show lift (fst _ _ ≫ OIShom F I s Finset.univ) (snd _ _ ≫ KIhom F I) ≫ (Q.Φd s I d ≫ snd _ _) =
      lift (fst _ _ ≫ _) (P.Hd s I d) ≫ (snd _ _ ≫ KIhom F (imgGrading I d))
    rw [lift_snd_assoc]
    refine h.trans ?_
    rw [OIKhom, lift_snd]
    rfl

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
