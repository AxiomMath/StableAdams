module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.CoordinateFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.Subcategory
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.Naturality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fixed-grading May maps and rigid maps on represented action nerves
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {m n : ℕ} {I : Fin m → ℕ}

/-! ### The simplicial action of `K_I` on `O_{I,S}` -/

variable (P I) in
/-- The simplicial object `s ↦ O_{I,S}`. -/
noncomputable def OIsimp (S : Finset (Fin m)) : SimplicialObject (Over B) where
  obj s := P.OIS I s S
  map α := P.OISmap I S α
  map_id _ := P.OISmap_id I S
  map_comp α β := P.OISmap_comp I S α β

variable (P I) in
/-- The simplicial right action of `K_I` on `s ↦ O_{I,S}`. -/
noncomputable def actSimp (S : Finset (Fin m)) : SimplicialRightAct (OIsimp P I S) (P.KI I) where
  act s := P.actIS I s S
  equivariant α _ x g := (P.actIS_natural I S α x g).symm

/-! ### The May maps as a coordinate functor -/

variable (d : PtMap m n)

variable (P I) in
/-- `(F_d, H_d)` as an internal coordinate functor. -/
noncomputable def fdCoord (s : SimplexCategoryᵒᵖ) :
    InternalCoordFunctor (P.actIS I s Finset.univ) (P.actIS (imgGrading I d) s Finset.univ) where
  F := Fd P s I d
  L := Hd P s I d
  tgt x g := by
    have := congrArg (lift x g ≫ ·) (Fd_act (P := P) (s := s) (I := I) d)
    simp only [comp_lift_assoc, lift_fst_assoc] at this
    rw [Category.assoc]
    exact this.symm
  one x := Hd_one d x
  mul x g h := Hd_mul d x g h

lemma whisker_eq_OIKmap {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    (P.OISmap I Finset.univ α ▷ P.KI I) = OIKmap (P := P) (I := I) α := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, lift_fst]
  · rw [whiskerRight_snd, lift_snd]

lemma fixedMorEquiv_simp {s s' : SimplexCategoryᵒᵖ} {T : Over B} (α : s ⟶ s') (f : FixedMor P s T I) :
    fixedMorEquiv P s' T I (FixedMor.simp I α f) = fixedMorEquiv P s T I f ≫ OIKmap α := by
  rw [← Equiv.eq_symm_apply, fixedMorEquiv_symm_simp, Equiv.symm_apply_apply]

lemma gammaFixedMor_simp {s s' : SimplexCategoryᵒᵖ} {T : Over B} (α : s ⟶ s') (f : FixedMor P s T I) :
    gammaFixedMor P s' T I d (FixedMor.simp I α f) = FixedMor.simp (imgGrading I d) α (gammaFixedMor P s T I d f) :=
  Subtype.ext (MayMor.map_reindex _ _ _).symm

/-- `Φ_d` is simplicial. -/
theorem Φd_simp {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    OIKmap α ≫ Φd P s' I d = Φd P s I d ≫ OIKmap (I := imgGrading I d) α := by
  rw [← fixedMorEquiv_gamma, ← Category.id_comp (OIKmap α), fixedMorEquiv_symm_simp, gammaFixedMor_simp,
    fixedMorEquiv_simp, Φd]

/-- `H_d` is simplicial (the label groups are constant). -/
theorem Hd_simp {s s' : SimplexCategoryᵒᵖ} (α : s ⟶ s') :
    (P.OISmap I Finset.univ α ▷ P.KI I) ≫ Hd P s' I d = Hd P s I d := by
  rw [whisker_eq_OIKmap, Hd, ← Category.assoc, Φd_simp, Category.assoc, lift_snd, Hd]

variable (P I) in
/-- The May maps form a simplicial coordinate
functor, hence act on the bisimplicial action nerves and their diagonals. -/
noncomputable def fdSimpCoord :
    SimplicialCoordFunctor (actSimp P I Finset.univ) (actSimp P (imgGrading I d) Finset.univ) where
  Φ s := fdCoord P I d s
  F_natural α := Fd_simp d α
  L_natural α := Hd_simp d α

/-! ### Rigid retractions and insertions -/

variable (P I) in
/-- The retraction `O_{I,S} ⟶ O_{I,R}` with the
identity on labels. -/
noncomputable def retrCoord (s : SimplexCategoryᵒᵖ) {R S : Finset (Fin m)} (hRS : R ⊆ S) :
    InternalCoordFunctor (P.actIS I s S) (P.actIS I s R) :=
  InternalCoordFunctor.ofEquivariant (P.retr I s hRS) (𝟙 _) fun x g => by
    rw [Category.comp_id]; exact retr_act s I hRS x g

variable (P I) in
/-- With fixed basepoints, the basepoint insertion
`O_{I,R} ⟶ O_{I,S}` with the identity on labels. -/
noncomputable def insCoord (hpt : P.BasepointFixed) (s : SimplexCategoryᵒᵖ) (R S : Finset (Fin m)) :
    InternalCoordFunctor (P.actIS I s R) (P.actIS I s S) :=
  InternalCoordFunctor.ofEquivariant (P.ins I s R S) (𝟙 _) fun x g => by
    rw [Category.comp_id]; exact (ins_act s I hpt R S x g).symm

variable (P I) in
/-- The simplicial retraction. -/
noncomputable def retrSimpCoord {R S : Finset (Fin m)} (hRS : R ⊆ S) :
    SimplicialCoordFunctor (actSimp P I S) (actSimp P I R) where
  Φ s := retrCoord P I s hRS
  F_natural α := retr_simp I α hRS
  L_natural α := by
    show (P.OISmap I S α ▷ P.KI I) ≫ snd _ _ ≫ 𝟙 _ = snd _ _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, whiskerRight_snd]

variable (P I) in
/-- The simplicial basepoint insertion. -/
noncomputable def insSimpCoord (hpt : P.BasepointFixed) (R S : Finset (Fin m)) :
    SimplicialCoordFunctor (actSimp P I R) (actSimp P I S) where
  Φ s := insCoord P I hpt s R S
  F_natural α := ins_simp I α R S
  L_natural α := by
    show (P.OISmap I R α ▷ P.KI I) ≫ snd _ _ ≫ 𝟙 _ = snd _ _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id, whiskerRight_snd]

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
