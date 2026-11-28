module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.BaseChange.FixedGradingModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingFunctoriality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.InsertionRetraction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps over a change of base commute with the May maps and the rigid structure maps

* the May maps `F_d`, `Φ_d`, `H_d` (`Fd_bc`, `Φd_bc`, `Hd_bc`), by representability;
* the rigid insertions and retractions (`OISbc_ins`, `OISbc_retr`);
* the model maps of functors of graded permutative categories compatible with `β`
  (`OISbc_hom`, `KIbc_hom`).

Change-of-base analogue of `Perm/RigidLowering.lean` (section `hom`) and `EtGamma/HomNat.lean`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B B' : Scheme.{0}} {b : B' ⟶ B} {P' Q' : GradedPermCat (Over B')} {P Q : GradedPermCat (Over B)}
  (β : BCHom b P' P) {s : SimplexCategoryᵒᵖ} {m n : ℕ}

/-! ### Naturality of the May maps for maps over a change of base -/

section may

variable {I : Fin m → ℕ} (d : PtMap m n)

lemma gammaFixedOb_bc {T' : Over B'} (a : FixedOb P' s T' I) :
    gammaFixedOb P s ((Over.map b).obj T') I d (FixedOb.bc β a) = FixedOb.bc β (gammaFixedOb P' s T' I d a) :=
  Subtype.ext (MayOb.map_reindex _ _ _).symm

lemma gammaFixedMor_bc {T' : Over B'} (f : FixedMor P' s T' I) :
    gammaFixedMor P s ((Over.map b).obj T') I d (FixedMor.bc β f) = FixedMor.bc β (gammaFixedMor P' s T' I d f) :=
  Subtype.ext (MayMor.map_reindex _ _ _).symm

/-- The May object maps commute with maps over a
change of base. -/
theorem Fd_bc :
    (Over.map b).map (Fd P' s I d) ≫ OISbc β (imgGrading I d) s Finset.univ =
      OISbc β I s Finset.univ ≫ Fd P s I d := by
  apply (fixedObEquiv P s _ _).symm.injective
  rw [fixedObEquiv_symm_bc, ← gammaFixedOb_symm, ← Category.id_comp (Fd P' s I d),
    ← gammaFixedOb_symm (o := 𝟙 _), ← gammaFixedOb_bc, ← fixedObEquiv_symm_bc,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The May arrow maps commute with maps over a
change of base. -/
theorem Φd_bc :
    (Over.map b).map (Φd P' s I d) ≫ OIKbc β (s := s) (I := imgGrading I d) =
      OIKbc β (s := s) (I := I) ≫ Φd P s I d := by
  apply (fixedMorEquiv P s _ _).symm.injective
  rw [fixedMorEquiv_symm_bc, ← gammaFixedMor_symm, ← Category.id_comp (Φd P' s I d),
    ← gammaFixedMor_symm (p := 𝟙 _), ← gammaFixedMor_bc, ← fixedMorEquiv_symm_bc,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The arrow-label maps `H_d` commute with maps over a change of base. -/
theorem Hd_bc :
    (Over.map b).map (Hd P' s I d) ≫ KIbc β (imgGrading I d) = OIKbc β (s := s) (I := I) ≫ Hd P s I d := by
  have h := congrArg (· ≫ snd _ _) (Φd_bc β (s := s) (I := I) d)
  simp only [Category.assoc, lift_snd] at h
  rw [Hd, Hd, Functor.map_comp_assoc]
  exact h

end may

/-! ### Rigid insertions and retractions -/

section rigid

variable (I : Fin n → ℕ) (s)

lemma castX_φX {t t' : Fin n} (e : t = t') :
    (Over.map b).map (P'.castX I s e) ≫ β.φX (I t') s = β.φX (I t) s ≫ P.castX I s e := by
  subst e; simp

/-- The model maps over `b` commute with the
basepoint insertions. -/
theorem OISbc_ins (R S : Finset (Fin n)) :
    (Over.map b).map (P'.ins I s R S) ≫ OISbc β I s S = OISbc β I s R ≫ P.ins I s R S := by
  refine P.OIS_ext I (fun k => ?_) ?_
  · rw [Category.assoc, OISbc_xc, ← Functor.map_comp_assoc, Category.assoc (OISbc β I s R)]
    by_cases h : sEnum S k ∈ R
    · rw [P'.ins_xc_mem I s R S k h, P.ins_xc_mem I s R S k h, Functor.map_comp_assoc, castX_φX,
        ← Category.assoc (OISbc β I s R), OISbc_xc, Category.assoc]
    · rw [P'.ins_xc_not_mem I s R S k h, P.ins_xc_not_mem I s R S k h, β.pt, ← Category.assoc,
        comp_toUnit]
  · rw [Category.assoc, OISbc_cc, ← Functor.map_comp_assoc, ins_cc', Category.assoc (OISbc β I s R),
      ins_cc', OISbc_cc]

/-- The model maps over `b` commute with the
retractions. -/
theorem OISbc_retr {R S : Finset (Fin n)} (h : R ⊆ S) :
    (Over.map b).map (P'.retr I s h) ≫ OISbc β I s R = OISbc β I s S ≫ P.retr I s h := by
  refine P.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc, OISbc_xc, ← Functor.map_comp_assoc, P'.retr_xc I s h j,
      Category.assoc (OISbc β I s S), P.retr_xc I s h j, Functor.map_comp_assoc, castX_φX,
      ← Category.assoc (OISbc β I s S), OISbc_xc, Category.assoc]
  · rw [Category.assoc, OISbc_cc, ← Functor.map_comp_assoc, retr_cc', Category.assoc (OISbc β I s S),
      retr_cc', OISbc_cc]

end rigid

/-! ### Compatibility with functors of graded permutative categories -/

section hom

variable {β} {β₂ : BCHom b Q' Q} {F' : GradedPermCat.Hom P' Q'} {F : GradedPermCat.Hom P Q}
  (hc : β.CommHom β₂ F' F) (I : Fin n → ℕ)
include hc

lemma HIbc_hom : (Over.map b).map (HIhom F' I) ≫ HIbc β₂ I = HIbc β I ≫ HIhom F I :=
  finProd_ext _ fun k => by
    rw [Category.assoc, HIbc_finπ, ← Functor.map_comp_assoc, HIhom_finπ, Functor.map_comp_assoc,
      hc.fG, Category.assoc, HIhom_finπ, HIbc_finπ_assoc]

lemma GIbc_hom : (Over.map b).map (GIhom F' I) ≫ GIbc β₂ I = GIbc β I ≫ GIhom F I :=
  finProd_ext _ fun k => by
    rw [Category.assoc, GIbc_finπ, ← Functor.map_comp_assoc, GIhom, finLift_π, Functor.map_comp_assoc,
      hc.fG, Category.assoc, GIhom, finLift_π, GIbc_finπ_assoc]

/-- The label maps over `b` commute with the label maps of compatible functors. -/
theorem KIbc_hom : (Over.map b).map (KIhom F' I) ≫ KIbc β₂ I = KIbc β I ≫ KIhom F I := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, KIbc, lift_fst, ← Functor.map_comp_assoc, KIhom, lift_fst, Functor.map_comp_assoc,
      GIbc_hom hc, Category.assoc, KIhom, lift_fst, KIbc, lift_fst_assoc, Category.assoc]
  · rw [Category.assoc, KIbc, lift_snd, ← Functor.map_comp_assoc, KIhom, lift_snd, Functor.map_comp_assoc,
      HIbc_hom hc, Category.assoc, KIhom, lift_snd, KIbc, lift_snd_assoc, Category.assoc]

/-- The object maps over `b` commute with the object
maps of compatible functors. -/
theorem OISbc_hom (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) :
    (Over.map b).map (OIShom F' I s S) ≫ OISbc β₂ I s S = OISbc β I s S ≫ OIShom F I s S := by
  refine Q.OIS_ext I (fun j => ?_) ?_
  · rw [Category.assoc, OISbc_xc, ← Functor.map_comp_assoc, OIShom_xc, Functor.map_comp_assoc, hc.fX,
      Category.assoc, OIShom_xc, ← Category.assoc (OISbc β I s S), OISbc_xc, Category.assoc]
  · rw [Category.assoc, OISbc_cc, ← Functor.map_comp_assoc, OIShom_cc, Functor.map_comp_assoc,
      HIbc_hom hc, Category.assoc, OIShom_cc, ← Category.assoc (OISbc β I s S), OISbc_cc, Category.assoc]

end hom

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
