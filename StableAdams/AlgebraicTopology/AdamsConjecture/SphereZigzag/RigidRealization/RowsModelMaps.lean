module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Zigzag
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.ActionNerveLevels
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of graded models on the realized rows

For `F : P ⟶ Q` a map of block-presented graded models over `ℂ` (the sphere legs `E → S`, `E → D`):

* `whisker_lift_comm`, `rowHom F r`: the model map `OIShom ⊗ (KIhom)^r` on degree-`r` rows, natural in `s`
  (`OIShom_simp`); `levelPtHomeo_prodMap`, `levelPt_rowHom` on points;
* `rowHomQ`, **`rowReal_rowHomQ`**: under `rowReal`, the realized row map is `|O_I(F)|` (`Zigzag.oIReal`) on the
  base point and the analytic label map on every label.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

theorem whisker_lift_comm {C : Type*} [Category C] [CartesianMonoidalCategory C] {X Y X' Y' G G' : C}
    (a : X ⟶ Y) (b : X' ⟶ Y') (f : X ⟶ X') (f' : Y ⟶ Y') (h : a ≫ f' = f ≫ b) (k : G ⟶ G') :
    (a ▷ G) ≫ lift (fst _ _ ≫ f') (snd _ _ ≫ k) = lift (fst _ _ ≫ f) (snd _ _ ≫ k) ≫ (b ▷ G') := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, whiskerRight_fst, whiskerRight_fst_assoc, lift_fst_assoc, h]
  · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerRight_snd_assoc, lift_snd_assoc]

theorem levelPtHomeo_prodMap {X X' G G' : Over SpecC} (f : X ⟶ X') (k : G ⟶ G') {r : ℕ}
    (x : Pt (nerveObj X G r).hom) :
    levelPtHomeo X' G' r (ptFunctor.map (lift (fst _ _ ≫ f) (snd _ _ ≫ CategoryTheory.Limits.Pi.map fun _ => k)) x) =
      ((ptE X').symm (ptE X (levelPtHomeo X G r x).1 ≫ f), fun j => (ptE G').symm (ptE G ((levelPtHomeo X G r x).2 j) ≫ k)) := by
  have hm : ptE _ (ptFunctor.map (lift (fst _ _ ≫ f) (snd _ _ ≫ CategoryTheory.Limits.Pi.map fun _ => k)) x) =
      ptE _ x ≫ lift (fst _ _ ≫ f) (snd _ _ ≫ CategoryTheory.Limits.Pi.map fun _ => k) := rfl
  refine (levelPtHomeo_apply X' G' r _).trans ?_
  rw [levelPtHomeo_apply X G r x]
  refine Prod.ext ?_ (funext fun j => ?_)
  · dsimp only
    congr 1
    rw [Equiv.apply_symm_apply]
    change ptE _ (ptFunctor.map (lift (fst _ _ ≫ f) (snd _ _ ≫ CategoryTheory.Limits.Pi.map fun _ => k)) x) ≫ fst _ _ =
      (ptE _ x ≫ fst _ _) ≫ f
    rw [hm, Category.assoc, lift_fst, Category.assoc]
  · dsimp only
    congr 1
    rw [Equiv.apply_symm_apply]
    change ptE _ (ptFunctor.map (lift (fst _ _ ≫ f) (snd _ _ ≫ CategoryTheory.Limits.Pi.map fun _ => k)) x) ≫ snd _ _ ≫ Pi.π _ j =
      (ptE _ x ≫ snd _ _ ≫ Pi.π _ j) ≫ k
    rw [hm, Category.assoc, lift_snd_assoc, Category.assoc, CategoryTheory.Limits.Pi.map_π, Category.assoc, Category.assoc]

variable {P Q : GradedPermCat (Over SpecC)} (F : GradedPermCat.Hom P Q) (BP : BlockPres P) (BQ : BlockPres Q)
  {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)]

/-- The model map on the degree-`r` rows: `OIShom ⊗ (KIhom)^r`. -/
def rowHom (r : ℕ) : rowSimp P I r ⟶ rowSimp Q I r where
  app s := lift (fst _ _ ≫ OIShom F I s Finset.univ) (snd _ _ ≫ CategoryTheory.Limits.Pi.map fun _ => KIhom F I)
  naturality _ _ α := whisker_lift_comm _ _ _ _ (OIShom_simp F I α Finset.univ).symm _

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
theorem levelPt_rowHom (r : ℕ) {s : SimplexCategoryᵒᵖ} (p : (anSO (rowSimp P I r)).obj s) :
    levelPtHomeo _ _ r (ptFunctor.map ((rowHom F I r).app s) p) =
      (oIHomPt F s (levelPtHomeo _ _ r p).1, fun k => (ptE _).symm (ptE _ ((levelPtHomeo _ _ r p).2 k) ≫ KIhom F I)) :=
  levelPtHomeo_prodMap (OIShom F I s Finset.univ) (KIhom F I) p

/-- The realized model map on degree-`r` rows. -/
def rowHomQ (r : ℕ) : C(StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r)), StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp Q I r))) :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rowHom F I r) ptFunctor)

/-- **The original graded-model maps (E→S, E→D, …) on the realized rows**: `rowReal ∘ |rowHom F|` applies the
realized object map `|O_I(F)|` (`Zigzag.oIReal`) to the base point and the analytic label map `K_I(F)(ℂ)`
to every label. -/
theorem rowReal_rowHomQ (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r))) :
    rowReal BQ I r (rowHomQ F I r z) =
      (Zigzag.oIReal F (rowReal BP I r z).1, fun k => (ptE _).symm (ptE _ ((rowReal BP I r z).2 k) ≫ KIhom F I)) := by
  obtain ⟨s, p, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv z)
  have hz' : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t) := by rw [hz]; rfl
  subst hz'
  have e0 : rowHomQ F I r (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I r)) s p t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp Q I r)) s
        (ptFunctor.map ((rowHom F I r).app (Opposite.op s)) p) t) := rfl
  have h := levelPt_rowHom F I r p
  have h1 : (levelPtHomeo _ _ r (ptFunctor.map ((rowHom F I r).app (Opposite.op s)) p)).1 =
      oIHomPt F (Opposite.op s) (levelPtHomeo _ _ r p).1 := congrArg Prod.fst h
  have h2 : (levelPtHomeo _ _ r (ptFunctor.map ((rowHom F I r).app (Opposite.op s)) p)).2 =
      fun k => (ptE _).symm (ptE _ ((levelPtHomeo _ _ r p).2 k) ≫ KIhom F I) := congrArg Prod.snd h
  rw [e0, rowReal_mk, rowReal_mk]
  refine Prod.ext ?_ h2
  exact congrArg (fun z => WithGeneratedByTopology.equiv.symm
    (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp Q I Finset.univ)) s z t)) h1

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
