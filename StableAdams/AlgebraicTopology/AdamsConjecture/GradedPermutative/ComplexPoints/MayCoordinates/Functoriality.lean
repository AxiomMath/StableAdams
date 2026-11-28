module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingFunctoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Object
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Functoriality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Arrow
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized functor on fixed-index coordinates

For a functor `F : GradedPermCat.Hom P Q` of block-presented systems, the actual model map
`O_I^P ⟶ O_I^Q` (`OIShom`: `F` on singleton factors, `F` on every comparison factor) is simplicial
(`oIHomSO`), and after realization, in the May coordinates, it is the coordinatewise action of the
realized functor `realHom F`: singletons by `|Fⁱ|`, comparison units by the analytic group maps
(`oIFiber_oIHom`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace BlockPres

open GradedPermCat

variable {P Q : GradedPermCat (Over SpecC)} (F : GradedPermCat.Hom P Q) {n : ℕ} (I : Fin n → ℕ)

/-- The actual model map as a simplicial map `O_I^P ⟶ O_I^Q`. -/
def oIHomSO : OIsimp P I Finset.univ ⟶ OIsimp Q I Finset.univ where
  app s := OIShom F I s Finset.univ
  naturality _ _ α := (OIShom_simp F I α Finset.univ).symm

variable {I}

/-- The analytic point map of the model map. -/
def oIHomPt (s : SimplexCategoryᵒᵖ) (o : Pt (P.OIS I s Finset.univ).hom) : Pt (Q.OIS I s Finset.univ).hom :=
  (ptE _).symm (ptE _ o ≫ OIShom F I s Finset.univ)

theorem oiPtHomeo_oIHom (s : SimplexCategoryᵒᵖ) (o : Pt (P.OIS I s Finset.univ).hom) :
    oiPtHomeo I s (oIHomPt F s o) =
      (fun k => fGAn F ((oiPtHomeo I s o).1 k), fun k => fXAn F ((oiPtHomeo I s o).2 k)) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show (oiPtHomeo I s _).1 k = fGAn F ((oiPtHomeo I s o).1 k)
    apply (ptE _).injective
    rw [oiPtHomeo_fst, fGAn, ptE_symm_apply, ptE_symm_apply, oiPtHomeo_fst, oIHomPt, ptE_symm_apply]
    rw [Category.assoc, ← Category.assoc (OIShom F I s Finset.univ), OIShom_cc, Category.assoc, HIhom_finπ,
      ptE_symm_apply]
    simp only [Category.assoc]
  · show (oiPtHomeo I s _).2 k = fXAn F ((oiPtHomeo I s o).2 k)
    apply (ptE _).injective
    rw [oiPtHomeo_snd, fXAn, ptE_symm_apply, ptE_symm_apply, oiPtHomeo_snd, oIHomPt, ptE_symm_apply]
    rw [Category.assoc, OIShom_xc]
    erw [ptE_symm_apply]
    simp only [xc, Category.assoc]

variable {BP : BlockPres P} {BQ : BlockPres Q} (hP : GroupConds P) (hQ : GroupConds Q)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)]

lemma cast_fXr {a b : ℕ} (h : a = b) (x : BP.Xr a) :
    cast (congrArg BQ.Xr h) (fXr F BP BQ a x) = fXr F BP BQ b (cast (congrArg BP.Xr h) x) := by
  subst h; rfl

lemma cast_fGAn {a b : ℕ} (h : a = b) (g : P.GP a) :
    cast (congrArg Q.GP h) (fGAn F g) = fGAn F (cast (congrArg P.GP h) g) := by
  subst h; rfl

/-- **Realized zigzag on fixed-index coordinates**: the realization of the actual model map
`O_I^P ⟶ O_I^Q`, read in the May coordinates, applies the realized object maps `|F|` to every
singleton and the analytic group maps of `F` to every comparison unit. -/
theorem oIFiber_oIHom (s : SimplexCategory) (o : Pt (P.OIS I (op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    BQ.oIFiber hQ I (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (oIHomSO F I) ptFunctor)
        (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t))) =
      ((fun t' => fXr F BP BQ _ ((BP.singHomeo I fun k => BP.mkR s ((oiPtHomeo I (op s) o).2 k) t) t') :
          KPi fun t => BQ.Xr (gradeOf I t)),
        (fun T => Units.map (fGHom F _ : P.GP _ →* Q.GP _) (compHomeo (P := P) hP I (oiPtHomeo I (op s) o).1 T) :
          GPlus Q.GP (extGrade (gradeOf I)))) := by
  have h0 : StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (oIHomSO F I) ptFunctor)
      (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp Q I Finset.univ)) s
        (oIHomPt F (op s) o) t) := rfl
  rw [h0, BQ.oIFiber_mk hQ s _ t, oiPtHomeo_oIHom]
  refine Prod.ext (funext fun t' => ?_) (funext fun T => ?_)
  · show castHomeo BQ.Xr (rI_slot I t') (BQ.mkR s (fXAn F _) t) =
      fXr F BP BQ _ (castHomeo BP.Xr (rI_slot I t') (BP.mkR s _ t))
    rw [← fXr_mk, castHomeo_apply, castHomeo_apply, cast_fXr F (rI_slot I t')]
  · haveI := hP.t2; haveI := hP.lc; haveI := hQ.t2; haveI := hQ.lc
    show unitsVHomeo _ (castHomeo Q.GP (muI_slot I T) (fGAn F _)) =
      Units.map (fGHom F _ : P.GP _ →* Q.GP _) (unitsVHomeo _ (castHomeo P.GP (muI_slot I T) _))
    rw [castHomeo_apply, castHomeo_apply, cast_fGAn F (muI_slot I T)]
    exact Units.ext rfl

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
