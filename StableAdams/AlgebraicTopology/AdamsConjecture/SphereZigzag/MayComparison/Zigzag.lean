module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.ActionCategory
public import StableAdams.AlgebraicTopology.GammaSpace.May.Functoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Functoriality
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized maps of graded models on fixed-index May data

The original zigzag legs `z = sphereZHom B : (E, N) ⟶ (S, N)` and `τ̃ = sphereTauHom : (E, N) ⟶ (D, GL)`
are functors of graded algebraic permutative categories (compatible with the strict tensors
and symmetries). For any `F : GradedPermCat.Hom P Q` of block-presented systems:

* `gradedReal F` is the realized functor `realFunctor F` as a graded functor (object maps `|Fⁱ|`,
  label maps the analytic group maps);
* `oIFiber_oIHom_all` extends the generator formula `oIFiber_oIHom` to every point of `|O_I|`;
* **`realMay_oIToMay`**: the May functoriality of the realized functor carries the class of
  `y ∈ |O_I^P|` to the class of `|O_I(F)|(y) ∈ |O_I^Q|`;
* `realMay_oIArr`: it carries the arrow with coordinates `(x, c; g, h)` out of the class of `y` to
  the arrow with coordinates `(|F|x, F c; F g, F h)` out of the class of `|O_I(F)|(y)`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
 StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.Zigzag

/-! ### Realized side -/

section Real

variable {P Q : GradedPermCat (Over SpecC)} (F : GradedPermCat.Hom P Q) (BP : BlockPres P) (BQ : BlockPres Q)
  (hP : GroupConds P) (hQ : GroupConds Q)

/-- **The realized functor of `F` as a graded functor.** -/
def gradedReal : GradedContPermFunctor (BP.RR hP) (BQ.RR hQ) where
  F := realFunctor F BP BQ hP hQ
  fX := fXr F BP BQ
  fG := fGHom F
  obEquiv_obMap _ := rfl
  morEquiv_morMap _ := rfl

variable {n : ℕ} {I : Fin n → ℕ}
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)]

/-- The realization `|O_I(F)| : |O_I^P| → |O_I^Q|` of the actual model map. -/
def oIReal (y : RealizedMay.OIQ P I) : RealizedMay.OIQ Q I :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (oIHomSO F I) ptFunctor) y

/-- **The generator formula extended to all points**: `|O_I(F)|` acts by `|Fⁱ|` on singletons and
by the analytic group maps on comparison units. -/
theorem oIFiber_oIHom_all (y : RealizedMay.OIQ P I) :
    BQ.oIFiber hQ I (oIReal F y) =
      ((fun t => fXr F BP BQ _ ((show ∀ t, BP.Xr (gradeOf I t) from (BP.oIFiber hP I y).1) t) :
          KPi fun t => BQ.Xr (gradeOf I t)),
        (fun T => Units.map (fGHom F _ : P.GP _ →* Q.GP _)
          ((show ∀ T : HigherSubsets n, UnitsV (P.GP (gradeSum (extGrade (gradeOf I)) T.1)) from
            (BP.oIFiber hP I y).2) T) : GPlus Q.GP (extGrade (gradeOf I)))) := by
  obtain ⟨s, o, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv y)
  have hy : y = WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t) := by
    rw [hz, Equiv.symm_apply_apply]
  subst hy
  rw [oIReal, BlockPres.oIFiber_oIHom F hP hQ s o t, BP.oIFiber_mk hP s o t]

variable (hVP : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((BP.RR hP).G (gradeSum (extGrade f) T.1)))
  (hVQ : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((BQ.RR hQ).G (gradeSum (extGrade f) T.1)))

/-- **The realized functor preserves the fixed-index May objects**: the May functoriality of
`realFunctor F` sends the class of `y` to the class of `|O_I(F)|(y)`. -/
theorem realMay_oIToMay (y : RealizedMay.OIQ P I) :
    ((gradedReal F BP BQ hP hQ).F.mayMap (Fin (n + 1)) 0).obMap (BP.oIToMay hP I hVP y) =
      BQ.oIToMay hQ I hVQ (oIReal F y) := by
  apply ((BQ.RR hQ).gradedObHomeomorph n hVQ).injective
  have e2 : (BQ.RR hQ).gradedObHomeomorph n hVQ (BQ.oIToMay hQ I hVQ (oIReal F y)) =
      ⟨gradeOf I, BQ.oIFiber hQ I (oIReal F y)⟩ :=
    Homeomorph.apply_symm_apply ((BQ.RR hQ).gradedObHomeomorph n hVQ) _
  have e : (BP.RR hP).gradedMayObjEquiv n (BP.oIToMay hP I hVP y) = ⟨gradeOf I, BP.oIFiber hP I y⟩ :=
    Homeomorph.apply_symm_apply ((BP.RR hP).gradedObHomeomorph n hVP) _
  rw [e2]
  refine (GradedContPermFunctor.gradedMayObjEquiv_mayMap (gradedReal F BP BQ hP hQ)
    (show MayObj (BP.RR hP).toPermCat (Fin (n + 1)) 0 from BP.oIToMay hP I hVP y)).trans ?_
  rw [e, oIFiber_oIHom_all F BP BQ hP hQ y]
  rfl

/-! ### Arrows -/

/-- The analytic group maps on `KC I`. -/
def kcMap (k : RealizedMay.KC P I) : RealizedMay.KC Q I :=
  (fun t => fGAn F (k.1 t), fun c => fGAn F (k.2 c))

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
theorem cast_fGAn' {a b : ℕ} (h : a = b) (g : P.GP a) :
    cast (congrArg Q.GP h) (fGAn F g) = fGAn F (cast (congrArg P.GP h) g) := by
  subst h; rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
theorem compHomeo_map (h : KH (P := P) I) (T : HigherSubsets n) :
    compHomeo (P := Q) hQ I (fun c => fGAn F (h c)) T =
      Units.map (fGHom F _ : P.GP _ →* Q.GP _) (compHomeo (P := P) hP I h T) := by
  haveI := hP.t2; haveI := hP.lc; haveI := hQ.t2; haveI := hQ.lc
  show unitsVHomeo _ (castHomeo Q.GP (muI_slot I T) (fGAn F _)) =
    Units.map (fGHom F _ : P.GP _ →* Q.GP _) (unitsVHomeo _ (castHomeo P.GP (muI_slot I T) _))
  rw [castHomeo_apply, castHomeo_apply, cast_fGAn' F (muI_slot I T)]
  exact Units.ext rfl

/-- **The realized functor preserves the fixed-index May arrows**: it sends the arrow with
coordinates `(x, c; g, h)` to the arrow with coordinates `(|F|x, F c; F g, F h)` out of the class of
`|O_I(F)|(y)`. -/
theorem realMay_oIArr (y : RealizedMay.OIQ P I) (k : RealizedMay.KC P I) :
    ((gradedReal F BP BQ hP hQ).F.mayMap (Fin (n + 1)) 0).morMap (RealizedMay.oIArr BP hP hVP y k) =
      RealizedMay.oIArr BQ hQ hVQ (oIReal F y) (kcMap F k) := by
  apply ((BQ.RR hQ).gradedMorHomeomorph n hVQ).injective
  have e2 : (BQ.RR hQ).gradedMorHomeomorph n hVQ (RealizedMay.oIArr BQ hQ hVQ (oIReal F y) (kcMap F k)) =
      ⟨gradeOf I, (BQ.oIFiber hQ I (oIReal F y), RealizedMay.labC hQ (kcMap F k))⟩ :=
    Homeomorph.apply_symm_apply ((BQ.RR hQ).gradedMorHomeomorph n hVQ) _
  have e : (BP.RR hP).gradedMayMorEquiv n (RealizedMay.oIArr BP hP hVP y k) =
      ⟨gradeOf I, (BP.oIFiber hP I y, RealizedMay.labC hP k)⟩ :=
    Homeomorph.apply_symm_apply ((BP.RR hP).gradedMorHomeomorph n hVP) _
  rw [e2]
  refine (GradedContPermFunctor.gradedMayMorEquiv_mayMap (gradedReal F BP BQ hP hQ)
    (show MayArr (BP.RR hP).toPermCat (Fin (n + 1)) 0 from RealizedMay.oIArr BP hP hVP y k)).trans ?_
  rw [e, oIFiber_oIHom_all F BP BQ hP hQ y]
  have hl : RealizedMay.labC hQ (kcMap F k) =
      ((show KPi fun t => Q.GP (gradeOf I t) from fun t =>
          fGHom F _ ((show ∀ t, P.GP (gradeOf I t) from (RealizedMay.labC hP k).1) t)),
        (show GPlus Q.GP (extGrade (gradeOf I)) from fun T => Units.map (fGHom F _ : P.GP _ →* Q.GP _)
          ((show ∀ T : HigherSubsets n, UnitsV (P.GP (gradeSum (extGrade (gradeOf I)) T.1)) from
            (RealizedMay.labC hP k).2) T))) := by
    unfold RealizedMay.labC kcMap
    congr 1
    exact funext fun T => compHomeo_map F hP hQ k.2 T
  rw [hl]
  rfl

end Real

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.Zigzag
