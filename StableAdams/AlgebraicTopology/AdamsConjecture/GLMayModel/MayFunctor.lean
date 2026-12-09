module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.Lowering
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidArrowMayMap
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetraction
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.LoweringComposition
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized May functors of `(𝒟, GL)`: lowering, raising and the pointed May maps

On the realized rigid action categories `|O_J|_{up R} ⋋ GL_J(ℂ)` of `(𝒟, GL)` (`actJ J R`):

* `raiseJ`: the realized raising at an arbitrary grading;
* **`mayCAF_comp`**: `lower ; raise` maps compose to the one through the intersection (`insQ_retrQ_comp`);
* **`lowerJ_self`**: lowering onto the whole support is the identity (`insQ_retrQ`, rigidity);
* **`fdJ_raise`**: for every pointed `d` and `T ⊆ U`, `raise ; F_{d,U} = F_{d,T} ; raise` strictly (`Fd_rigid`);
* **`fdJ_lowerG`**: for every pointed `d` and `T ⊆ U`, `lower ; F_{d,T} = F_{d,U} ; lower` strictly (`Fd_lower`,
  `Hd_lower` with the constant symmetry labels `constSymm_DGL`).
-/

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.Graded
  StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ArithmeticFractureSquare.FdCoord StableAdams.ArithmeticFractureSquare.DiskSphere

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

/-- The realized raising on the realized `(D, GL)` system, at an arbitrary grading. -/
abbrev raiseJ {k : ℕ} (J : Fin k → ℕ) {R R' : Finset (Fin k)} (h : R ⊆ R') :=
  realRaise dglBlock dglGroupConds J (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels
    (whY_realizedDGL k _) (whM_realizedDGL k _) h

section Lower

variable {k : ℕ} (J : Fin k → ℕ)

/-- The value of a realized rigid point. -/
abbrev oval {S : RigidSubset (Fin (k + 1)) 0} (y : OIQS dglBlock dglGroupConds J S) : OIQ PDGL J :=
  (show OIS0 dglBlock dglGroupConds J S from y).1

theorem oval_rigid {R : Finset (Fin k)} (y : OIQS dglBlock dglGroupConds J (up R)) :
    insQ J R (retrQ J R (oval J y)) = oval J y :=
  insQ_retrQ dglBlock dglGroupConds J R _ (show OIS0 dglBlock dglGroupConds J (up R) from y).2

set_option maxHeartbeats 4000000 in
/-- **Realized May maps compose**: `(lower_A ; raise) ; (lower_B ; raise) = lower_{A ∩ B} ; raise`. -/
theorem mayCAF_comp {S T V A B C : Finset (Fin k)} (hA : A ⊆ T) (hB : B ⊆ V) (hC : C ⊆ V) (e : C = A ∩ B) :
    ((lowerJ J A S).comp (raiseJ J hA)).comp ((lowerJ J B T).comp (raiseJ J hB)) =
      (lowerJ J C S).comp (raiseJ J hC) := by
  subst e
  have hobj : ∀ y, (((lowerJ J A S).comp (raiseJ J hA)).comp ((lowerJ J B T).comp (raiseJ J hB))).obMap y =
      ((lowerJ J (A ∩ B) S).comp (raiseJ J hC)).obMap y := fun y =>
    Subtype.ext (insQ_retrQ_comp dglBlock dglGroupConds J A B _)
  refine caf_ext (funext hobj) (funext fun q => Prod.ext ?_ rfl)
  exact (ContArrowFunctor.src_morMap _ q).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ q).symm)

set_option maxHeartbeats 4000000 in
/-- **Lowering onto the whole support is the identity.** -/
theorem lowerJ_self (R : Finset (Fin k)) : lowerJ J R R = ContArrowFunctor.id _ := by
  have hobj : ∀ y, (lowerJ J R R).obMap y = (ContArrowFunctor.id _).obMap y := fun y =>
    Subtype.ext (oval_rigid J y)
  refine caf_ext (funext hobj) (funext fun q => Prod.ext ?_ rfl)
  exact (ContArrowFunctor.src_morMap _ q).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ q).symm)

set_option maxHeartbeats 4000000 in
/-- Raising onto the same support is the identity. -/
theorem raiseJ_self (R : Finset (Fin k)) : raiseJ J (subset_refl R) = ContArrowFunctor.id _ :=
  caf_ext rfl rfl

end Lower

section Fd

variable {m n : ℕ} (J : Fin m → ℕ) (d : PtMap m n)

set_option maxHeartbeats 4000000 in
/-- **The realized pointed May functor commutes with raising**, for every pointed `d` and `T ⊆ U`. -/
theorem fdJ_raise {T U : Finset (Fin m)} (h : T ⊆ U) :
    (raiseJ J h).comp (fdJ J d U) = (fdJ J d T).comp (raiseJ (imgGrading J d) (dI_mono d h)) := by
  have hobj : ∀ y, ((raiseJ J h).comp (fdJ J d U)).obMap y =
      ((fdJ J d T).comp (raiseJ (imgGrading J d) (dI_mono d h))).obMap y := fun y => by
    apply Subtype.ext
    change insQ (imgGrading J d) (dI J d U) (retrQ (imgGrading J d) (dI J d U) (fdQ J d (oval J y))) =
      insQ (imgGrading J d) (dI J d T) (retrQ (imgGrading J d) (dI J d T) (fdQ J d (oval J y)))
    have hr : insQ (imgGrading J d) (dI J d T) (retrQ (imgGrading J d) (dI J d T) (fdQ J d (oval J y))) =
        fdQ J d (oval J y) := by
      rw [← oval_rigid J y]
      exact fdQ_insQ_rigid J d (basepointFixed_DGL SpecC) T _
    rw [hr, ← hr, insQ_retrQ_comp dglBlock dglGroupConds _ (dI J d T) (dI J d U),
      Finset.inter_eq_left.2 (dI_mono d h)]
  refine caf_ext (funext hobj) (funext fun q => Prod.ext ?_ rfl)
  exact (ContArrowFunctor.src_morMap _ q).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ q).symm)

set_option maxHeartbeats 4000000 in
/-- **The realized pointed May functor commutes with lowering**, for every pointed `d` and `T ⊆ U`
(constant symmetry labels). -/
theorem fdJ_lowerG {T U : Finset (Fin m)} (h : T ⊆ U) :
    (lowerJ J T U).comp (fdJ J d T) = (fdJ J d U).comp (lowerJ (imgGrading J d) (dI J d T) (dI J d U)) := by
  have hobj : ∀ y, ((lowerJ J T U).comp (fdJ J d T)).obMap y =
      ((fdJ J d U).comp (lowerJ (imgGrading J d) (dI J d T) (dI J d U))).obMap y := fun y => by
    apply Subtype.ext
    change insQ (imgGrading J d) (dI J d T) (retrQ (imgGrading J d) (dI J d T)
        (fdQ J d (insQ J T (retrQ J T (oval J y))))) =
      insQ (imgGrading J d) (dI J d T) (retrQ (imgGrading J d) (dI J d T)
        (insQ (imgGrading J d) (dI J d U) (retrQ (imgGrading J d) (dI J d U) (fdQ J d (oval J y)))))
    rw [fdQ_lowerQ J d (constSymm_DGL SpecC) T, insQ_retrQ_comp dglBlock dglGroupConds _ (dI J d U) (dI J d T),
      Finset.inter_eq_right.2 (dI_mono d h)]
  refine caf_ext (funext hobj) (funext fun q => Prod.ext ?_ ?_)
  · exact (ContArrowFunctor.src_morMap _ q).trans ((hobj _).trans (ContArrowFunctor.src_morMap _ q).symm)
  · change hdS dglBlock dglGroupConds J d (lowerQS dglBlock dglGroupConds J T _) _ = hdS dglBlock dglGroupConds J d _ _
    rw [hdS_eq, hdS_eq]
    exact congrArg _ (hdQ_lowerQ dglBlock J d (constSymm_DGL SpecC) T _ _)

end Fd

section SSetLevel

/-- The diagonal singular nerve map of a continuous internal functor. -/
abbrev dsing {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) :
    StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (StableAdams.SimplicialSpaceRealization.singBis A.internalNerve) ⟶
      StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (StableAdams.SimplicialSpaceRealization.singBis B.internalNerve) :=
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (StableAdams.SimplicialSpaceRealization.singMap Φ.nerveMap)

theorem dsing_comp {A B C : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (Ψ : ContArrowFunctor B C) :
    dsing (Φ.comp Ψ) = dsing Φ ≫ dsing Ψ := by
  rw [dsing, dsing, dsing, ← Functor.map_comp]
  rfl

theorem dsing_id (A : ContArrowCat.{0}) : dsing (ContArrowFunctor.id A) = 𝟙 _ := by
  rw [dsing, ← (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag).map_id]
  rfl

/-- The universe-one diagonal singular nerve map. -/
abbrev dsU {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) :=
  SSet.uliftFunctor.{1, 0}.map (dsing Φ)

theorem dsU_comp {A B C : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (Ψ : ContArrowFunctor B C) :
    dsU (Φ.comp Ψ) = dsU Φ ≫ dsU Ψ := by
  rw [dsU, dsing_comp, Functor.map_comp]

/-- The diagonal singular nerve of the realized rigid action of `(𝒟, GL)` at `(J, R)`. -/
abbrev dobj {k : ℕ} (J : Fin k → ℕ) (R : Finset (Fin k)) : SSet.{0} :=
  StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (StableAdams.SimplicialSpaceRealization.singBis (actJ J R).actionCat.internalNerve)

theorem dsing_raise_cast {k : ℕ} {J J' : Fin k → ℕ} (hJ : J = J') {R₁ R₂ R₁' R₂' : Finset (Fin k)}
    (h₁ : R₁ = R₁') (h₂ : R₂ = R₂') (h : R₁ ⊆ R₂) (h' : R₁' ⊆ R₂') (e₁ : dobj J R₁ = dobj J' R₁')
    (e₂ : dobj J R₂ = dobj J' R₂') :
    dsing (raiseJ J h) ≫ eqToHom e₂ = eqToHom e₁ ≫ dsing (raiseJ J' h') := by
  subst hJ h₁ h₂
  rw [eqToHom_refl, eqToHom_refl]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem dsing_lower_cast {k : ℕ} {J J' : Fin k → ℕ} (hJ : J = J') {R₁ R₂ R₁' R₂' : Finset (Fin k)}
    (h₁ : R₁ = R₁') (h₂ : R₂ = R₂') (e₁ : dobj J R₁ = dobj J' R₁') (e₂ : dobj J R₂ = dobj J' R₂') :
    dsing (lowerJ J R₁ R₂) ≫ eqToHom e₁ = eqToHom e₂ ≫ dsing (lowerJ J' R₁' R₂') := by
  subst hJ h₁ h₂
  rw [eqToHom_refl, eqToHom_refl]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem nz_inter {k : ℕ} (A B : Finset (Fin (k + 1))) : nz (A ∩ B) = nz A ∩ nz B := by
  ext t
  simp [nz]

variable {n : ℕ} (I : Vec n)

theorem mayMapU_eq {S T : RS n} (f : S ⟶ T) :
    mayMapU I f = dsU ((glLower I (S := S) (T := ⟨f.supp, f.base_mem⟩) f.le_src).comp
      (glRaise I (S := ⟨f.supp, f.base_mem⟩) (T := T) f.le_tgt)) :=
  (dsU_comp _ _).symm

set_option maxHeartbeats 4000000 in
/-- **The realized May model of `(𝒟, GL)` as a sectioned diagram** `RS n ⥤ SSet.{1}`, with
`map f = mayMapU f = lower ; raise`. -/
def glMayF : RS n ⥤ SSet.{1} where
  obj S := glMayU (I := I) S
  map f := mayMapU I f
  map_id S := by
    rw [mayMapU_eq]
    have h1 : glLower I (S := S) (T := ⟨(𝟙 S : S ⟶ S).supp, (𝟙 S : S ⟶ S).base_mem⟩) (𝟙 S : S ⟶ S).le_src =
      ContArrowFunctor.id _ := lowerJ_self _ _
    have h2 : glRaise I (S := ⟨(𝟙 S : S ⟶ S).supp, (𝟙 S : S ⟶ S).base_mem⟩) (T := S) (𝟙 S : S ⟶ S).le_tgt =
      ContArrowFunctor.id _ := raiseJ_self _ _
    rw [h1, h2]
    exact congrArg SSet.uliftFunctor.{1, 0}.map (dsing_id _) |>.trans (SSet.uliftFunctor.{1, 0}.map_id _)
  map_comp f g := by
    rw [mayMapU_eq, mayMapU_eq, mayMapU_eq, ← dsU_comp]
    exact congrArg dsU (mayCAF_comp _ _ _ _ (nz_inter _ _)).symm

@[simp] theorem glMayF_map {S T : RS n} (f : S ⟶ T) : (glMayF I).map f = mayMapU I f := rfl

set_option maxHeartbeats 4000000 in
theorem mayMapU_incl {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    mayMapU I (incl h) = dsU (raiseJ (vecI I) (nz_mono h)) := by
  rw [mayMapU_eq]
  have h1 : glLower I (S := S) (T := ⟨(incl h : S ⟶ T).supp, (incl h : S ⟶ T).base_mem⟩) (incl h : S ⟶ T).le_src =
    ContArrowFunctor.id _ := lowerJ_self _ _
  rw [h1]
  rfl

set_option maxHeartbeats 4000000 in
theorem mayMapU_retr {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    mayMapU I (retr h) = dsU (lowerJ (vecI I) (nz T.carrier) (nz S.carrier)) := by
  rw [mayMapU_eq]
  have h2 : glRaise I (S := ⟨(retr h : S ⟶ T).supp, (retr h : S ⟶ T).base_mem⟩) (T := T) (retr h : S ⟶ T).le_tgt =
    ContArrowFunctor.id _ := raiseJ_self _ _
  rw [h2]
  rfl

end SSetLevel

end StableAdams.SectionedFibrationClassification.FracQ
