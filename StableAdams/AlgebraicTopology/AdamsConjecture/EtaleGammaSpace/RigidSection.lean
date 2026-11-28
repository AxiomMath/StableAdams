module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.InsertionRetraction
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.LoweringNaturality
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.RigidImage
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Basic
public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.CoordinateFunctorComp
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Rigid sections of the algebraic Γ-space
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {m n : ℕ}

/-! ### The nonzero part of a pointed subset -/

/-- The nonzero part `S ∖ {0}` of a pointed subset of `𝐧 = Fin (n+1)`, as a subset of `Fin n`. -/
def nz (S : Finset (Fin (n + 1))) : Finset (Fin n) := Finset.univ.filter fun t => t.succ ∈ S

lemma nz_mono {S T : Finset (Fin (n + 1))} (h : S ⊆ T) : nz S ⊆ nz T := by
  intro t ht; simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact h ht

lemma nz_inter (S T : Finset (Fin (n + 1))) : nz (S ∩ T) = nz S ∩ nz T := by
  ext t; simp [nz]

/-! ### Rigid nerves and their maps -/

variable (P) in
/-- The rigid diagonal action nerve `Δ ∘ N 𝒜_J^S`. -/
noncomputable abbrev rigN (J : Fin n → ℕ) (S : Finset (Fin n)) : SimplexCategoryᵒᵖ ⥤ Over B :=
  bisimplicialDiag.obj (actionBisimplicial (actSimp P J S))

variable (hpt : P.BasepointFixed)

variable (P) in
/-- The rigid map of a partial identity with support `U ⊆ S ∩ T`, as a simplicial coordinate
functor: retract to `U`, then insert basepoints. -/
noncomputable def rigCoord (J : Fin n → ℕ) {S T U : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) :
    SimplicialCoordFunctor (actSimp P J S) (actSimp P J T) :=
  (retrSimpCoord P J hUS).comp (insSimpCoord P J hpt U T)

lemma rigCoord_F (J : Fin n → ℕ) {S T U : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) (s : SimplexCategoryᵒᵖ) :
    ((rigCoord P hpt J hUS hUT).Φ s).F = P.rigidMap J s hUS hUT := rfl

lemma rigCoord_L (J : Fin n → ℕ) {S T U : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T) (s : SimplexCategoryᵒᵖ) :
    ((rigCoord P hpt J hUS hUT).Φ s).L = snd _ _ := by
  show lift (fst _ _ ≫ P.retr J s hUS) (snd _ _ ≫ 𝟙 _) ≫ snd _ _ ≫ 𝟙 _ = snd _ _
  simp

lemma rigCoord_id (J : Fin n → ℕ) (S : Finset (Fin n)) (h1 h2 : S ⊆ S) :
    rigCoord P hpt J h1 h2 = SimplicialCoordFunctor.id _ :=
  SimplicialCoordFunctor.ext' (fun s => by rw [rigCoord_F]; exact P.rigidMap_id J s S) (fun s => by
    rw [rigCoord_L]; rfl)

lemma rigCoord_comp (J : Fin n → ℕ) {S T W U V X : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T)
    (hVT : V ⊆ T) (hVW : V ⊆ W) (hX : X = U ∩ V) (h1 : X ⊆ S) (h2 : X ⊆ W) :
    (rigCoord P hpt J hUS hUT).comp (rigCoord P hpt J hVT hVW) = rigCoord P hpt J h1 h2 := by
  subst hX
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · show P.rigidMap J s hUS hUT ≫ P.rigidMap J s hVT hVW = P.rigidMap J s h1 h2
    exact P.rigidMap_comp J s hUS hUT hVT hVW
  · rw [rigCoord_L]
    show lift (fst _ _ ≫ _) ((rigCoord P hpt J hUS hUT).Φ s).L ≫ ((rigCoord P hpt J hVT hVW).Φ s).L = snd _ _
    rw [rigCoord_L, rigCoord_L, lift_snd]

lemma rigCoord_diag_id (J : Fin n → ℕ) (S : Finset (Fin n)) (h1 h2 : S ⊆ S) :
    (rigCoord P hpt J h1 h2).diagHom = 𝟙 _ := by
  rw [rigCoord_id, SimplicialCoordFunctor.diagHom_id]

lemma rigCoord_diag_comp (J : Fin n → ℕ) {S T W U V X : Finset (Fin n)} (hUS : U ⊆ S) (hUT : U ⊆ T)
    (hVT : V ⊆ T) (hVW : V ⊆ W) (hX : X = U ∩ V) (h1 : X ⊆ S) (h2 : X ⊆ W) :
    (rigCoord P hpt J h1 h2).diagHom = (rigCoord P hpt J hUS hUT).diagHom ≫ (rigCoord P hpt J hVT hVW).diagHom := by
  rw [← SimplicialCoordFunctor.diagHom_comp, rigCoord_comp hpt J hUS hUT hVT hVW hX h1 h2]

variable (P) in
/-- `S ↦ Δ ∘ N 𝒜_J^S` is a functor on
the rigid subset category `𝓕(𝐧)`. -/
noncomputable def rigidNerveFunctor (J : Fin n → ℕ) :
    StableAdams.SectionedFibrationClassification.RigidSubset (Fin (n + 1)) 0 ⥤ (SimplexCategoryᵒᵖ ⥤ Over B) where
  obj S := rigN P J (nz S.carrier)
  map f := (rigCoord P hpt J (nz_mono f.le_src) (nz_mono f.le_tgt)).diagHom
  map_id S := rigCoord_diag_id hpt J _ _ _
  map_comp {S T W} f g := rigCoord_diag_comp hpt J _ _ _ _ (nz_inter f.supp g.supp) _ _

/-! ### The May maps on rigid sections -/

variable {I : Fin m → ℕ} (d : PtMap m n)

variable (P I) in
/-- The May map restricted to the rigid
piece, `Δ ∘ N 𝒜_I^U ⟶ Δ ∘ N 𝒜_{d_* I}^{d_I(U)}`: insert basepoints, apply `(F_d, H_d)`, retract to
the retained support. -/
noncomputable def fdRigCoord (U : Finset (Fin m)) :
    SimplicialCoordFunctor (actSimp P I U) (actSimp P (imgGrading I d) (dI I d U)) :=
  (insSimpCoord P I hpt U Finset.univ).comp
    ((fdSimpCoord P I d).comp (retrSimpCoord P (imgGrading I d) (Finset.subset_univ (dI I d U))))

lemma fdRigCoord_F (U : Finset (Fin m)) (s : SimplexCategoryᵒᵖ) :
    ((fdRigCoord P hpt I d U).Φ s).F =
      P.ins I s U Finset.univ ≫ Fd P s I d ≫ P.retr (imgGrading I d) s (Finset.subset_univ (dI I d U)) := rfl

lemma fdRigCoord_L (U : Finset (Fin m)) (s : SimplexCategoryᵒᵖ) :
    ((fdRigCoord P hpt I d U).Φ s).L = lift (fst _ _ ≫ P.ins I s U Finset.univ) (snd _ _) ≫ Hd P s I d := by
  show lift (fst _ _ ≫ P.ins I s U Finset.univ) (snd _ _ ≫ 𝟙 _) ≫
    lift (fst _ _ ≫ Fd P s I d) (Hd P s I d) ≫ snd _ _ ≫ 𝟙 _ = _
  simp only [Category.comp_id, lift_snd]

lemma insSimp_L {J : Fin n → ℕ} (R S : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    ((insSimpCoord P J hpt R S).Φ s).L = snd _ _ := Category.comp_id _

lemma retrSimp_L {J : Fin n → ℕ} {R S : Finset (Fin n)} (h : R ⊆ S) (s : SimplexCategoryᵒᵖ) :
    ((retrSimpCoord P J h).Φ s).L = snd _ _ := Category.comp_id _

/-- The rigid insertion of nerves is split by the retraction. -/
theorem ins_retr_diag (J : Fin n → ℕ) {R S : Finset (Fin n)} (hRS : R ⊆ S) :
    (insSimpCoord P J hpt R S).diagHom ≫ (retrSimpCoord P J hRS).diagHom = 𝟙 _ := by
  rw [← SimplicialCoordFunctor.diagHom_comp, ← SimplicialCoordFunctor.diagHom_id]
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · exact P.ins_retr J s hRS
  · show lift (fst _ _ ≫ _) ((insSimpCoord P J hpt R S).Φ s).L ≫ ((retrSimpCoord P J hRS).Φ s).L = snd _ _
    rw [insSimp_L, retrSimp_L, lift_snd]

lemma lower_L (h : ConstSymm P) (s : SimplexCategoryᵒᵖ) {R U : Finset (Fin m)} (hRU : R ⊆ U) :
    lift (fst _ _ ≫ P.retr I s hRU) (snd (P.OIS I s U) (P.KI I)) ≫
        (lift (fst _ _ ≫ P.ins I s R Finset.univ) (snd _ _) ≫ Hd P s I d) =
      lift (fst _ _ ≫ P.ins I s U Finset.univ) (snd _ _) ≫ Hd P s I d := by
  rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd, Hd_lower d h hRU, Category.assoc]

/-- The rigid lift composed with the
inclusion of the rigid section is the May map on the full nerve restricted to the rigid section. -/
theorem fdRig_incl (U : Finset (Fin m)) :
    (fdRigCoord P hpt I d U).diagHom ≫ (insSimpCoord P (imgGrading I d) hpt (dI I d U) Finset.univ).diagHom =
      (insSimpCoord P I hpt U Finset.univ).diagHom ≫ (fdSimpCoord P I d).diagHom := by
  rw [← SimplicialCoordFunctor.diagHom_comp, ← SimplicialCoordFunctor.diagHom_comp]
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · show ((fdRigCoord P hpt I d U).Φ s).F ≫ P.ins _ s _ _ = P.ins I s U Finset.univ ≫ Fd P s I d
    rw [fdRigCoord_F]
    exact (Fd_rigid d hpt U).symm
  · show lift (fst _ _ ≫ _) ((fdRigCoord P hpt I d U).Φ s).L ≫ ((insSimpCoord P _ hpt _ _).Φ s).L =
      lift (fst _ _ ≫ P.ins I s U Finset.univ) ((insSimpCoord P I hpt _ _).Φ s).L ≫ Hd P s I d
    rw [insSimp_L, insSimp_L, lift_snd, fdRigCoord_L]
    rfl

/-- With symmetry labels constant on
grades, naturality for the lowering retractions `R ⊆ U`. -/
theorem fdRig_lower (h : ConstSymm P) {R U : Finset (Fin m)} (hRU : R ⊆ U) :
    (retrSimpCoord P I hRU).diagHom ≫ (fdRigCoord P hpt I d R).diagHom =
      (fdRigCoord P hpt I d U).diagHom ≫ (retrSimpCoord P (imgGrading I d) (dI_mono d hRU)).diagHom := by
  rw [← SimplicialCoordFunctor.diagHom_comp, ← SimplicialCoordFunctor.diagHom_comp]
  congr 1
  refine SimplicialCoordFunctor.ext' (fun s => ?_) (fun s => ?_)
  · show P.retr I s hRU ≫ ((fdRigCoord P hpt I d R).Φ s).F =
      ((fdRigCoord P hpt I d U).Φ s).F ≫ P.retr (imgGrading I d) s (dI_mono d hRU)
    rw [fdRigCoord_F, fdRigCoord_F]
    exact (Fd_lower d h hRU).symm
  · show lift (fst _ _ ≫ P.retr I s hRU) ((retrSimpCoord P I hRU).Φ s).L ≫ ((fdRigCoord P hpt I d R).Φ s).L =
      lift (fst _ _ ≫ _) ((fdRigCoord P hpt I d U).Φ s).L ≫
        ((retrSimpCoord P (imgGrading I d) (dI_mono d hRU)).Φ s).L
    rw [retrSimp_L, retrSimp_L, lift_snd, fdRigCoord_L, fdRigCoord_L]
    exact lower_L d h s hRU

/-! ### Comparison with the graded rigid image -/

/-- The retained support `d_I` on nonzero parts is the nonzero part of the graded rigid
image `StableAdams.SectionedFibrationClassification.rigidImage` of pointed subsets. -/
theorem nz_rigidImage {X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : X ⟶ Y) (a : StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.Vec ℕ X)
    (U : Finset (Fin (X.n + 1))) :
    nz (StableAdams.SectionedFibrationClassification.rigidImage f.toFun 0 a.1 U) = dI (vecI a) (toPtMap f) (nz U) := by
  ext t
  simp only [nz, Finset.mem_filter, Finset.mem_univ, true_and, StableAdams.SectionedFibrationClassification.mem_rigidImage, dI]
  have key : ∀ x : Fin (X.n + 1), f.toFun x = t.succ → ∃ u : Fin X.n, x = u.succ := by
    intro x hx
    cases x using Fin.cases with
    | zero => rw [f.map_zero] at hx; exact absurd hx.symm (Fin.succ_ne_zero t)
    | succ u => exact ⟨u, rfl⟩
  constructor
  · rintro (h | ⟨-, ⟨x, hxU, hx⟩, hall⟩)
    · exact absurd h (Fin.succ_ne_zero t)
    · refine ⟨?_, fun u hu => ?_⟩
      · obtain ⟨u, rfl⟩ := key x hx
        exact ⟨u, hxU, (toPtMap_eq_some f u t).2 hx⟩
      · exact hall u.succ ((toPtMap_eq_some f u t).1 hu)
  · rintro ⟨⟨u, huU, hu⟩, hall⟩
    refine Or.inr ⟨Fin.succ_ne_zero t, ⟨u.succ, huU, (toPtMap_eq_some f u t).1 hu⟩, fun x hx => ?_⟩
    obtain ⟨v, rfl⟩ := key x hx
    exact hall v ((toPtMap_eq_some f v t).2 hx)

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
