module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.HomotopyCartesian
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.ZeroGrade
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clauses (2) and (3) at the zero grade

When the rigid sections involved are levelwise subsingleton (`AFS.LSub`) and the source section has a vertex, every
map between them is an isomorphism, so the vertical maps of the clause (2) and clause (3) squares are isomorphisms;
the squares are then strict pullbacks along an isomorphism (a Kan fibration), hence homotopy cartesian.

* `isIso_sprodMapU`, `lsub_sprodU`: finite products (the empty product included) of isomorphisms / of levelwise
  subsingleton simplicial sets;
* **`clause2HC_of_lsub`**, **`clause3HC_of_lsub`**: for any `X : RigS G`;
* `lsub_componentwisePLocalization_sec`: the componentwise `p`-localization preserves pointed levelwise subsingleton sections
  (`pU_point`);
* **`clause2HC_componentwisePLocalization_of_lsub`**, **`clause3HC_componentwisePLocalization_of_lsub`**: clauses (2), (3) for `componentwisePLocalization p A` from levelwise
  subsingleton sections of `A` with a vertex (any finite family `ds`);
* **`clause2HC_componentwisePLocalization_glDiskRigidSections_zero`**, **`clause3HC_componentwisePLocalization_glDiskRigidSections_zero`**: at the zero grade `I = 0` the sections of
  `glDiskRigidSections (singularAnalyticRealization 𝟭)` are collapsed (`dsub_collapse`), so clauses (2) (every family `ds`) and (3) (every `d`) hold for
  `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭) eT)` given a vertex of the source section.

The vertex of the source section is an explicit hypothesis.
-/

open CategoryTheory Limits Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.ModP
open SSet.modelCategoryQuillen

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

universe u

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS (LSub)

theorem isIso_of_lsub {X Y : SSet.{u}} (hX : LSub X) (hY : LSub Y) (f : X ⟶ Y) (x : X _⦋0⦌) : IsIso f :=
  StableAdams.ArithmeticFractureSquare.ModP.Et.isIso_of_dsub hX hY f x

theorem isIso_sprodMapU (k : ℕ) : ∀ {A B : Fin k → SSet.{u}} (f : ∀ t, A t ⟶ B t) (_ : ∀ t, IsIso (f t)),
    IsIso (sprodMapU f) := by
  induction k with
  | zero => intro A B f _; show IsIso (𝟙 _); infer_instance
  | succ k ih =>
    intro A B f h
    have := h 0
    have := ih (fun t => f t.succ) (fun t => h t.succ)
    show IsIso (f 0 ⊗ₘ sprodMapU fun t => f t.succ)
    infer_instance

theorem lsub_sprodU (k : ℕ) : ∀ (A : Fin k → SSet.{u}) (_ : ∀ t, LSub (A t)), LSub (sprodU A) := by
  induction k with
  | zero => intro A _ K; exact ⟨fun _ _ => rfl⟩
  | succ k ih =>
    intro A h K
    have := h 0 K
    have := ih (fun t => A t.succ) (fun t => h t.succ) K
    show Subsingleton ((A 0).obj K × (sprodU fun t => A t.succ).obj K)
    infer_instance

theorem isPullback_hc {A B D P : SSet.{u}} {a : A ⟶ D} {b : B ⟶ D} {pa : P ⟶ A} {pb : P ⟶ B}
    (w : pa ≫ a = pb ≫ b) [IsIso a] [IsIso b] [IsIso pb] :
    ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact a b pa pb w :=
  StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_of_isPullback (IsPullback.of_vert_isIso ⟨w⟩)
    (fun _ _ _ _ => inferInstance)

section Generic

variable {G : GradedGamma.{u}} (X : RigS G)

/-- **Clause (2) for levelwise subsingleton sections with a vertex.** -/
theorem clause2HC_of_lsub {n k : ℕ} (I : Vec n) (S : RS n) (ds : Fin k → (FinPt.of n ⟶ FinPt.of 1))
    (hE : LSub ((X.sec n I).obj S)) (hB : LSub ((X.sec n I).obj (zeroRS n)))
    (hE' : ∀ t, LSub ((X.sec 1 (MonoidGamma.push (ds t) I)).obj (imageRS (ds t) I S)))
    (hB' : ∀ t, LSub ((X.sec 1 (MonoidGamma.push (ds t) I)).obj (imageRS (ds t) I (zeroRS n))))
    (v : ((X.sec n I).obj S) _⦋0⦌) : Clause2HC X I S ds := by
  have : IsIso (rretr X I S) := isIso_of_lsub hE hB _ v
  have : IsIso (sprodMapU fun t => tgtRetr X (ds t) I S) :=
    isIso_sprodMapU k _ fun t => isIso_of_lsub (hE' t) (hB' t) _ ((X.lift (ds t) I S).app _ v)
  have : IsIso (singProd I (zeroRS n) ds X) :=
    isIso_of_lsub hB (lsub_sprodU k _ hB') _ ((rretr X I S).app _ v)
  exact isPullback_hc (singProd_retrU X I S ds)

/-- **Clause (3) for levelwise subsingleton sections with a vertex.** -/
theorem clause3HC_of_lsub {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)
    (hE : LSub ((X.sec m I).obj U)) (hB : LSub ((X.sec m I).obj (zeroRS m)))
    (hE' : LSub ((X.sec n (MonoidGamma.push d I)).obj (imageRS d I U)))
    (hB' : LSub ((X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m))))
    (v : ((X.sec m I).obj U) _⦋0⦌) : Clause3HC X d I U := by
  have : IsIso (rretr X I U) := isIso_of_lsub hE hB _ v
  have : IsIso (tgtRetr X d I U) := isIso_of_lsub hE' hB' _ ((X.lift d I U).app _ v)
  have : IsIso (X.lift d I (zeroRS m)) := isIso_of_lsub hB hB' _ ((rretr X I U).app _ v)
  have h1 : rretr X I U ≫ rzsec X I U = 𝟙 _ := by
    rw [← cancel_mono (rretr X I U), Category.assoc, rzsec_rretr, Category.comp_id, Category.id_comp]
  have : IsIso (rQuotProj X d I U) := by
    refine ⟨rQuotSec X d I U, ?_, rQuotSec_proj X d I U⟩
    refine pushout.hom_ext ?_ ?_
    · rw [← Category.assoc, rQuotMap_proj, Category.comp_id, ← rzsec_quotMap, ← Category.assoc, h1,
        Category.id_comp]
    · rw [← Category.assoc, rQuotSec_proj, Category.id_comp, Category.comp_id]
  exact isPullback_hc (pd_proj X d I U)

end Generic

section PL

variable (p : ℕ) [Fact p.Prime] (A : RigSObj.{u})

/-- `𝒫_p Sing |·|` of a pointed levelwise subsingleton section is pointed levelwise subsingleton. -/
theorem lsub_componentwisePLocalization_sec {n : ℕ} (I : Vec n) (S : RS n) (h : LSub ((A.X.sec n I).obj S))
    (v : ((A.X.sec n I).obj S) _⦋0⦌) :
    LSub (((componentwisePLocalization p A).X.sec n I).obj S) ∧ Nonempty ((((componentwisePLocalization p A).X.sec n I).obj S) _⦋0⦌) := by
  have : Subsingleton (SSet.toTop.obj ((A.X.sec n I).obj S)) := StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.real_sub _ h v
  have hsr : LSub (SR.obj ((A.X.sec n I).obj S)) :=
    StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.sing_sub (SSet.toTop.obj ((A.X.sec n I).obj S))
  obtain ⟨h1, h2⟩ := pU_point p (SR.obj ((A.X.sec n I).obj S)) hsr
    ((sSetTopAdj.unit.app ((A.X.sec n I).obj S)).app _ v)
  exact ⟨h1, h2 _⟩

/-- **Clause (2) for `componentwisePLocalization p A`** from pointed levelwise subsingleton sections of `A`. -/
theorem clause2HC_componentwisePLocalization_of_lsub {n k : ℕ} (I : Vec n) (S : RS n) (ds : Fin k → (FinPt.of n ⟶ FinPt.of 1))
    (hE : LSub ((A.X.sec n I).obj S)) (hB : LSub ((A.X.sec n I).obj (zeroRS n)))
    (hE' : ∀ t, LSub ((A.X.sec 1 (MonoidGamma.push (ds t) I)).obj (imageRS (ds t) I S)))
    (hB' : ∀ t, LSub ((A.X.sec 1 (MonoidGamma.push (ds t) I)).obj (imageRS (ds t) I (zeroRS n))))
    (v : ((A.X.sec n I).obj S) _⦋0⦌) : Clause2HC (componentwisePLocalization p A).X I S ds :=
  clause2HC_of_lsub _ I S ds (lsub_componentwisePLocalization_sec p A I S hE v).1
    (lsub_componentwisePLocalization_sec p A I (zeroRS n) hB ((rretr A.X I S).app _ v)).1
    (fun t => (lsub_componentwisePLocalization_sec p A _ _ (hE' t) ((A.X.lift (ds t) I S).app _ v)).1)
    (fun t => (lsub_componentwisePLocalization_sec p A _ _ (hB' t)
      ((tgtRetr A.X (ds t) I S).app _ ((A.X.lift (ds t) I S).app _ v))).1)
    (lsub_componentwisePLocalization_sec p A I S hE v).2.some

/-- **Clause (3) for `componentwisePLocalization p A`** from pointed levelwise subsingleton sections of `A`. -/
theorem clause3HC_componentwisePLocalization_of_lsub {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)
    (hE : LSub ((A.X.sec m I).obj U)) (hB : LSub ((A.X.sec m I).obj (zeroRS m)))
    (hE' : LSub ((A.X.sec n (MonoidGamma.push d I)).obj (imageRS d I U)))
    (hB' : LSub ((A.X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m))))
    (v : ((A.X.sec m I).obj U) _⦋0⦌) : Clause3HC (componentwisePLocalization p A).X d I U :=
  clause3HC_of_lsub _ d I U (lsub_componentwisePLocalization_sec p A I U hE v).1
    (lsub_componentwisePLocalization_sec p A I (zeroRS m) hB ((rretr A.X I U).app _ v)).1
    (lsub_componentwisePLocalization_sec p A _ _ hE' ((A.X.lift d I U).app _ v)).1
    (lsub_componentwisePLocalization_sec p A _ _ hB' ((tgtRetr A.X d I U).app _ ((A.X.lift d I U).app _ v))).1
    (lsub_componentwisePLocalization_sec p A I U hE v).2.some

end PL

section Row

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve

variable (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

theorem lsub_glDiskRigidSections_zero {n : ℕ} (I : Vec n) (hI : I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) (S : RS n) :
    LSub (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S) :=
  StableAdams.ArithmeticFractureSquare.ModP.Et.dsub_collapse hI _

/-- **Clause (2) for `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` at the zero grade**, for every finite family `ds`. -/
theorem clause2HC_componentwisePLocalization_glDiskRigidSections_zero {n k : ℕ} (I : Vec n) (hI : I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) (S : RS n)
    (ds : Fin k → (FinPt.of n ⟶ FinPt.of 1)) (v : (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj S) _⦋0⦌) :
    Clause2HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X I S ds := by
  have h1 : ∀ t, MonoidGamma.push (ds t) I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) := fun t => by
    subst hI; exact StableAdams.AlgebraicPermutativeCategories.GradedPermCat.push_zv _
  exact clause2HC_componentwisePLocalization_of_lsub p _ I S ds (lsub_glDiskRigidSections_zero eT I hI S) (lsub_glDiskRigidSections_zero eT I hI _)
    (fun t => lsub_glDiskRigidSections_zero eT _ (h1 t) _) (fun t => lsub_glDiskRigidSections_zero eT _ (h1 t) _) v

/-- **Clause (3) for `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` at the zero grade**, for every `d`. -/
theorem clause3HC_componentwisePLocalization_glDiskRigidSections_zero {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)
    (hI : I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m)) (U : RS m)
    (v : (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec m I).obj U) _⦋0⦌) :
    Clause3HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X d I U := by
  have h1 : MonoidGamma.push d I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) := by
    subst hI; exact StableAdams.AlgebraicPermutativeCategories.GradedPermCat.push_zv _
  exact clause3HC_componentwisePLocalization_of_lsub p _ d I U (lsub_glDiskRigidSections_zero eT I hI U) (lsub_glDiskRigidSections_zero eT I hI _)
    (lsub_glDiskRigidSections_zero eT _ h1 _) (lsub_glDiskRigidSections_zero eT _ h1 _) v

end Row

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
