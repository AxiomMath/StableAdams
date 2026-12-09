module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.PushoutProduct
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Corner maps of mapping objects and homotopy-cartesian squares

* `hc_iff_of_isPullback_left` (generic simplicial calculus, support for the
  `StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel` calculus): if the left leg `a` of a cospan is a Kan fibration, a square is
  homotopy cartesian iff the map to any strict pullback is a weak equivalence.
* `cornerMap_rlpI_iff_hc`: for a projective cofibration `i : A ⟶ A'` with `A` cofibrant and a
  level fibration `q`, the underlying corner map of `Map(i, q)` is a trivial Kan fibration iff the
  square `Map(A', q)` over `Map(A, q)` is homotopy cartesian (projective SM7 + right properness).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory

set_option linter.style.haveILetI false

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

-- Elaborate `f.op` through `CategoryStruct.toQuiver` (as in Mathlib structures such as
-- `Functor.PullbackObjObj`); the default `ReflQuiver` path makes the kernel unfold the module
-- category instance when the two forms meet.
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

section HC

/-- If `a` is a Kan fibration, a square is homotopy cartesian iff the map `l` to a strict pullback
`A ×_D B` is weak. -/
theorem hc_iff_of_isPullback_left {A B D P Q : SSet.{0}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (ha : SSet.modelCategoryQuillen.J.rlp a)
    {fst : Q ⟶ A} {snd : Q ⟶ B} (h : IsPullback fst snd a b) (l : P ⟶ Q) (hl₁ : l ≫ fst = pa)
    (hl₂ : l ≫ snd = pb) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence l := by
  set j := fibRepI sSetFact b
  set p := fibRepP sSetFact b
  have hjp : j ≫ p = b := fibRep_fac sSetFact b
  have hj : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence j :=
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff j).1 inferInstance
  -- `φ : Q ⟶ A ×_D B^f`
  let φ : Q ⟶ pullback a p := pullback.lift fst (snd ≫ j) (by rw [Category.assoc, hjp, h.w])
  have hφ1 : φ ≫ pullback.fst a p = fst := pullback.lift_fst _ _ _
  have hφ2 : φ ≫ pullback.snd a p = snd ≫ j := pullback.lift_snd _ _ _
  have hsq : IsPullback φ snd (pullback.snd a p) j := by
    refine IsPullback.of_right ?_ hφ2 (IsPullback.of_hasPullback a p)
    rw [hφ1, hjp]
    exact h
  have : Fibration a := (HomotopicalAlgebra.fibration_iff a).2
    (by rw [SSet.modelCategoryQuillen.fibrations_eq]; exact ha)
  have : Fibration (pullback.snd a p) := StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.fibration_pullback_snd a p
  have hφ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence φ :=
    StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration hsq.flip hj
  have hc : comparison sSetFact a b pa pb w = l ≫ φ := by
    apply pullback.hom_ext
    · rw [comparison_fst, Category.assoc, hφ1, hl₁]
    · rw [comparison_snd, Category.assoc, hφ2, ← Category.assoc, hl₂]
  rw [sSetIsHomotopyCartesian_iff]
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (comparison sSetFact a b pa pb w) ↔ _
  rw [hc]
  exact ⟨fun h' => StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hφ h', fun h' => h'.comp hφ⟩

end HC

/-- Naturality of restriction `Map(i, -)`, on underlying simplicial sets. -/
theorem mapG_nat_right {A A' E B : SymmetricSpectrum} (i : A ⟶ A') (q : E ⟶ B) :
    ((MapG.map i.op).app E).right ≫ ((MapG.obj (op A)).map q).right =
      ((MapG.obj (op A')).map q).right ≫ ((MapG.map i.op).app B).right :=
  (congrArg (fun φ => φ.right) ((MapG.map i.op).naturality q)).symm

/-- **Corner maps and homotopy-cartesian squares.** For a projective cofibration `i : A ⟶ A'` with
`A` projectively cofibrant and a level fibration `q : E ⟶ B`, the underlying corner map of
`Map(i, q)` is a trivial Kan fibration iff the square of underlying simplicial sets
```
Map(A', E) ──→ Map(A, E)
    │              │
Map(A', B) ──→ Map(A, B)
```
is homotopy cartesian. -/
theorem cornerMap_rlpI_iff_hc {A A' E B : SymmetricSpectrum} (i : A ⟶ A') (hi : genI.rlp.llp i)
    (hA : genI.rlp.llp (initial.to A)) (q : E ⟶ B) (hq : levelF q) (sq : MapG.PullbackObjObj i q) :
    SSet.modelCategoryQuillen.I.rlp sq.π.right ↔
      IsHomotopyCartesian sSetFact ((MapG.obj (op A)).map q).right ((MapG.map i.op).app B).right
        ((MapG.map i.op).app E).right ((MapG.obj (op A')).map q).right
        (mapG_nat_right i q) := by
  have hJ : SSet.modelCategoryQuillen.J.rlp sq.π.right := (sm7 i hi q hq sq).1
  have hpb : IsPullback sq.fst.right sq.snd.right ((MapG.obj (op A)).map q).right
      ((MapG.map i.op).app B).right := by
    haveI := Inj.plusAdj.rightAdjoint_preservesLimits
    exact sq.isPullback.map (CategoryTheory.Under.forget (Δ[0] : SSet.{0}))
  rw [hc_iff_of_isPullback_left (a := ((MapG.obj (op A)).map q).right)
    (b := ((MapG.map i.op).app B).right) (pa := ((MapG.map i.op).app E).right)
    (pb := ((MapG.obj (op A')).map q).right) _ (mapU_rlpJ A hA q hq) hpb sq.π.right
    (congrArg (fun φ => φ.right) sq.π_fst) (congrArg (fun φ => φ.right) sq.π_snd)]
  exact ⟨fun h => StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ h,
    fun h => StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts.trivialFibration_of_fibration _ hJ h⟩

end StableAdams.SectionedFibrationClassification.SymStab
