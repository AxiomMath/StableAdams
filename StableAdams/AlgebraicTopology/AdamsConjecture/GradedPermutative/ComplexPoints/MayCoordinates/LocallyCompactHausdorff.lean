module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local compactness of the degreewise analytic point spaces

For a block presentation `B` whose spaces `B.U n j` and `B.A n j` are weakly locally compact, the
degreewise analytic point spaces `P.XP i s` are locally compact Hausdorff (`lcT2_XP`, from
`lcT2_DPt`: through the presentation `DPt ≃ₜ * ⊔ ∏ⱼ (A ⊔ Lab × U)`, `smashSumHomeo`; the empty
family in rank zero is a point).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace BlockPres

open GradedPermCat

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P)

theorem lcT2_DPt [∀ n j, WeaklyLocallyCompactSpace (B.U n j)] [∀ n j, WeaklyLocallyCompactSpace (B.A n j)]
    (m : ℕ) (s : SimplexCategory) :
    LocallyCompactSpace (StableAdams.SimplicialSpaceRealization.DPt (U := B.U m) (A := B.A m) s) ∧
      T2Space (StableAdams.SimplicialSpaceRealization.DPt (U := B.U m) (A := B.A m) s) := by
  rcases isEmpty_or_nonempty (B.κ m) with h | h
  · haveI := StableAdams.SimplicialSpaceRealization.subsingleton_DPt_of_isEmpty (U := B.U m) (A := B.A m) s
    haveI := t2Space_of_subsingleton' (StableAdams.SimplicialSpaceRealization.DPt (U := B.U m) (A := B.A m) s)
    haveI : CompactSpace (StableAdams.SimplicialSpaceRealization.DPt (U := B.U m) (A := B.A m) s) := ⟨by
      rcases isEmpty_or_nonempty (StableAdams.SimplicialSpaceRealization.DPt (U := B.U m) (A := B.A m) s) with h' | ⟨⟨x⟩⟩
      · exact Set.univ_eq_empty_iff.2 h' ▸ isCompact_empty
      · rw [show (Set.univ : Set (StableAdams.SimplicialSpaceRealization.DPt (U := B.U m) (A := B.A m) s)) = {x} from
          Set.eq_univ_of_forall (fun y => Set.mem_singleton_iff.2 (Subsingleton.elim y x)) ▸ rfl]
        exact isCompact_singleton⟩
    exact ⟨inferInstance, inferInstance⟩
  · let e := smashSumHomeo fun j : B.κ m => B.A m j ⊕ (StableAdams.SimplicialSpaceRealization.Lab s × B.U m j)
    exact ⟨e.isOpenEmbedding.locallyCompactSpace, e.isEmbedding.t2Space⟩

theorem lcT2_XP [∀ n j, WeaklyLocallyCompactSpace (B.U n j)] [∀ n j, WeaklyLocallyCompactSpace (B.A n j)]
    (i : ℕ) (s : SimplexCategoryᵒᵖ) : LocallyCompactSpace (P.XP i s) ∧ T2Space (P.XP i s) := by
  obtain ⟨h1, h2⟩ := B.lcT2_DPt i s.unop
  haveI : LocallyCompactSpace ((StableAdams.SimplicialSpaceRealization.coneSmash (B.f i)).obj s) := h1
  haveI : T2Space ((StableAdams.SimplicialSpaceRealization.coneSmash (B.f i)).obj s) := h2
  let e := TopCat.homeoOfIso ((B.e i).app s)
  exact ⟨e.isOpenEmbedding.locallyCompactSpace, e.isEmbedding.t2Space⟩

end BlockPres

instance (n : ℕ) (j : snBlock.κ n) : WeaklyLocallyCompactSpace (snBlock.U n j) :=
  inferInstanceAs (WeaklyLocallyCompactSpace (Upunct 1))
instance (n : ℕ) (j : snBlock.κ n) : WeaklyLocallyCompactSpace (snBlock.A n j) :=
  inferInstanceAs (WeaklyLocallyCompactSpace Unit)
instance (n : ℕ) (j : enBlock.κ n) : WeaklyLocallyCompactSpace (enBlock.U n j) :=
  inferInstanceAs (WeaklyLocallyCompactSpace (Upunct 1))
instance (n : ℕ) (j : enBlock.κ n) : WeaklyLocallyCompactSpace (enBlock.A n j) :=
  inferInstanceAs (WeaklyLocallyCompactSpace (Fin 1 → ℂ))
instance (n : ℕ) (j : dglBlock.κ n) : WeaklyLocallyCompactSpace (dglBlock.U n j) :=
  inferInstanceAs (WeaklyLocallyCompactSpace (Upunct n))
instance (n : ℕ) (j : dglBlock.κ n) : WeaklyLocallyCompactSpace (dglBlock.A n j) :=
  inferInstanceAs (WeaklyLocallyCompactSpace (Fin n → ℂ))

instance (i : ℕ) (s : SimplexCategoryᵒᵖ) : LocallyCompactSpace (PSN.XP i s) := (snBlock.lcT2_XP i s).1
instance (i : ℕ) (s : SimplexCategoryᵒᵖ) : T2Space (PSN.XP i s) := (snBlock.lcT2_XP i s).2
instance (i : ℕ) (s : SimplexCategoryᵒᵖ) : LocallyCompactSpace (PEN.XP i s) := (enBlock.lcT2_XP i s).1
instance (i : ℕ) (s : SimplexCategoryᵒᵖ) : T2Space (PEN.XP i s) := (enBlock.lcT2_XP i s).2
instance (i : ℕ) (s : SimplexCategoryᵒᵖ) : LocallyCompactSpace (PDGL.XP i s) := (dglBlock.lcT2_XP i s).1
instance (i : ℕ) (s : SimplexCategoryᵒᵖ) : T2Space (PDGL.XP i s) := (dglBlock.lcT2_XP i s).2

instance (i : ℕ) : LocallyCompactSpace (PSN.GP i) := snGroupConds.lc i
instance (i : ℕ) : T2Space (PSN.GP i) := snGroupConds.t2 i
instance (i : ℕ) : LocallyCompactSpace (PEN.GP i) := enGroupConds.lc i
instance (i : ℕ) : T2Space (PEN.GP i) := enGroupConds.t2 i
instance (i : ℕ) : LocallyCompactSpace (PDGL.GP i) := dglGroupConds.lc i
instance (i : ℕ) : T2Space (PDGL.GP i) := dglGroupConds.t2 i

end

end StableAdams.AlgebraicPermutativeCategories
