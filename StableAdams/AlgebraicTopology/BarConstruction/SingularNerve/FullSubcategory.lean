module

public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
public import StableAdams.CategoryTheory.Monoidal.Permutative.Continuous
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full internal subcategories

For a continuous internal category `A` and a set `s` of objects, `fullSub A s` is the full
subcategory on `s`: objects `s` and arrows with source and target in `s`, both with the k-ified
subspace topology (the convention of `graded-category-rigid-sections`).  Its structure maps are the
restrictions of those of `A`; continuity follows from functoriality of k-ification.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification Topology

namespace StableAdams.ConnectiveComplexKTheory.Graded

variable (A : ContArrowCat.{0}) (s : Set A.Ob)

/-- Arrows with source and target in `s`. -/
def subMor : Set A.Mor := {f | A.src f ∈ s ∧ A.tgt f ∈ s}

/-- Weak Hausdorffness passes to subspaces. -/
theorem isWeakHausdorff_subtype {X : Type} [TopologicalSpace X] (hX : IsWeakHausdorff X)
    (t : Set X) : IsWeakHausdorff t := fun K f => by
  have h := hX K ⟨fun k => (f k).1, continuous_subtype_val.comp f.continuous⟩
  have : Set.range f = Subtype.val ⁻¹' Set.range (fun k => (f k).1) := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩; exact ⟨k, Subtype.ext hk⟩
  rw [this]
  exact h.preimage continuous_subtype_val

/-- Weak Hausdorffness passes to the k-ification. -/
theorem isWeakHausdorff_kspace {X : Type} [TopologicalSpace X] (hX : IsWeakHausdorff X) :
    IsWeakHausdorff (KSpace X) := fun K f => by
  have h := hX K ⟨fun k => (show X from f k), continuous_kspace_val.comp f.continuous⟩
  exact h.preimage continuous_kspace_val

theorem ident_mem (a : s) : A.ident a.1 ∈ subMor A s :=
  ⟨by rw [A.src_ident]; exact a.2, by rw [A.tgt_ident]; exact a.2⟩

theorem comp_mem (f g : subMor A s) (h : A.tgt f.1 = A.src g.1) :
    A.comp f.1 g.1 h ∈ subMor A s :=
  ⟨by rw [A.src_comp]; exact f.2.1, by rw [A.tgt_comp]; exact g.2.2⟩

/-- **The full subcategory on `s`.** -/
def fullSub : ContArrowCat.{0} where
  Ob := KSpace s
  Mor := KSpace (subMor A s)
  src f := (⟨A.src (show subMor A s from f).1, (show subMor A s from f).2.1⟩ : s)
  tgt f := (⟨A.tgt (show subMor A s from f).1, (show subMor A s from f).2.2⟩ : s)
  ident a := (⟨A.ident (show s from a).1, ident_mem A s a⟩ : subMor A s)
  comp f g h := (⟨A.comp (show subMor A s from f).1 (show subMor A s from g).1
      (congrArg Subtype.val h), comp_mem A s f g (congrArg Subtype.val h)⟩ : subMor A s)
  src_ident a := Subtype.ext (A.src_ident _)
  tgt_ident a := Subtype.ext (A.tgt_ident _)
  src_comp f g h := Subtype.ext (A.src_comp _ _ _)
  tgt_comp f g h := Subtype.ext (A.tgt_comp _ _ _)
  ident_comp f := Subtype.ext (A.ident_comp _)
  comp_ident f := Subtype.ext (A.comp_ident _)
  assoc f g k h₁ h₂ := Subtype.ext (A.assoc _ _ _ _ _)
  topOb := inferInstanceAs (TopologicalSpace (KSpace s))
  topMor := inferInstanceAs (TopologicalSpace (KSpace (subMor A s)))
  cgOb := inferInstanceAs (UCompactlyGeneratedSpace.{0} (KSpace s))
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{0} (KSpace (subMor A s)))
  whOb := isWeakHausdorff_kspace (isWeakHausdorff_subtype A.whOb s)
  whMor := isWeakHausdorff_kspace (isWeakHausdorff_subtype A.whMor (subMor A s))
  continuous_src := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous
    ⟨fun f : subMor A s => (⟨A.src f.1, f.2.1⟩ : s),
      (A.continuous_src.comp continuous_subtype_val).subtype_mk _⟩
  continuous_tgt := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous
    ⟨fun f : subMor A s => (⟨A.tgt f.1, f.2.2⟩ : s),
      (A.continuous_tgt.comp continuous_subtype_val).subtype_mk _⟩
  continuous_ident := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous
    ⟨fun a : s => (⟨A.ident a.1, ident_mem A s a⟩ : subMor A s),
      (A.continuous_ident.comp continuous_subtype_val).subtype_mk _⟩
  continuous_comp := by
    let Dom := {p : KSpace (subMor A s) × KSpace (subMor A s) //
      (⟨A.tgt (show subMor A s from p.1).1, (show subMor A s from p.1).2.2⟩ : s) =
        ⟨A.src (show subMor A s from p.2).1, (show subMor A s from p.2).2.1⟩}
    let APB := {q : A.Mor × A.Mor // A.tgt q.1 = A.src q.2}
    let ι : Dom → APB := fun p => ⟨((show subMor A s from p.1.1).1, (show subMor A s from p.1.2).1),
      congrArg Subtype.val p.2⟩
    have hι0 : Continuous ι := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk ?_ ?_
      · exact continuous_subtype_val.comp (continuous_kspace_val.comp
          (continuous_fst.comp continuous_subtype_val))
      · exact continuous_subtype_val.comp (continuous_kspace_val.comp
          (continuous_snd.comp continuous_subtype_val))
    have hι := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨ι, hι0⟩
    have hF : @Continuous Dom A.Mor (TopologicalSpace.compactlyGenerated.{0} Dom) _
        (fun p => A.comp (ι p).1.1 (ι p).1.2 (ι p).2) :=
      @Continuous.comp Dom APB A.Mor (TopologicalSpace.compactlyGenerated.{0} Dom)
        (TopologicalSpace.compactlyGenerated.{0} APB) _ ι (fun q => A.comp q.1.1 q.1.2 q.2)
        A.continuous_comp hι
    have hG : @Continuous Dom (subMor A s) (TopologicalSpace.compactlyGenerated.{0} Dom) _
        (fun p => (⟨A.comp (ι p).1.1 (ι p).1.2 (ι p).2,
          comp_mem A s (show subMor A s from p.1.1) (show subMor A s from p.1.2) (ι p).2⟩ :
            subMor A s)) :=
      @Continuous.subtype_mk A.Mor Dom _ (TopologicalSpace.compactlyGenerated.{0} Dom) _ _ hF _
    exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Dom (subMor A s)
      (TopologicalSpace.compactlyGenerated.{0} Dom) _
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated Dom) _).1 hG

end StableAdams.ConnectiveComplexKTheory.Graded
