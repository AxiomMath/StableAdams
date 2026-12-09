module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero

@[expose] public section

/-!
# Weak equivalences preserving a discrete decomposition restrict to weak equivalences

A **partition** of a simplicial set `X` indexed by `ι` is a family of subcomplexes `P i` such that every simplex
lies in exactly one `P i` (a discrete grading, e.g. by a commutative monoid). If a Kan–Quillen weak equivalence
`f : X → Y` carries `P i` into `Q i` for partitions `P`, `Q`, then every restriction `f_i : P i → Q i` is a weak
equivalence, including the empty parts (`restrict_weak`): a nonempty part is a retract of the whole map (constant
retraction on the other parts), and an empty part of `X` forces the corresponding part of `Y` to be empty by the
`π₀`-bijection, components being contained in a single part.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.SectionedFibrationClassification.OpTot

open StableAdams.GammaSpaceHomotopyTheory Classical

variable {X Y : SSet.{u}} {ι : Type u}

/-- A partition of a simplicial set into subcomplexes. -/
structure Partition (X : SSet.{u}) (ι : Type u) where
  /-- the parts -/
  P : ι → X.Subcomplex
  cover : ∀ (U : SimplexCategoryᵒᵖ) (σ : X.obj U), ∃ i, σ ∈ (P i).obj U
  disj : ∀ (U : SimplexCategoryᵒᵖ) (σ : X.obj U) (i j : ι), σ ∈ (P i).obj U → σ ∈ (P j).obj U → i = j

variable (PX : Partition X ι) (PY : Partition Y ι) (f : X ⟶ Y)
  (hP : ∀ i U σ, σ ∈ (PX.P i).obj U → f.app U σ ∈ (PY.P i).obj U)

lemma Partition.mem_map_iff (Pt : Partition X ι) (i : ι) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (σ : X.obj U) :
    X.map θ σ ∈ (Pt.P i).obj V ↔ σ ∈ (Pt.P i).obj U := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Pt.cover U σ
    obtain rfl := Pt.disj V _ i j h ((Pt.P j).map θ hj)
    exact hj
  · intro h
    exact (Pt.P i).map θ h

include hP in
/-- **The restriction** `f_i : P i → Q i`. -/
def restrict (i : ι) : (PX.P i : SSet.{u}) ⟶ (PY.P i : SSet.{u}) :=
  SSet.Subcomplex.lift ((PX.P i).ι ≫ f) (by
    rintro U _ ⟨σ, rfl⟩
    exact hP i U σ.1 σ.2)

/-- The constant degenerate simplex at a vertex. -/
abbrev cst (x₀ : X _⦋0⦌) (U : SimplexCategoryᵒᵖ) : X.obj U := X.map (SimplexCategory.const U.unop ⦋0⦌ 0).op x₀

lemma cst_map (x₀ : X _⦋0⦌) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) : X.map θ (cst x₀ U) = cst x₀ V := by
  rw [cst, cst, ← Functor.map_comp_apply]
  congr 2

/-- The underlying function of the constant retraction. -/
noncomputable def rval (Pt : Partition X ι) (i : ι) (x₀ : X _⦋0⦌) (U : SimplexCategoryᵒᵖ) (σ : X.obj U) : X.obj U :=
  if σ ∈ (Pt.P i).obj U then σ else cst x₀ U

lemma rval_mem (Pt : Partition X ι) (i : ι) (x₀ : X _⦋0⦌) (h₀ : x₀ ∈ (Pt.P i).obj (op ⦋0⦌))
    (U : SimplexCategoryᵒᵖ) (σ : X.obj U) : rval Pt i x₀ U σ ∈ (Pt.P i).obj U := by
  unfold rval
  split
  · assumption
  · exact (Pt.P i).map _ h₀

/-- The constant retraction onto a part containing the vertex `x₀`. -/
noncomputable def retr (Pt : Partition X ι) (i : ι) (x₀ : X _⦋0⦌) (h₀ : x₀ ∈ (Pt.P i).obj (op ⦋0⦌)) :
    X ⟶ (Pt.P i : SSet.{u}) where
  app U := TypeCat.ofHom fun σ => ⟨rval Pt i x₀ U σ, rval_mem Pt i x₀ h₀ U σ⟩
  naturality U V θ := by
    ext σ
    apply Subtype.ext
    change rval Pt i x₀ V (X.map θ σ) = X.map θ (rval Pt i x₀ U σ)
    unfold rval
    by_cases h : σ ∈ (Pt.P i).obj U
    · simp only [(Pt.mem_map_iff i θ σ).2 h, h, ↓reduceIte]
    · have h2 : X.map θ σ ∉ (Pt.P i).obj V := fun h'' => h ((Pt.mem_map_iff i θ σ).1 h'')
      simp only [h2, h, ↓reduceIte, cst_map]

lemma retr_ι (Pt : Partition X ι) (i : ι) (x₀ : X _⦋0⦌) (h₀ : x₀ ∈ (Pt.P i).obj (op ⦋0⦌)) :
    (Pt.P i).ι ≫ retr Pt i x₀ h₀ = 𝟙 _ := by
  ext U σ
  apply Subtype.ext
  change rval Pt i x₀ U σ.1 = σ.1
  unfold rval
  simp only [σ.2, ↓reduceIte]

include hP in
lemma retr_square (i : ι) (x₀ : X _⦋0⦌) (h₀ : x₀ ∈ (PX.P i).obj (op ⦋0⦌)) :
    retr PX i x₀ h₀ ≫ restrict PX PY f hP i = f ≫ retr PY i (f.app _ x₀) (hP i _ x₀ h₀) := by
  ext U σ
  apply Subtype.ext
  change f.app U (rval PX i x₀ U σ) = rval PY i (f.app _ x₀) U (f.app U σ)
  unfold rval
  by_cases h : σ ∈ (PX.P i).obj U
  · simp only [h, hP i U σ h, ↓reduceIte]
  · have h' : f.app U σ ∉ (PY.P i).obj U := by
      intro h''
      obtain ⟨j, hj⟩ := PX.cover U σ
      obtain rfl := PY.disj U _ i j h'' (hP j U σ hj)
      exact h hj
    simp only [h, h', ↓reduceIte]
    exact NatTrans.naturality_apply f _ x₀

/-- Every simplex has a vertex in its own part. -/
lemma vertex_mem (Pt : Partition X ι) (i : ι) {U : SimplexCategoryᵒᵖ} (σ : X.obj U) (h : σ ∈ (Pt.P i).obj U) :
    X.map (SimplexCategory.const ⦋0⦌ U.unop 0).op σ ∈ (Pt.P i).obj (op ⦋0⦌) := (Pt.P i).map _ h

/-- Components lie in a single part. -/
lemma part_of_eqvGen (Pt : Partition X ι) (i : ι) {x y : X _⦋0⦌} (h : Relation.EqvGen SSet.π₀Rel x y) :
    x ∈ (Pt.P i).obj (op ⦋0⦌) ↔ y ∈ (Pt.P i).obj (op ⦋0⦌) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    obtain ⟨j, hj⟩ := Pt.cover _ e.edge
    have ha : a ∈ (Pt.P j).obj (op ⦋0⦌) := by rw [← e.src_eq]; exact (Pt.P j).map _ hj
    have hb : b ∈ (Pt.P j).obj (op ⦋0⦌) := by rw [← e.tgt_eq]; exact (Pt.P j).map _ hj
    constructor
    · intro hi; obtain rfl := Pt.disj _ a i j hi ha; exact hb
    · intro hi; obtain rfl := Pt.disj _ b i j hi hb; exact ha
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

include hP in
/-- **A weak equivalence preserving a discrete decomposition is weak on every part**, including empty ones. -/
theorem restrict_weak (hf : SSetW.IsWeakEquivalence f) (i : ι) :
    SSetW.IsWeakEquivalence (restrict PX PY f hP i) := by
  by_cases hne : ∃ x₀ : X _⦋0⦌, x₀ ∈ (PX.P i).obj (op ⦋0⦌)
  · obtain ⟨x₀, h₀⟩ := hne
    let R : RetractArrow (restrict PX PY f hP i) f :=
      { i := Arrow.homMk (PX.P i).ι (PY.P i).ι rfl
        r := Arrow.homMk (retr PX i x₀ h₀) (retr PY i (f.app _ x₀) (hP i _ x₀ h₀)) (retr_square PX PY f hP i x₀ h₀)
        retract := Arrow.hom_ext _ _ (retr_ι PX i x₀ h₀) (retr_ι PY i _ (hP i _ x₀ h₀)) }
    exact MorphismProperty.of_retract (P := SSetW.weakEquivalences) R hf
  · simp only [not_exists] at hne
    have hX : ∀ U, IsEmpty ((PX.P i : SSet.{u}).obj U) := fun U =>
      ⟨fun σ => hne _ (vertex_mem PX i σ.1 σ.2)⟩
    have hY0 : ∀ y : Y _⦋0⦌, y ∉ (PY.P i).obj (op ⦋0⦌) := by
      intro y hy
      obtain ⟨c, hc⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk y)
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      have he := (SSet.π₀.mk_eq_mk_iff _ _).1 hc
      obtain ⟨j, hj⟩ := PX.cover _ x
      have hfx : f.app _ x ∈ (PY.P j).obj (op ⦋0⦌) := hP j _ x hj
      have hyj := (part_of_eqvGen PY j he).1 hfx
      obtain rfl := PY.disj _ y i j hy hyj
      exact hne x hj
    have hY : ∀ U, IsEmpty ((PY.P i : SSet.{u}).obj U) := fun U =>
      ⟨fun σ => hY0 _ (vertex_mem PY i σ.1 σ.2)⟩
    have : IsIso (restrict PX PY f hP i) := by
      have : ∀ U, IsIso ((restrict PX PY f hP i).app U) := fun U => by
        rw [isIso_iff_bijective]
        exact ⟨fun a => (hX U).elim a, fun b => (hY U).elim b⟩
      exact NatIso.isIso_of_isIso_app _
    exact SSetW.isWeakEquivalence_of_isIso _

end StableAdams.SectionedFibrationClassification.OpTot
