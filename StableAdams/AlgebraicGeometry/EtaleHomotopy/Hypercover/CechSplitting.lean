module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.CechFace
public import Mathlib.AlgebraicTopology.SimplicialObject.Split
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The Čech nerve of a separated étale map is split

Let `F : U ⟶ X` be étale and separated, and `Ω` a field such that every point of every Čech term
lies under an `Ω`-point (`hpt`; this holds for instance when `Ω` is separably closed and receives
the residue fields of `X`). Let `N_m ⊆ Č_m` be the complement of the union of the images of the
degeneracies (open, as these images are closed). Then the Čech nerve is split with nondegenerate
parts `N_m` (`cechSplitting`): every `Č_m` is the disjoint union of the open subschemes
`Č(e)(N_b)`, `e : [m] ↠ [b]`. Disjointness and covering are checked on `Ω`-points, where they are
the Eilenberg–Zilber lemma for the simplicial set of `Ω`-points of the Čech nerve.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace CechSplitting

open CechFace

variable (F : Arrow Scheme.{u})

lemma isIso_π_zero : IsIso (π F 0 0) := by
  refine ⟨⟨WidePullback.lift F.hom (fun _ => 𝟙 F.left) (fun _ => by simp), ?_, ?_⟩⟩
  · refine hom_ext' F _ _ fun k => ?_
    rw [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp]
    fin_cases k
    rfl
  · exact WidePullback.lift_π _ _ _ _ _

variable [Etale F.hom]

instance etale_base (m : ℕ) : Etale (base F m) := by
  induction m with
  | zero =>
    have := isIso_π_zero F
    rw [← π_hom F 0 0]
    infer_instance
  | succ m ih =>
    rw [← map_base F (SimplexCategory.δ (0 : Fin (m + 2)))]
    infer_instance

instance etale_map {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) : Etale (F.cechNerve.map α.op) := by
  have : Etale (F.cechNerve.map α.op ≫ base F m) := by rw [map_base]; infer_instance
  exact Etale.of_comp _ (base F m)

lemma map_comp_section {m n : ℕ} (e : ⦋m⦌ ⟶ ⦋n⦌) (s : ⦋n⦌ ⟶ ⦋m⦌) (h : s ≫ e = 𝟙 _) :
    F.cechNerve.map e.op ≫ F.cechNerve.map s.op = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, h, op_id, CategoryTheory.Functor.map_id]

/-- **Čech maps along epimorphisms are open immersions.** -/
instance isOpenImmersion_map_epi {m n : ℕ} (e : ⦋m⦌ ⟶ ⦋n⦌) [Epi e] :
    IsOpenImmersion (F.cechNerve.map e.op) := by
  obtain ⟨⟨hs⟩⟩ := isSplitEpi_of_epi e
  have : Mono (F.cechNerve.map e.op) := mono_of_mono_fac (map_comp_section F e hs.section_ hs.id)
  exact IsOpenImmersion.of_flat_of_mono _

variable [IsSeparated F.hom]

/-- The degenerate locus of `Č_m`. -/
def Dset : (m : ℕ) → Set (F.cechNerve.obj (op ⦋m⦌))
  | 0 => ∅
  | m + 1 => ⋃ i : Fin (m + 1), Set.range (degen F m i).base

lemma isClosed_Dset : (m : ℕ) → IsClosed (Dset F m)
  | 0 => isClosed_empty
  | m + 1 => isClosed_iUnion_of_finite fun i => (degen F m i).isClosedEmbedding.isClosed_range

/-- **The nondegenerate part** `N_m ⊆ Č_m`, an open subscheme. -/
def N (m : ℕ) : (F.cechNerve.obj (op ⦋m⦌)).Opens := ⟨(Dset F m)ᶜ, (isClosed_Dset F m).isOpen_compl⟩

variable (Ω : Type u) [Field Ω]

/-- The simplicial set of `Ω`-points of the Čech nerve. -/
abbrev G : SSet.{u} := F.cechNerve ⋙ coyoneda.obj (op (Spec (.of Ω)))

/-- The point of an `Ω`-point. -/
abbrev pt {T : Scheme.{u}} (y : Spec (.of Ω) ⟶ T) : T := y.base (IsLocalRing.closedPoint _)

lemma range_eq_pt {T : Scheme.{u}} (y : Spec (.of Ω) ⟶ T) : Set.range y.base = {pt Ω y} := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    rw [Set.mem_singleton_iff, Subsingleton.elim s (IsLocalRing.closedPoint _)]
  · rintro rfl
    exact ⟨_, rfl⟩

lemma factors_of_mem {T S : Scheme.{u}} (j : S ⟶ T) [IsOpenImmersion j] (y : Spec (.of Ω) ⟶ T)
    (h : pt Ω y ∈ Set.range j.base) : ∃ w, y = w ≫ j :=
  ⟨IsOpenImmersion.lift j y (by rw [range_eq_pt, Set.singleton_subset_iff]; exact h),
    (IsOpenImmersion.lift_fac _ _ _).symm⟩

lemma mem_of_factors {T S : Scheme.{u}} (j : S ⟶ T) (y : Spec (.of Ω) ⟶ T) (w) (h : y = w ≫ j) :
    pt Ω y ∈ Set.range j.base := by
  subst h
  exact ⟨_, rfl⟩

/-- **Nondegenerate `Ω`-points are those lying in `N_m`.** -/
lemma mem_nonDegenerate_iff {m : ℕ} (y : (G F Ω) _⦋m⦌) :
    y ∈ (G F Ω).nonDegenerate m ↔ pt Ω y ∈ N F m := by
  cases m with
  | zero =>
    simp only [SSet.nondegenerate_zero, Set.mem_univ, true_iff]
    exact fun h => h
  | succ m =>
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ]
    change _ ↔ pt Ω y ∉ ⋃ i : Fin (m + 1), Set.range (degen F m i).base
    simp only [Set.mem_iUnion, Set.mem_range, not_exists]
    constructor
    · intro h i p hp
      obtain ⟨w, hw⟩ := factors_of_mem Ω (degen F m i) y ⟨p, hp⟩
      exact h i w hw.symm
    · intro h i w hw
      obtain ⟨p, hp⟩ := mem_of_factors Ω (degen F m i) y w hw.symm
      exact h i p hp

/-- The inclusion of the nondegenerate part. -/
abbrev ι (m : ℕ) : (N F m).toScheme ⟶ F.cechNerve.obj (op ⦋m⦌) := (N F m).ι

variable {Ω} (hpt : ∀ (m : ℕ) (p : F.cechNerve.obj (op ⦋m⦌)),
  ∃ y : Spec (.of Ω) ⟶ F.cechNerve.obj (op ⦋m⦌), pt Ω y = p)

/-- The summand inclusions. -/
abbrev inj (Δ : SimplexCategoryᵒᵖ) (A : SimplicialObject.Splitting.IndexSet Δ) :
    (N F A.1.unop.len).toScheme ⟶ F.cechNerve.obj Δ :=
  ι F A.1.unop.len ≫ F.cechNerve.map A.e.op

instance (Δ : SimplexCategoryᵒᵖ) (A : SimplicialObject.Splitting.IndexSet Δ) :
    IsOpenImmersion (inj F Δ A) := by
  have : IsOpenImmersion (F.cechNerve.map A.e.op) :=
    isOpenImmersion_map_epi F (m := Δ.unop.len) (n := A.1.unop.len) A.e
  infer_instance

/-- An `Ω`-point lying in the summand `A` is the image of a nondegenerate one. -/
lemma exists_nonDeg_of_mem {Δ : SimplexCategoryᵒᵖ} (A : SimplicialObject.Splitting.IndexSet Δ)
    (y : Spec (.of Ω) ⟶ F.cechNerve.obj Δ) (h : pt Ω y ∈ Set.range (inj F Δ A).base) :
    ∃ z : (G F Ω).nonDegenerate A.1.unop.len, y = (G F Ω).map A.e.op z.1 := by
  obtain ⟨w, rfl⟩ := factors_of_mem Ω _ y h
  refine ⟨⟨w ≫ ι F A.1.unop.len, (mem_nonDegenerate_iff F Ω _).2 ?_⟩, (Category.assoc _ _ _).symm⟩
  have hmem : (ι F A.1.unop.len) (pt Ω w) ∈ Set.range (ι F A.1.unop.len) := ⟨_, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

include hpt in
/-- **The Čech nerve of a separated étale map is split.** -/
theorem isColimit_cofan (Δ : SimplexCategoryᵒᵖ) :
    Nonempty (IsColimit (SimplicialObject.Splitting.cofan' (fun m => (N F m).toScheme)
      F.cechNerve (ι F) Δ)) := by
  refine nonempty_isColimit_cofanMk_of (fun A => inj F Δ A) ?_ ?_
  · rw [eq_top_iff]
    intro p _
    obtain ⟨y, rfl⟩ := hpt Δ.unop.len p
    obtain ⟨b, f, hf, z, hz⟩ := (G F Ω).exists_nonDegenerate y
    obtain ⟨w, hw⟩ := factors_of_mem Ω (ι F b) z.1 (by
      rw [Scheme.Opens.range_ι]
      exact (mem_nonDegenerate_iff F Ω z.1).1 z.2)
    refine (TopologicalSpace.Opens.mem_iSup).2 ⟨SimplicialObject.Splitting.IndexSet.mk f, ?_⟩
    refine ⟨pt Ω w, ?_⟩
    change (w ≫ ι F b ≫ F.cechNerve.map f.op).base (IsLocalRing.closedPoint _) = _
    rw [← Category.assoc, ← hw]
    exact congrArg (fun q => pt Ω q) hz.symm
  · intro A A' hAA'
    rw [Function.onFun, disjoint_iff_inf_le]
    rintro p ⟨hp₁, hp₂⟩
    exfalso
    apply hAA'
    obtain ⟨y, rfl⟩ := hpt Δ.unop.len p
    obtain ⟨z, hz⟩ := exists_nonDeg_of_mem F A y (by simpa using hp₁)
    obtain ⟨z', hz'⟩ := exists_nonDeg_of_mem F A' y (by simpa using hp₂)
    rcases A with ⟨Δ₁, e₁, he₁⟩
    rcases A' with ⟨Δ₂, e₂, he₂⟩
    have hd := (G F Ω).unique_nonDegenerate_dim (m₁ := Δ₁.unop.len) (m₂ := Δ₂.unop.len) y e₁ z hz
      e₂ z' hz'
    obtain ⟨Δ₁⟩ := Δ₁
    obtain ⟨Δ₂⟩ := Δ₂
    obtain rfl : Δ₁ = Δ₂ := SimplexCategory.ext hd
    have := (G F Ω).unique_nonDegenerate_map y e₁ z hz e₂ z' hz'
    subst this
    rfl

include hpt in
/-- **The splitting of the Čech nerve** of a separated étale map, with nondegenerate parts `N_m`. -/
def cechSplitting : SimplicialObject.Splitting F.cechNerve where
  N m := (N F m).toScheme
  ι := ι F
  isColimit' Δ := (isColimit_cofan F hpt Δ).some

end CechSplitting

end StableAdams.EtaleHomotopyType
