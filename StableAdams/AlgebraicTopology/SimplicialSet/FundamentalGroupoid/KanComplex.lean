module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Edge
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BoundaryRelativeHomotopy
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Riou's fundamental groupoid of a Kan complex

Adapted from the second half of `TopCatModelCategory/SSet/FundamentalGroupoid.lean` in J. Riou's
`topcat-model-category`, revision `6c0c356`: in a Kan complex, composites and inverses of
edges exist, `CompStruct` satisfies the associativity moves, homotopies of edges relative to the
boundary are the same as the relations `HomotopyL`/`HomotopyR`, and the homotopy classes of edges
form a groupoid `FundamentalGroupoid X` with composition `Hom.comp` induced by the chosen
composites `Edge.comp`.  A map of Kan complexes induces `mapFundamentalGroupoid f`.

Implementation notes (proofs only).  Horn fillers come from `horn.IsCompatible.exists_lift_of_kanComplex`;
the passage between homotopies `Δ[1] ⊗ Δ[1] ⟶ X` and `CompStruct`s uses the prism simplices
`PrismRel.ιP` and the collapse `PrismRel.Φ 1` instead of Riou's `square` API.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  HomotopicalAlgebra

universe u

set_option autoImplicit false

namespace StableAdams.GammaSpaceHomotopyTheory.Models.Riou

open SSet

variable {X : SSet.{u}}

lemma exists_fill [KanComplex X] {n : ℕ} (i : Fin (n + 2))
    (f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X) (hf : horn.IsCompatible f) :
    ∃ φ : Δ[n + 1] ⟶ X, ∀ (j : Fin (n + 2)) (hj : j ≠ i), stdSimplex.δ j ≫ φ = f j hj :=
  hf.exists_lift_of_kanComplex

namespace FundamentalGroupoid

namespace Edge

variable {x₀ x₁ x₂ x₃ : FundamentalGroupoid X}

namespace CompStruct

variable [KanComplex X]

/-- Riou's `CompStruct.left_inverse`. -/
lemma left_inverse (p : Edge x₀ x₁) :
    ∃ (q : Edge x₁ x₀), Nonempty (CompStruct q p (Edge.id x₁)) := by
  obtain ⟨β, hβ⟩ := exists_fill (n := 1) 2 (fun j _ => ![p.map, SSet.const x₁.pt, p.map] j) (by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk ⊢
    exact p.comm₁)
  have h₁₂' : stdSimplex.δ 0 ≫ β = p.map := hβ 0 (by decide)
  have h₀₂' : stdSimplex.δ 1 ≫ β = SSet.const x₁.pt := hβ 1 (by decide)
  refine ⟨Edge.mk (stdSimplex.δ 2 ≫ β) ?_ ?_,
    ⟨{ map := β, h₀₁ := rfl, h₁₂ := h₁₂', h₀₂ := h₀₂' }⟩⟩
  · have := stdSimplex.{u}.δ_comp_δ_self (n := 0) (i := 1)
    dsimp at this
    rw [← reassoc_of% this, h₀₂', comp_const]
  · have := stdSimplex.{u}.δ_comp_δ (n := 0) (i := 0) (j := 1) (by simp)
    dsimp at this
    rw [reassoc_of% this, h₁₂', p.comm₀]

/-- Riou's `CompStruct.right_inverse`. -/
lemma right_inverse (p : Edge x₀ x₁) :
    ∃ (q : Edge x₁ x₀), Nonempty (CompStruct p q (Edge.id x₀)) := by
  obtain ⟨β, hβ⟩ := exists_fill (n := 1) 0 (fun j _ => ![p.map, SSet.const x₀.pt, p.map] j) (by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk ⊢
    exact p.comm₀.symm)
  have h₀₂' : stdSimplex.δ 1 ≫ β = SSet.const x₀.pt := hβ 1 (by decide)
  have h₀₁' : stdSimplex.δ 2 ≫ β = p.map := hβ 2 (by decide)
  refine ⟨Edge.mk (stdSimplex.δ 0 ≫ β) ?_ ?_,
    ⟨{ map := β, h₀₁ := h₀₁', h₁₂ := rfl, h₀₂ := h₀₂' }⟩⟩
  · have := stdSimplex.{u}.δ_comp_δ (n := 0) (i := 0) (j := 1) (by simp)
    dsimp at this
    rw [← reassoc_of% this, h₀₁', p.comm₁]
  · have := stdSimplex.{u}.δ_comp_δ_self (n := 0) (i := 0)
    dsimp at this
    rw [reassoc_of% this, h₀₂', comp_const]

/-- Riou's `CompStruct.assoc`. -/
noncomputable def assoc {f₀₁ : Edge x₀ x₁} {f₁₂ : Edge x₁ x₂} {f₂₃ : Edge x₂ x₃}
    {f₀₂ : Edge x₀ x₂} {f₁₃ : Edge x₁ x₃} {f₀₃ : Edge x₀ x₃}
    (h₀₂ : CompStruct f₀₁ f₁₂ f₀₂) (h₁₃ : CompStruct f₁₂ f₂₃ f₁₃)
    (h : CompStruct f₀₁ f₁₃ f₀₃) : CompStruct f₀₂ f₂₃ f₀₃ := by
  apply Nonempty.some
  obtain ⟨β, hβ⟩ := exists_fill (n := 2) 1
    (fun j _ => ![h₁₃.map, h₁₃.map, h.map, h₀₂.map] j) (by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk ⊢
    exact h₀₂.h₀₁.symm)
  have hα₁ : stdSimplex.δ 0 ≫ β = h₁₃.map := hβ 0 (by decide)
  have hα₂ : stdSimplex.δ 2 ≫ β = h.map := hβ 2 (by decide)
  have hα₃ : stdSimplex.δ 3 ≫ β = h₀₂.map := hβ 3 (by decide)
  exact ⟨{
    map := stdSimplex.δ 1 ≫ β
    h₀₁ := by
      have := stdSimplex.{u}.δ_comp_δ (n := 1) (i := 1) (j := 2) (by simp)
      dsimp at this
      rw [← h₀₂.h₀₂, ← hα₃, reassoc_of% this]
    h₁₂ := by
      have := stdSimplex.{u}.δ_comp_δ_self (n := 1) (i := 0)
      dsimp at this
      rw [← h₁₃.h₁₂, ← hα₁, reassoc_of% this]
    h₀₂ := by
      have := stdSimplex.{u}.δ_comp_δ_self (n := 1) (i := 1)
      dsimp at this
      rw [← h.h₀₂, ← hα₂, reassoc_of% this] }⟩

/-- Riou's `CompStruct.assoc'`. -/
noncomputable def assoc' {f₀₁ : Edge x₀ x₁} {f₁₂ : Edge x₁ x₂} {f₂₃ : Edge x₂ x₃}
    {f₀₂ : Edge x₀ x₂} {f₁₃ : Edge x₁ x₃} {f₀₃ : Edge x₀ x₃}
    (h₀₂ : CompStruct f₀₁ f₁₂ f₀₂) (h₁₃ : CompStruct f₁₂ f₂₃ f₁₃)
    (h : CompStruct f₀₂ f₂₃ f₀₃) : CompStruct f₀₁ f₁₃ f₀₃ := by
  apply Nonempty.some
  obtain ⟨β, hβ⟩ := exists_fill (n := 2) 2
    (fun j _ => ![h₁₃.map, h.map, h.map, h₀₂.map] j) (by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk ⊢)
  have hα₁ : stdSimplex.δ 0 ≫ β = h₁₃.map := hβ 0 (by decide)
  have hα₂ : stdSimplex.δ 1 ≫ β = h.map := hβ 1 (by decide)
  have hα₃ : stdSimplex.δ 3 ≫ β = h₀₂.map := hβ 3 (by decide)
  exact ⟨{
    map := stdSimplex.δ 2 ≫ β
    h₀₁ := by
      have := stdSimplex.{u}.δ_comp_δ (n := 1) (i := 2) (j := 2) (by simp)
      dsimp at this
      rw [← h₀₂.h₀₁, ← hα₃, reassoc_of% this]
    h₁₂ := by
      have := stdSimplex.{u}.δ_comp_δ (n := 1) (i := 0) (j := 1) (by simp)
      dsimp at this
      rw [← h₁₃.h₀₂, ← hα₁, reassoc_of% this]
    h₀₂ := by
      have := stdSimplex.{u}.δ_comp_δ_self (n := 1) (i := 1)
      dsimp at this
      rw [← h.h₀₂, ← hα₂, reassoc_of% this] }⟩

end CompStruct

/-- Riou's `Edge.exists_compStruct`. -/
lemma exists_compStruct [KanComplex X] (p₀₁ : Edge x₀ x₁) (p₁₂ : Edge x₁ x₂) :
    ∃ (p₀₂ : Edge x₀ x₂), Nonempty (CompStruct p₀₁ p₁₂ p₀₂) := by
  obtain ⟨β, hβ⟩ := exists_fill (n := 1) 1 (fun j _ => ![p₁₂.map, p₁₂.map, p₀₁.map] j) (by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk ⊢
    rw [p₁₂.comm₀, p₀₁.comm₁])
  have h₁₂' : stdSimplex.δ 0 ≫ β = p₁₂.map := hβ 0 (by decide)
  have h₀₁' : stdSimplex.δ 2 ≫ β = p₀₁.map := hβ 2 (by decide)
  refine ⟨Edge.mk (stdSimplex.δ 1 ≫ β) ?_ ?_,
    ⟨{ map := β, h₀₁ := h₀₁', h₁₂ := h₁₂', h₀₂ := rfl }⟩⟩
  · have := stdSimplex.{u}.δ_comp_δ_self (n := 0) (i := 1)
    dsimp at this
    rw [reassoc_of% this, h₀₁', p₀₁.comm₀]
  · have := stdSimplex.{u}.δ_comp_δ (n := 0) (i := 0) (j := 0) (by simp)
    dsimp at this
    rw [reassoc_of% this, h₁₂', p₁₂.comm₁]

/-- Riou's `Edge.HomotopyL`. -/
abbrev HomotopyL (p q : Edge x₀ x₁) := CompStruct p (Edge.id x₁) q
/-- Riou's `Edge.HomotopyR`. -/
abbrev HomotopyR (p q : Edge x₀ x₁) := CompStruct (Edge.id x₀) p q

section

variable (p q r : Edge x₀ x₁)

variable {p q r} [KanComplex X]

noncomputable def HomotopyL.symm (h : HomotopyL p q) : HomotopyL q p :=
  CompStruct.assoc h (CompStruct.compId _) (CompStruct.compId p)

noncomputable def HomotopyR.symm (h : HomotopyR p q) : HomotopyR q p :=
  CompStruct.assoc' (CompStruct.idComp _) h (CompStruct.idComp p)

noncomputable def HomotopyL.homotopyR (h : HomotopyL p q) : HomotopyR p q :=
  HomotopyR.symm (CompStruct.assoc' (CompStruct.idComp p) h (CompStruct.compId p))

noncomputable def HomotopyR.homotopyL (h : HomotopyR p q) : HomotopyL p q :=
  HomotopyL.symm (CompStruct.assoc h (CompStruct.compId p) (CompStruct.idComp p))

noncomputable def HomotopyL.trans (h : HomotopyL p q) (h' : HomotopyL q r) : HomotopyL p r :=
  CompStruct.assoc (CompStruct.idComp p) h h'.homotopyR

end

/-- Riou's `CompStruct.unique`. -/
noncomputable def CompStruct.unique [KanComplex X] {p₀₁ : Edge x₀ x₁} {p₁₂ : Edge x₁ x₂}
    {p₀₂ : Edge x₀ x₂} (h : CompStruct p₀₁ p₁₂ p₀₂)
    {p₀₁' : Edge x₀ x₁} {p₁₂' : Edge x₁ x₂} {p₀₂' : Edge x₀ x₂}
    (h' : CompStruct p₀₁' p₁₂' p₀₂')
    (h₀₁ : HomotopyL p₀₁ p₀₁') (h₁₂ : HomotopyL p₁₂ p₁₂') : HomotopyL p₀₂ p₀₂' :=
  CompStruct.assoc h (CompStruct.compId p₁₂)
    (CompStruct.assoc (CompStruct.compId p₀₁) h₁₂.homotopyR
      (CompStruct.assoc' h₀₁ (CompStruct.idComp p₁₂') h'))

/-! ### Homotopies of edges versus `HomotopyL` -/

lemma yonedaEquiv_symm_comp_desc {m : ℕ} (x₀ x₁ : X _⦋0⦌) (z : (∂Δ[1] : SSet.{u}).obj (op ⦋m⦌)) :
    SSet.yonedaEquiv.symm z ≫ boundary₁.desc x₀ x₁ =
      SSet.const (if boundary₁.val z = 0 then x₀ else x₁) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, boundary₁.desc_app]
  rfl

/-- A map into the prism whose first coordinate is constant at `c` is sent by a homotopy of
edges to the corresponding endpoint. -/
lemma comp_h_eq_const_of_fst {p q : Edge x₀ x₁} (h : RelativeMorphism.Homotopy p q) {m : ℕ}
    (g : (Δ[m] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (c : Fin 2)
    (hc : ∀ t, (SSet.yonedaEquiv g).1 t = c) :
    g ≫ h.h = SSet.const (if c = 0 then x₀.pt else x₁.pt) := by
  have hmem : (SSet.yonedaEquiv g).1 ∈ (boundary 1).obj (op ⦋m⦌) :=
    (mem_boundary_iff_notMem_range _).2 ⟨1 - c, fun ⟨t, ht⟩ => by
      rw [hc t] at ht; revert ht; fin_cases c <;> decide⟩
  let z : (∂Δ[1] : SSet.{u}).obj (op ⦋m⦌) := ⟨_, hmem⟩
  have hz : boundary₁.val z = c := hc 0
  have hg : g = lift (SSet.yonedaEquiv.symm z) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g).2) ≫
      ((boundary 1).ι ▷ Δ[1]) := by
    rw [lift_whiskerRight]
    apply SSet.yonedaEquiv.injective
    refine Prod.ext ?_ ?_
    · change _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ (boundary 1).ι)
      rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
      rfl
    · change _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g).2)
      rw [Equiv.apply_symm_apply]
  rw [hg, Category.assoc, h.rel, lift_fst_assoc, Category.assoc, Subcomplex.topIso_inv_ι,
    Category.comp_id, yonedaEquiv_symm_comp_desc, hz]

open PrismRel in
lemma fst_δ_ιP_one_zero (t : Fin 2) :
    (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ ιP.{u} (1 : Fin 2))).1 t = 1 := by
  fin_cases t <;> rfl

open PrismRel in
lemma fst_δ_ιP_zero_two (t : Fin 2) :
    (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ ιP.{u} (0 : Fin 2))).1 t = 0 := by
  fin_cases t <;> rfl

open PrismRel in
lemma fst_δ_cP_one (k : Fin 2) (t : Fin 1) :
    (SSet.yonedaEquiv (stdSimplex.δ k ≫ cP.{u} (n := 1) 1)).1 t = 1 - k := by
  fin_cases k <;> fin_cases t <;> rfl

namespace Homotopy

open PrismRel

variable {p q : Edge x₀ x₁} (h : RelativeMorphism.Homotopy p q)

/-- The diagonal edge of a homotopy of edges. -/
noncomputable abbrev diagonal : Edge x₀ x₁ :=
  Edge.mk (cP (n := 1) 1 ≫ h.h)
    (by rw [← Category.assoc, comp_h_eq_const_of_fst h _ 0 (fst_δ_cP_one 1)]; rfl)
    (by rw [← Category.assoc, comp_h_eq_const_of_fst h _ 1 (fst_δ_cP_one 0)]; rfl)

/-- Riou's `Homotopy.homotopyLDiagonal`. -/
noncomputable def homotopyLDiagonal : HomotopyL p (diagonal h) where
  map := ιP (1 : Fin 2) ≫ h.h
  h₀₁ := by
    rw [← Category.assoc, show stdSimplex.δ (2 : Fin 3) = stdSimplex.δ (1 : Fin 2).succ from rfl,
      δ_ιP_succ, show ((1 : Fin 2).succ : Fin 3) = Fin.last 2 from rfl, cP_last, h.h₀]
  h₁₂ := by
    rw [← Category.assoc, comp_h_eq_const_of_fst h _ 1 fst_δ_ιP_one_zero]; rfl
  h₀₂ := by
    rw [← Category.assoc, show stdSimplex.δ (1 : Fin 3) = stdSimplex.δ (1 : Fin 2).castSucc from rfl,
      δ_ιP_castSucc]; rfl

/-- Riou's `Homotopy.homotopyRDiagonal`. -/
noncomputable def homotopyRDiagonal : HomotopyR q (diagonal h) where
  map := ιP (0 : Fin 2) ≫ h.h
  h₀₁ := by
    rw [← Category.assoc, comp_h_eq_const_of_fst h _ 0 fst_δ_ιP_zero_two]; rfl
  h₁₂ := by
    rw [← Category.assoc, show stdSimplex.δ (0 : Fin 3) = stdSimplex.δ (0 : Fin 2).castSucc from rfl,
      δ_ιP_castSucc, show ((0 : Fin 2).castSucc : Fin 3) = 0 from rfl, cP_zero, h.h₁]
  h₀₂ := by
    rw [← Category.assoc, show stdSimplex.δ (1 : Fin 3) = stdSimplex.δ (0 : Fin 2).succ from rfl,
      δ_ιP_succ]; rfl

/-- Riou's `Homotopy.homotopyL`. -/
noncomputable def homotopyL [KanComplex X] : HomotopyL p q :=
  (homotopyLDiagonal h).trans (homotopyRDiagonal h).homotopyL.symm

end Homotopy

open PrismRel in
lemma whiskerRight_δ_one_Φ :
    (stdSimplex.δ (1 : Fin 2) ▷ Δ[1]) ≫ Φ.{u} 1 =
      fst _ _ ≫ stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  ext U s
  induction U using Opposite.rec with | op U => ?_
  induction U using SimplexCategory.rec with | _ d => ?_
  refine stdSimplex.ext _ _ fun t => ?_
  change φv 1 ((1 : Fin 2).succAbove (s.1 t), s.2 t) = (2 : Fin 3).succAbove ((1 : Fin 2).succAbove (s.1 t))
  rw [show s.1 t = 0 from Fin.ext (by have := (s.1 t).isLt; omega)]
  generalize s.2 t = b
  fin_cases b <;> rfl

open PrismRel in
lemma whiskerRight_δ_zero_Φ :
    (stdSimplex.δ (0 : Fin 2) ▷ Δ[1]) ≫ Φ.{u} 1 = snd _ _ ≫ stdSimplex.δ (0 : Fin 3) := by
  ext U s
  induction U using Opposite.rec with | op U => ?_
  induction U using SimplexCategory.rec with | _ d => ?_
  refine stdSimplex.ext _ _ fun t => ?_
  change φv 1 ((0 : Fin 2).succAbove (s.1 t), s.2 t) = (0 : Fin 3).succAbove (s.2 t)
  rw [show s.1 t = 0 from Fin.ext (by have := (s.1 t).isLt; omega)]
  generalize s.2 t = b
  fin_cases b <;> rfl

open PrismRel in
/-- Riou's `HomotopyL.homotopy`. -/
noncomputable def HomotopyL.homotopy {p q : Edge x₀ x₁} (h : HomotopyL p q) :
    RelativeMorphism.Homotopy p q where
  h := Φ 1 ≫ h.map
  h₀ := by rw [← Category.assoc, ι₀_Φ]; exact h.h₀₁
  h₁ := by rw [← Category.assoc, ι₁_Φ]; exact h.h₀₂
  rel := by
    simp only [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id]
    apply boundary₁.hom_ext_rightTensor
    · rw [← Category.assoc, ← comp_whiskerRight, boundary₁.ι₀_ι, ← Category.assoc,
        whiskerRight_δ_one_Φ, whiskerRight_fst_assoc, boundary₁.ι₀_desc, Category.assoc,
        Category.assoc, show stdSimplex.δ (2 : Fin 3) ≫ h.map = p.map from h.h₀₁, p.comm₀]
    · rw [← Category.assoc, ← comp_whiskerRight, boundary₁.ι₁_ι, ← Category.assoc,
        whiskerRight_δ_zero_Φ, whiskerRight_fst_assoc, boundary₁.ι₁_desc, Category.assoc,
        show stdSimplex.δ (0 : Fin 3) ≫ h.map = (Edge.id x₁).map from h.h₁₂, Edge.id_map,
        comp_const, comp_const]

/-- Riou's `Edge.compUniqueUpToHomotopy`. -/
noncomputable def compUniqueUpToHomotopy [KanComplex X]
    {p₀₁ p₀₁' : Edge x₀ x₁} {p₁₂ p₁₂' : Edge x₁ x₂} {p₀₂ p₀₂' : Edge x₀ x₂}
    (s : CompStruct p₀₁ p₁₂ p₀₂) (s' : CompStruct p₀₁' p₁₂' p₀₂')
    (h₀₁ : RelativeMorphism.Homotopy p₀₁ p₀₁') (h₁₂ : RelativeMorphism.Homotopy p₁₂ p₁₂') :
    RelativeMorphism.Homotopy p₀₂ p₀₂' :=
  (CompStruct.unique s s' (Homotopy.homotopyL h₀₁) (Homotopy.homotopyL h₁₂)).homotopy

/-- Riou's `Edge.comp`: a chosen composite. -/
noncomputable def comp [KanComplex X] (p₀₁ : Edge x₀ x₁) (p₁₂ : Edge x₁ x₂) : Edge x₀ x₂ :=
  (exists_compStruct p₀₁ p₁₂).choose

/-- Riou's `Edge.compStruct`. -/
noncomputable def compStruct [KanComplex X] (p₀₁ : Edge x₀ x₁) (p₁₂ : Edge x₁ x₂) :
    CompStruct p₀₁ p₁₂ (p₀₁.comp p₁₂) :=
  (exists_compStruct p₀₁ p₁₂).choose_spec.some

/-- Riou's `Edge.inv`. -/
noncomputable def inv [KanComplex X] (p : Edge x₀ x₁) : Edge x₁ x₀ :=
  (CompStruct.right_inverse p).choose

end Edge

lemma _root_.StableAdams.GammaSpaceHomotopyTheory.Models.Riou.boundary₁.desc_comp {Y : SSet.{u}} (x₀ x₁ : X _⦋0⦌)
    (f : X ⟶ Y) : boundary₁.desc x₀ x₁ ≫ f = boundary₁.desc (f.app _ x₀) (f.app _ x₁) := by
  apply boundary₁.hom_ext <;> simp

/-- Riou's `Subcomplex.RelativeMorphism.ofHom`
(`TopCatModelCategory/SSet/HomotopyBasic.lean`). -/
@[simps]
noncomputable def _root_.StableAdams.GammaSpaceHomotopyTheory.Models.Riou.relativeMorphismOfHom {Y : SSet.{u}} (f : X ⟶ Y) :
    RelativeMorphism (⊤ : X.Subcomplex) (⊤ : Y.Subcomplex)
      ((Subcomplex.topIso X).hom ≫ f ≫ (Subcomplex.topIso Y).inv) where
  map := f

/-- Riou's `Hom.id`. -/
noncomputable def Hom.id (x : FundamentalGroupoid X) : Hom x x :=
  (Edge.id x).homotopyClass

/-- Riou's `Hom.map`. -/
noncomputable def Hom.map {x₀ x₁ : FundamentalGroupoid X} (p : Hom x₀ x₁) {Y : SSet.{u}}
    (f : X ⟶ Y) : Hom (x₀.map f) (x₁.map f) :=
  p.postcomp (relativeMorphismOfHom f) (by
    rw [← cancel_mono (Subfunctor.ι _)]
    simp only [Category.assoc, Subcomplex.topIso_inv_ι, Category.comp_id,
      Subcomplex.topIso_hom]
    rw [← Category.assoc (Subcomplex.topIso X).inv, Subcomplex.topIso_inv_ι, Category.id_comp]
    exact boundary₁.desc_comp _ _ f)

@[simp]
lemma Hom.mapHomotopyClass {x₀ x₁ : FundamentalGroupoid X} (p : Edge x₀ x₁) {Y : SSet.{u}}
    (f : X ⟶ Y) : Hom.map p.homotopyClass f = (p.pushforward f).homotopyClass :=
  rfl

variable [KanComplex X]

/-- Riou's `Hom.comp`. -/
noncomputable def Hom.comp {x₀ x₁ x₂ : FundamentalGroupoid X} (f : Hom x₀ x₁) (g : Hom x₁ x₂) :
    Hom x₀ x₂ := by
  refine Quot.lift₂ (fun p₀₁ p₁₂ ↦ (Edge.comp p₀₁ p₁₂).homotopyClass) ?_ ?_ f g
  · rintro p₀₁ p₁₂ p₁₂' ⟨h⟩
    exact (Edge.compUniqueUpToHomotopy (p₀₁.compStruct p₁₂)
      (p₀₁.compStruct p₁₂') (.refl _) h).eq
  · rintro p₀₁ p₀₁' p₁₂ ⟨h⟩
    exact (Edge.compUniqueUpToHomotopy (p₀₁.compStruct p₁₂)
      (p₀₁'.compStruct p₁₂) h (.refl _)).eq

noncomputable instance : CategoryStruct (FundamentalGroupoid X) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

/-- Riou's `homMk`. -/
noncomputable def homMk {x₀ x₁ : FundamentalGroupoid X} (p : Edge x₀ x₁) : x₀ ⟶ x₁ :=
  p.homotopyClass

@[simp]
lemma homMk_refl (x : FundamentalGroupoid X) : homMk (Edge.id x) = 𝟙 x := rfl

lemma homMk_eq_of_homotopy {x₀ x₁ : FundamentalGroupoid X} {p q : Edge x₀ x₁}
    (h : RelativeMorphism.Homotopy p q) : homMk p = homMk q :=
  h.eq

variable {x₀ x₁ x₂ : FundamentalGroupoid X}

lemma homMk_surjective : Function.Surjective (homMk (x₀ := x₀) (x₁ := x₁)) := by
  apply Quot.mk_surjective

lemma Edge.CompStruct.fac {x₀ x₁ x₂ : FundamentalGroupoid X}
    {p₀₁ : Edge x₀ x₁} {p₁₂ : Edge x₁ x₂} {p₀₂ : Edge x₀ x₂}
    (h : CompStruct p₀₁ p₁₂ p₀₂) : homMk p₀₁ ≫ homMk p₁₂ = homMk p₀₂ :=
  homMk_eq_of_homotopy (Edge.compUniqueUpToHomotopy (Edge.compStruct p₀₁ p₁₂)
    h (.refl _) (.refl _))

noncomputable instance : Category (FundamentalGroupoid X) where
  id_comp f := by
    obtain ⟨p, rfl⟩ := homMk_surjective f
    exact (Edge.CompStruct.idComp p).fac
  comp_id f := by
    obtain ⟨p, rfl⟩ := homMk_surjective f
    exact (Edge.CompStruct.compId p).fac
  assoc {x₀ x₁ x₂ x₃} f₀₁ f₁₂ f₂₃ := by
    obtain ⟨p₀₁, rfl⟩ := homMk_surjective f₀₁
    obtain ⟨p₁₂, rfl⟩ := homMk_surjective f₁₂
    obtain ⟨p₂₃, rfl⟩ := homMk_surjective f₂₃
    exact (Edge.CompStruct.assoc (Edge.compStruct p₀₁ p₁₂)
      (Edge.compStruct p₁₂ p₂₃) (Edge.compStruct p₀₁ (p₁₂.comp p₂₃))).fac

noncomputable instance : Groupoid (FundamentalGroupoid X) :=
  Groupoid.ofIsIso (fun {x₀ x₁} f ↦ by
    obtain ⟨p, hp⟩ := homMk_surjective f
    have ⟨g, hg⟩ : ∃ g, f ≫ g = 𝟙 x₀ := by
      obtain ⟨q, ⟨hq⟩⟩ := Edge.CompStruct.right_inverse p
      exact ⟨homMk q, by rw [← hp, hq.fac, homMk_refl]⟩
    have ⟨g', hg'⟩ : ∃ g', g' ≫ f = 𝟙 x₁ := by
      obtain ⟨q, ⟨hq⟩⟩ := Edge.CompStruct.left_inverse p
      exact ⟨homMk q, by rw [← hp, hq.fac, homMk_refl]⟩
    obtain rfl : g = g' := by
      replace hg := g' ≫= hg
      replace hg' := hg' =≫ g
      rw [Category.comp_id] at hg
      rw [Category.assoc, Category.id_comp] at hg'
      rw [← hg', hg]
    exact ⟨g, hg, hg'⟩)

instance {x y : FundamentalGroupoid X} (f : x ⟶ y) : IsIso f :=
  ((Groupoid.isoEquivHom _ _).symm f).isIso_hom

end FundamentalGroupoid

open FundamentalGroupoid

variable {Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y)

/-- Riou's `SSet.KanComplex.mapFundamentalGroupoid`. -/
@[simps! -isSimp obj_pt map]
noncomputable def mapFundamentalGroupoid : FundamentalGroupoid X ⥤ FundamentalGroupoid Y where
  obj x := x.map f
  map {x₀ x₁} g := g.map f
  map_id x := by
    change Hom.map (Edge.id x).homotopyClass f = (Edge.id (x.map f)).homotopyClass
    rw [Hom.mapHomotopyClass, Edge.id_pushforward]
  map_comp {x₀ x₁ x₂} f₀₁ f₁₂ := by
    obtain ⟨p₀₁, rfl⟩ := homMk_surjective f₀₁
    obtain ⟨p₁₂, rfl⟩ := homMk_surjective f₁₂
    exact ((Edge.compStruct p₀₁ p₁₂).pushforward f).fac.symm

@[simp]
lemma mapFundamentalGroupoid_map_homMk {x₀ x₁ : FundamentalGroupoid X} (p : Edge x₀ x₁) :
    (mapFundamentalGroupoid f).map (homMk p) = homMk (p.pushforward f) := rfl

variable {Z : SSet.{u}} [KanComplex Z] (g : Y ⟶ Z)

end StableAdams.GammaSpaceHomotopyTheory.Models.Riou
