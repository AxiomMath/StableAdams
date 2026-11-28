module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.LocallyConstantRank
import StableAdams.Topology.VectorBundle.Classification.Complement
import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Componentwise structure of the classes of locally constant rank

* `vpull φ : VectS X →+ VectS Y`: pullback along a continuous map of compact spaces, preserving the trivial line;
* `continuous_dite_clopen`, `glueM`, `glueS`: maps and homotopies glue along a clopen subset;
  **`eq_of_pull_eq`**: for every clopen `U ⊆ X`, a class in `VectS X` is determined by its
  restrictions to `U` and `Uᶜ`;
* `subsingleton_vectS`: over the empty space there is at most one class;
* `toS : VectC X →+ VectS X`, the fixed-rank classes as classes of locally constant rank, with
  `toS_vline`, and `mk_eq_toS` for maps of a single rank;
* **`exists_complementS`**: every class of locally constant rank has a complement, `v + w = K • [ℂ]`, by
  induction over the finitely many ranks (each rank piece is clopen and compact; `exists_complement` on the
  piece; gluing).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Set Function Topology
open scoped unitInterval

attribute [local instance] Classical.propDecidable

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-! ### Pullback -/

/-- **Pullback of classes along a continuous map.** -/
def vpull {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (φ : C(Y, X)) : VectS X →+ VectS Y where
  toFun := Quotient.map (fun f : C(X, MS) => f.comp φ) fun _ _ h => h.comp (ContinuousMap.Homotopic.refl φ)
  map_zero' := rfl
  map_add' u v := by
    induction u using Quotient.inductionOn with | h f => ?_
    induction v using Quotient.inductionOn with | h g => ?_
    rfl

theorem vpull_mk {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (φ : C(Y, X)) (f : C(X, MS)) :
    vpull φ (⟦f⟧ : VectS X) = ⟦f.comp φ⟧ := rfl

theorem vpull_line {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (φ : C(Y, X)) :
    vpull φ (vlineS : VectS X) = vlineS := rfl

/-! ### Gluing along a clopen subset -/

theorem continuous_dite_clopen {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (V : Set Z) (hV : IsClopen V)
    {F : Z → W} (ha : Continuous fun z : V => F z) (hb : Continuous fun z : (Vᶜ : Set Z) => F z) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ V
  · exact (continuousOn_iff_continuous_domRestrict.2 ha).continuousAt (hV.isOpen.mem_nhds hz)
  · exact (continuousOn_iff_continuous_domRestrict.2 hb).continuousAt (hV.isClosed.isOpen_compl.mem_nhds hz)

variable (U : Set X) (hU : IsClopen U)

theorem compact_clopen_left (hU : IsClopen U) : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact

/-- The inclusion of a subset. -/
def inclS (V : Set X) : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Gluing two maps along a clopen subset. -/
def glueM (hU : IsClopen U) (a : C(U, MS)) (b : C((Uᶜ : Set X), MS)) : C(X, MS) :=
  ⟨fun x => if h : x ∈ U then a ⟨x, h⟩ else b ⟨x, h⟩,
    continuous_dite_clopen U hU (a.continuous.congr fun z => by rw [dite_eq_left z.2])
      (b.continuous.congr fun z => by rw [dite_eq_right (show (z : X) ∉ U from z.2)])⟩

theorem glueM_left (a : C(U, MS)) (b : C((Uᶜ : Set X), MS)) : (glueM U hU a b).comp (inclS U) = a :=
  ContinuousMap.ext fun z => dite_eq_left z.2

theorem glueM_right (a : C(U, MS)) (b : C((Uᶜ : Set X), MS)) : (glueM U hU a b).comp (inclS Uᶜ) = b :=
  ContinuousMap.ext fun z => dite_eq_right (show (z : X) ∉ U from z.2)

/-- Gluing homotopies along a clopen subset. -/
def glueH (hU : IsClopen U) {f f' : C(X, MS)} (A : (f.comp (inclS U)).Homotopy (f'.comp (inclS U)))
    (B : (f.comp (inclS Uᶜ)).Homotopy (f'.comp (inclS Uᶜ))) : f.Homotopy f' where
  toFun p := if h : p.2 ∈ U then A (p.1, ⟨p.2, h⟩) else B (p.1, ⟨p.2, h⟩)
  continuous_toFun := by
    have hV : IsClopen {p : I × X | p.2 ∈ U} := hU.preimage continuous_snd
    refine continuous_dite_clopen _ hV ?_ ?_
    · exact (A.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))).congr fun z => by
          rw [dite_eq_left (show (z.1 : I × X).2 ∈ U from z.2)]; rfl
    · exact (B.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))).congr fun z => by
          rw [dite_eq_right (show (z.1 : I × X).2 ∉ U from z.2)]; rfl
  map_zero_left x := by
    by_cases h : x ∈ U
    · change (if h : x ∈ U then A (0, ⟨x, h⟩) else B (0, ⟨x, h⟩)) = f x
      rw [dite_eq_left h, A.apply_zero]; rfl
    · change (if h : x ∈ U then A (0, ⟨x, h⟩) else B (0, ⟨x, h⟩)) = f x
      rw [dite_eq_right h, B.apply_zero]; rfl
  map_one_left x := by
    by_cases h : x ∈ U
    · change (if h : x ∈ U then A (1, ⟨x, h⟩) else B (1, ⟨x, h⟩)) = f' x
      rw [dite_eq_left h, A.apply_one]; rfl
    · change (if h : x ∈ U then A (1, ⟨x, h⟩) else B (1, ⟨x, h⟩)) = f' x
      rw [dite_eq_right h, B.apply_one]; rfl

theorem glueM_homotopic {a a' : C(U, MS)} {b b' : C((Uᶜ : Set X), MS)} (ha : a.Homotopic a') (hb : b.Homotopic b') :
    (glueM U hU a b).Homotopic (glueM U hU a' b') := by
  obtain ⟨A⟩ := ha
  obtain ⟨B⟩ := hb
  refine ⟨glueH U hU ?_ ?_⟩
  · rw [glueM_left, glueM_left]; exact A
  · rw [glueM_right, glueM_right]; exact B

/-- Gluing classes along a clopen subset. -/
def glueS : VectS U → VectS (Uᶜ : Set X) → VectS X :=
  haveI := compact_clopen_left U hU
  haveI := compact_clopen_left Uᶜ hU.compl
  Quotient.map₂ (glueM U hU) fun _ _ ha _ _ hb => glueM_homotopic U hU ha hb

theorem pull_glueS_left (a : VectS U) (b : VectS (Uᶜ : Set X)) :
    haveI := compact_clopen_left U hU
    vpull (inclS U) (glueS U hU a b) = a := by
  induction a using Quotient.inductionOn with | h a => ?_
  induction b using Quotient.inductionOn with | h b => ?_
  exact congrArg _ (glueM_left U hU a b)

theorem pull_glueS_right (a : VectS U) (b : VectS (Uᶜ : Set X)) :
    haveI := compact_clopen_left Uᶜ hU.compl
    vpull (inclS Uᶜ) (glueS U hU a b) = b := by
  induction a using Quotient.inductionOn with | h a => ?_
  induction b using Quotient.inductionOn with | h b => ?_
  exact congrArg _ (glueM_right U hU a b)

/-- **Classes are determined by their restrictions to the two pieces of a clopen decomposition.** -/
theorem eq_of_pull_eq {v v' : VectS X}
    (h₁ : haveI := compact_clopen_left U hU; vpull (inclS U) v = vpull (inclS U) v')
    (h₂ : haveI := compact_clopen_left Uᶜ hU.compl; vpull (inclS Uᶜ) v = vpull (inclS Uᶜ) v') : v = v' := by
  induction v using Quotient.inductionOn with | h f => ?_
  induction v' using Quotient.inductionOn with | h f' => ?_
  obtain ⟨A⟩ := Quotient.exact h₁
  obtain ⟨B⟩ := Quotient.exact h₂
  exact Quotient.sound ⟨glueH U hU A B⟩

/-! ### The empty space -/

theorem subsingleton_vectS [IsEmpty X] : Subsingleton (VectS X) :=
  ⟨fun u v => by
    induction u using Quotient.inductionOn with | h f => ?_
    induction v using Quotient.inductionOn with | h g => ?_
    exact congrArg _ (ContinuousMap.ext fun x => isEmptyElim x)⟩

/-! ### Fixed-rank classes -/

/-- A rank-`n` family as a map to `MS`. -/
def sigCS {n : ℕ} (f : C(X, Ginf n)) : C(X, MS) := ⟨fun x => ⟨n, f x⟩, continuous_sigmaMk.comp f.continuous⟩

/-- **The fixed-rank classes as classes of locally constant rank.** -/
def toS : VectC X →+ VectS X where
  toFun v := Quotient.map (sigCS (n := v.1)) (fun _ _ h => ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨Sigma.mk v.1, continuous_sigmaMk⟩ : C(Ginf v.1, MS))) h) v.2
  map_zero' := rfl
  map_add' u v := by
    obtain ⟨n, q⟩ := u
    obtain ⟨m, r⟩ := v
    induction q using Quotient.inductionOn with | h f => ?_
    induction r using Quotient.inductionOn with | h g => ?_
    rfl

theorem toS_mk {n : ℕ} (f : C(X, Ginf n)) : toS (⟨n, ⟦f⟧⟩ : VectC X) = ⟦sigCS f⟧ := rfl

theorem toS_vline : toS (vline : VectC X) = vlineS := rfl

/-- The single-rank part of a map of constant rank. -/
def rankAll (f : C(X, MS)) (n : ℕ) (h : ∀ x, (f x).1 = n) : C(X, Ginf n) :=
  ⟨fun x => cast (congrArg Ginf (h x)) (f x).2, by
    refine (Topology.IsOpenEmbedding.sigmaMk : IsOpenEmbedding (Sigma.mk n : Ginf n → MS)).isEmbedding.continuous_iff.2 ?_
    exact f.continuous.congr fun x => ginfSigma_eq_cast (f x) (h x)⟩

theorem mk_eq_toS (f : C(X, MS)) (n : ℕ) (h : ∀ x, (f x).1 = n) :
    (⟦f⟧ : VectS X) = toS ⟨n, ⟦rankAll f n h⟧⟩ :=
  congrArg _ (ContinuousMap.ext fun x => ginfSigma_eq_cast (f x) (h x))

/-! ### Complements -/

/-- **Every class of locally constant rank has a complement** (over a compact space whose ranks lie in `s`). -/
theorem exists_complementS (s : Finset ℕ) : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(Y, MS)),
    (∀ y, (f y).1 ∈ s) → ∃ (K : ℕ) (w : VectS Y), ⟦f⟧ + w = K • vlineS := by
  induction s using Finset.induction_on with
  | empty =>
    intro Y _ _ f hf
    have : IsEmpty Y := ⟨fun y => by simpa using hf y⟩
    have := subsingleton_vectS (X := Y)
    exact ⟨0, 0, Subsingleton.elim _ _⟩
  | insert n s hn ih =>
    intro Y _ _ f hf
    let U : Set Y := {y | (f y).1 = n}
    have hU : IsClopen U := ⟨(isClosed_discrete {n}).preimage (continuous_rankMS f),
      (isOpen_discrete {n}).preimage (continuous_rankMS f)⟩
    have := compact_clopen_left U hU
    have := compact_clopen_left Uᶜ hU.compl
    let fU : C(U, MS) := f.comp (inclS U)
    have hfU : (⟦fU⟧ : VectS U) = toS ⟨n, ⟦rankAll fU n fun z => z.2⟧⟩ := mk_eq_toS fU n fun z => z.2
    obtain ⟨KA, wA, hA⟩ := exists_complement (⟨n, ⟦rankAll fU n fun z => z.2⟧⟩ : VectC U)
    have hA' : (⟦fU⟧ : VectS U) + toS wA = KA • vlineS := by
      rw [hfU, ← map_add, hA, map_nsmul, toS_vline]
    let fB : C((Uᶜ : Set Y), MS) := f.comp (inclS Uᶜ)
    have hfB : ∀ z, (fB z).1 ∈ s := fun z => by
      have h1 := hf z.1
      rw [Finset.mem_insert] at h1
      exact h1.resolve_left z.2
    obtain ⟨KB, wB, hB⟩ := ih fB hfB
    refine ⟨KA + KB, glueS U hU (toS wA + KB • vlineS) (wB + KA • vlineS), ?_⟩
    refine eq_of_pull_eq U hU ?_ ?_
    · rw [map_add, map_nsmul, vpull_line, pull_glueS_left, vpull_mk, ← add_assoc, hA', add_nsmul]
    · rw [map_add, map_nsmul, vpull_line, pull_glueS_right, vpull_mk, ← add_assoc, hB, add_nsmul, add_comm]

/-- Every class has a complement. -/
theorem exists_complementS' (v : VectS X) : ∃ (K : ℕ) (w : VectS X), v + w = K • vlineS := by
  induction v using Quotient.inductionOn with | h f => ?_
  have hfin : (Set.range fun x => (f x).1).Finite :=
    (isCompact_range (continuous_rankMS f)).finite_of_discrete
  exact exists_complementS hfin.toFinset f fun x => hfin.mem_toFinset.2 ⟨x, rfl⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
