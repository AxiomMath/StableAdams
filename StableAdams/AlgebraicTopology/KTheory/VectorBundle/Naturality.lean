module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of locally-constant-rank classes

For continuous maps of compact spaces:

* `vpull_id`, `vpull_comp`: pullback is functorial; `kpullS φ : KZeroS X →+ KZeroS Y` its group completion;
* `tpull φ : TCls X → TCls Y` (precomposition of maps to the telescope);
* **`telCmpKS_natural`**: `telCmpKS (kpullS φ x) = tpull φ (telCmpKS x)`, the comparison `KZeroS ≃ [-, T]` is natural;
  **`rankKS_natural`**: the virtual rank pulls back pointwise;
* `rankLocus f n`: the locus where a map `f : X → MS` has rank `n`; it is clopen
  (`isClopen_rankLocus`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Set Function Topology Bundle

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  [TopologicalSpace Z] [CompactSpace Z]

/-! ### Functoriality -/

theorem vpull_id (v : VectS X) : vpull (ContinuousMap.id X) v = v := by
  induction v using Quotient.inductionOn with | h f => ?_
  rfl

theorem vpull_comp (φ : C(Y, X)) (ψ : C(Z, Y)) (v : VectS X) : vpull (φ.comp ψ) v = vpull ψ (vpull φ v) := by
  induction v using Quotient.inductionOn with | h f => ?_
  rfl

/-- **Pullback of virtual classes.** -/
def kpullS (φ : C(Y, X)) : KZeroS X →+ KZeroS Y :=
  Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := VectS Y)).comp (vpull φ))

theorem kpullS_of (φ : C(Y, X)) (v : VectS X) :
    kpullS φ (Algebra.GrothendieckAddGroup.of v) = Algebra.GrothendieckAddGroup.of (vpull φ v) := by
  have h := congrArg (fun F : VectS X →+ KZeroS Y => F v)
    (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
      ((Algebra.GrothendieckAddGroup.of (M := VectS Y)).comp (vpull φ)))
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  exact h

/-- Pullback of homotopy classes of maps to the telescope. -/
def tpull (φ : C(Y, X)) : TCls X → TCls Y :=
  Quotient.map (fun F : C(X, Tel) => F.comp φ) fun _ _ h => h.comp (ContinuousMap.Homotopic.refl φ)

theorem telClassS_pull (φ : C(Y, X)) (k : ℕ) (v : VectS X) : telClassS k (vpull φ v) = tpull φ (telClassS k v) := by
  induction v using Quotient.inductionOn with | h f => ?_
  rfl

/-- **The comparison with the telescope is natural in the compact base.** -/
theorem telCmpKS_natural (φ : C(Y, X)) (x : KZeroS X) : telCmpKS (kpullS φ x) = tpull φ (telCmpKS x) := by
  induction x using AddLocalization.ind with | H y => ?_
  obtain ⟨a, b⟩ := y
  rw [telCmpKS_mk]
  have hb := cplS_spec b.1
  have e : kpullS φ (AddLocalization.mk a b) =
      AddLocalization.mk (vpull φ (a + cplWS b.1)) ⟨cplKS b.1 • vlineS, AddSubmonoid.mem_top _⟩ := by
    rw [mkKS_eq, map_sub, kpullS_of, kpullS_of, mkKS_eq]
    change _ = Algebra.GrothendieckAddGroup.of (vpull φ (a + cplWS b.1)) -
      Algebra.GrothendieckAddGroup.of (cplKS b.1 • vlineS)
    rw [← vpull_line φ, ← map_nsmul, ← hb, map_add, map_add, map_add, map_add]
    abel
  rw [e, telCmpKS_mk_lines, telClassS_pull]

theorem rankS_pull (φ : C(Y, X)) (v : VectS X) (y : Y) : rankS (vpull φ v) y = rankS v (φ y) := by
  induction v using Quotient.inductionOn with | h f => ?_
  rfl

/-- **The virtual rank pulls back pointwise.** -/
theorem rankKS_natural (φ : C(Y, X)) (x : KZeroS X) (y : Y) : rankKS (kpullS φ x) y = rankKS x (φ y) := by
  induction x using AddLocalization.ind with | H p => ?_
  obtain ⟨a, b⟩ := p
  rw [mkKS_eq, map_sub, kpullS_of, kpullS_of, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, rankKS_of, rankKS_of,
    rankKS_of, rankKS_of, rankS_pull, rankS_pull]

/-! ### The rank pieces -/

/-- The clopen locus where a map to `MS` has rank `n`. -/
def rankLocus (f : C(X, MS)) (n : ℕ) : Set X := {x | (f x).1 = n}

theorem isClopen_rankLocus (f : C(X, MS)) (n : ℕ) : IsClopen (rankLocus f n) :=
  ⟨(isClosed_discrete {n}).preimage (continuous_rankMS f), (isOpen_discrete {n}).preimage (continuous_rankMS f)⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
