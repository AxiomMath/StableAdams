module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.ModelStructure
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Computing relative matching maps in degenerate cases

Two computations of the relative matching map `μ_x(f) : F_x → G_x ×_{M_x G} M_x F`:

* when the matching index `∂(x↓R⁻)` is empty, `μ_x(f)` is `f_x` up to isomorphism;
* when the matching index has an initial object `b₀ : x → t` and `G_x`, `G_t` are terminal,
  `μ_x(f)` is `F(b₀) : F_x → F_t` up to isomorphism.

Consequently Reedy fibrancy of a diagram can be read off as Kan objects and Kan maps.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace KanLim

universe u

open Reedy StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small
  Reedy.hasPullbacks_of_small

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] {r : ReedyStructure W₁ W₂ ℕ}

lemma isIso_of_isTerminal {A B : SSet.{u}} (hA : IsTerminal A) (hB : IsTerminal B) (g : A ⟶ B) :
    IsIso g :=
  ⟨⟨hA.from _, hA.hom_ext _ _, hB.hom_ext _ _⟩⟩

lemma J_rlp_comp_iso_iff {A B B' : SSet.{u}} (g : A ⟶ B) (e : B ⟶ B') [IsIso e] :
    J.rlp (g ≫ e) ↔ J.rlp g := by
  constructor
  · intro h
    have : g = (g ≫ e) ≫ inv e := by simp
    rw [this]
    exact J.rlp.comp_mem _ _ h (MorphismProperty.rlp_of_isIso _ _)
  · intro h
    exact J.rlp.comp_mem _ _ h (MorphismProperty.rlp_of_isIso _ _)

/-- Matching objects over an empty matching index are terminal. -/
noncomputable def isTerminalMatchF {x : R} [IsEmpty (MatchObj W₁ x)] (F : R ⥤ SSet.{u}) :
    IsTerminal (matchF r F x) :=
  IsTerminal.ofUniqueHom
    (fun Y => limit.lift _
      { pt := Y
        π := { app := fun a => isEmptyElim a, naturality := fun a => isEmptyElim a } })
    (fun _ _ => matching_hom_ext r _ le_rfl fun a => isEmptyElim a)

lemma J_rlp_relMatch_iff_of_isEmpty {x : R} [IsEmpty (MatchObj W₁ x)] {F G : R ⥤ SSet.{u}}
    (f : F ⟶ G) : J.rlp (relMatch r f x) ↔ J.rlp (f.app x) := by
  have : IsIso (matchFMap r f x) := isIso_of_isTerminal (isTerminalMatchF F) (isTerminalMatchF G) _
  rw [← J_rlp_comp_iso_iff (relMatch r f x) (pullback.fst _ _), relMatch_fst]

lemma J_rlp_relMatch_iff_of_isInitial {x : R} (b₀ : MatchObj W₁ x) (hb₀ : IsInitial b₀)
    {F G : R ⥤ SSet.{u}} (f : F ⟶ G) (hGx : IsTerminal (G.obj x))
    (hGt : IsTerminal (G.obj b₀.tgt)) : J.rlp (relMatch r f x) ↔ J.rlp (F.map b₀.hom) := by
  have hπG : IsIso (matchπ r (restr r G (r.deg x)) le_rfl b₀) :=
    isIso_π_of_isInitial hb₀ _
  have hπF : IsIso (matchπ r (restr r F (r.deg x)) le_rfl b₀) :=
    isIso_π_of_isInitial hb₀ _
  have hMG : IsTerminal (matchF r G x) :=
    IsTerminal.ofIso hGt (asIso (matchπ r (restr r G (r.deg x)) le_rfl b₀)).symm
  have : IsIso (matchMap r G x) := isIso_of_isTerminal hGx hMG _
  rw [← J_rlp_comp_iso_iff (relMatch r f x)
    (pullback.snd _ _ ≫ matchπ r (restr r F (r.deg x)) le_rfl b₀), ← Category.assoc,
    relMatch_snd, matchMap_matchπ]

/-- The value at `x` of a terminal Reedy diagram is terminal. -/
noncomputable def isTerminalObjTerminal (r : ReedyStructure W₁ W₂ ℕ) (x : R) :
    IsTerminal ((⊤_ ReedyDiagram r SSet.{u}).obj x) :=
  IsTerminal.isTerminalObj ((evaluation R SSet.{u}).obj x) (⊤_ ReedyDiagram r SSet.{u})
    (terminalIsTerminal : IsTerminal (⊤_ ReedyDiagram r SSet.{u}))

/-- Reedy fibrancy of a diagram: every relative matching map to the terminal diagram is a Kan
fibration. -/
lemma isFibrant_reedy_iff (F : R ⥤ SSet.{u}) :
    IsFibrant (C := ReedyDiagram r SSet.{u}) F ↔
      ∀ x : R, J.rlp (relMatch r (terminal.from (C := ReedyDiagram r SSet.{u}) F) x) := by
  exact reedySSet_fibration_iff r (terminal.from (C := ReedyDiagram r SSet.{u}) F)

/-- A simplicial set is Kan iff its map to some terminal object is a Kan fibration. -/
lemma kanComplex_iff_of_isTerminal {S T : SSet.{u}} (p : S ⟶ T) (hT : IsTerminal T) :
    SSet.KanComplex S ↔ J.rlp p := by
  rw [SSet.KanComplex, isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff]
  have : terminal.from S = p ≫ terminal.from T := terminalIsTerminal.hom_ext _ _
  rw [this]
  have : IsIso (terminal.from T) := isIso_of_isTerminal hT terminalIsTerminal _
  exact J_rlp_comp_iso_iff _ _

end KanLim

end StableAdams.SectionedFibrationClassification
