module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Diagram
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The levels of `Q E` are Kan complexes

A sequential colimit of Kan complexes is a Kan complex: horns are finite simplicial sets, hence
finitely presentable, so a horn in the colimit factors through a stage, where it is filled.
Since singular complexes are Kan (`singularComplex_kanComplex`), every level
`Q Eₙ = colim_i Sing Ωⁱ |E_{n+i}|` is Kan.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

instance horn_finite (n : ℕ) (i : Fin (n + 1)) : (Λ[n, i] : SSet.{u}).Finite := inferInstance

instance coyoneda_horn_preservesColimitsOfShape_nat (n : ℕ) (i : Fin (n + 1)) :
    PreservesColimitsOfShape ℕ (coyoneda.obj (op (Λ[n, i] : SSet.{u}))) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op (Λ[n, i] : SSet.{u}))) :=
    preservesFilteredColimitsOfSize_shrink _
  infer_instance

open SSet.modelCategoryQuillen in
/-- A sequential colimit of Kan complexes is a Kan complex. -/
theorem kanComplex_of_isColimit {G : ℕ ⥤ SSet.{u}} (hG : ∀ i, SSet.KanComplex (G.obj i))
    {c : Cocone G} (hc : IsColimit c) : SSet.KanComplex c.pt := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ ↦ ?_⟩
  have hc' := isColimitOfPreserves (coyoneda.obj (op (Λ[n + 1, i] : SSet.{u}))) hc
  obtain ⟨j, τ, hτ⟩ := Types.jointly_surjective_of_isColimit hc' t
  have : SSet.KanComplex (G.obj j) := hG j
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.hornFilling (S := G.obj j) τ
  refine ⟨⟨{ l := φ ≫ c.ι.app j, fac_left := ?_, fac_right := by subsingleton }⟩⟩
  rw [← Category.assoc, ← hφ]
  exact hτ

namespace Spectrum

variable (E : Spectrum.{u})

instance kanComplex_qTerm (n i : ℕ) : SSet.KanComplex (PtSSet.toSSet.obj (E.qTerm n i)) :=
  singularComplex_kanComplex _

/-- Every level `Q Eₙ` is a Kan complex. -/
theorem kanComplex_qLevel (n : ℕ) : SSet.KanComplex (PtSSet.toSSet.obj (E.qLevel n)) :=
  kanComplex_of_isColimit (G := E.qDiagram n ⋙ PtSSet.toSSet) (fun i => E.kanComplex_qTerm n i)
    (isColimitOfPreserves PtSSet.toSSet (colimit.isColimit (E.qDiagram n)))

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
