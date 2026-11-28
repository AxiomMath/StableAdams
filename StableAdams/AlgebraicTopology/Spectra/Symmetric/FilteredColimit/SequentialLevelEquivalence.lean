module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.HomotopyColimit
public import Mathlib.CategoryTheory.Functor.OfSequence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.ModelStructure
import Mathlib.CategoryTheory.Limits.Preserves.Over
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.FilteredColimitLifting
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sequential colimits of level weak equivalences

* `levelW_colimit_ι_zero_of_levelMono`: for a sequence of level monomorphisms whose maps `Y₀ ⟶ Yᵢ` are
  level weak, `Y₀ ⟶ colim Y` is level weak (levelwise: `levF n` preserves `ℕ`-colimits,
  `StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_nat` against the constant sequence).
* `seqStage`, `seqTr`, `seqRep`, `seqRepπ`: a level-monomorphic replacement `Y ⟶ X` of an arbitrary
  sequence `X`, built with the small-object factorization (`cofData`): `Y₀ = X₀`, and `Y_{n+1}` factors
  `Yₙ ⟶ Xₙ ⟶ X_{n+1}` as an `I`-cofibration followed by an `I`-injective map; `seqRepπ` is
  componentwise in `genI.rlp`.
* **`levelW_colimit_ι_zero`**: for every sequence `X : ℕ ⥤ SymmetricSpectrum` of level weak
  equivalences, the coprojection `X₀ ⟶ colim X` is level weak. (`colim Y ⟶ colim X` is `I`-injective by
  `StableAdams.FiniteCellSpectra.FilteredRLP.rlp_colimMap`.)
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- For a sequence of level monomorphisms whose maps from stage `0` are level weak, the coprojection
from stage `0` is level weak. -/
theorem levelW_colimit_ι_zero_of_levelMono (Y : ℕ ⥤ SymmetricSpectrum)
    (hm : ∀ i, levelMono (Y.map (homOfLE (Nat.le_succ i))))
    (hw : ∀ i, levelW (Y.map (homOfLE (Nat.zero_le i)))) : levelW (colimit.ι Y 0) := fun n => by
  let G : ℕ ⥤ SSet.{0} := Y ⋙ levF n
  let F : ℕ ⥤ SSet.{0} := (Functor.const ℕ).obj ((levF n).obj (Y.obj 0))
  let f : F ⟶ G :=
    { app := fun i => lev n (Y.map (homOfLE (Nat.zero_le i)))
      naturality := fun i j g => by
        change 𝟙 _ ≫ lev n (Y.map (homOfLE (Nat.zero_le j))) =
          lev n (Y.map (homOfLE (Nat.zero_le i))) ≫ lev n (Y.map g)
        rw [Category.id_comp, ← Functor.map_comp, ← Functor.map_comp]
        rfl }
  have hF : ∀ i, Mono (F.map (homOfLE (Nat.le_succ i))) := fun i => by
    change Mono (𝟙 _); infer_instance
  have hG : ∀ i, Mono (G.map (homOfLE (Nat.le_succ i))) := fun i => hm i n
  have hc := StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_nat hF hG f (fun i => hw i n)
  -- the constant colimit
  let e := colimit.isoColimitCocone ⟨_, isColimitConstCocone ℕ ((levF n).obj (Y.obj 0))⟩
  have he : colimit.ι F 0 ≫ e.hom = 𝟙 _ := colimit.isoColimitCocone_ι_hom _ 0
  have : IsIso (colimit.ι F 0) := by
    have : IsIso (colimit.ι F 0 ≫ e.hom) := by rw [he]; exact IsIso.id (F.obj 0)
    exact IsIso.of_isIso_comp_right _ e.hom
  have h1 : colimit.ι G 0 = colimit.ι F 0 ≫ colimMap f := by
    rw [ι_colimMap]
    change colimit.ι G 0 = lev n (Y.map (homOfLE (Nat.zero_le 0))) ≫ colimit.ι G 0
    rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from rfl, CategoryTheory.Functor.map_id]
    change colimit.ι G 0 = (levF n).map (𝟙 _) ≫ colimit.ι G 0
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have hι : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (colimit.ι G 0) := by
    rw [h1]; exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp hc
  have h2 : lev n (colimit.ι Y 0) = colimit.ι G 0 ≫ (preservesColimitIso (levF n) Y).inv := by
    rw [ι_preservesColimitIso_inv]
  rw [h2]
  exact hι.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

variable (X : ℕ ⥤ SymmetricSpectrum)

/-- The stages `(Yₙ, Yₙ ⟶ Xₙ)` of the level-monomorphic replacement. -/
def seqStage : (n : ℕ) → Σ Y : SymmetricSpectrum, (Y ⟶ X.obj n)
  | 0 => ⟨X.obj 0, 𝟙 _⟩
  | n + 1 => ⟨cofData.Z.obj (CategoryTheory.Arrow.mk ((seqStage n).2 ≫ X.map (homOfLE (Nat.le_succ n)))),
      cofData.p.app (CategoryTheory.Arrow.mk ((seqStage n).2 ≫ X.map (homOfLE (Nat.le_succ n))))⟩

/-- The transitions `Yₙ ⟶ Y_{n+1}`. -/
def seqTr (n : ℕ) : (seqStage X n).1 ⟶ (seqStage X (n + 1)).1 :=
  cofData.i.app (CategoryTheory.Arrow.mk ((seqStage X n).2 ≫ X.map (homOfLE (Nat.le_succ n))))

lemma seqTr_fac (n : ℕ) :
    seqTr X n ≫ (seqStage X (n + 1)).2 = (seqStage X n).2 ≫ X.map (homOfLE (Nat.le_succ n)) :=
  cofData.fac_app

/-- The replacement sequence. -/
abbrev seqRep : ℕ ⥤ SymmetricSpectrum := Functor.ofSequence (seqTr X)

/-- The comparison `Y ⟶ X`. -/
def seqRepπ : seqRep X ⟶ X :=
  NatTrans.ofSequence (fun n => (seqStage X n).2) (fun n => by
    erw [Functor.ofSequence_map_homOfLE_succ]
    exact seqTr_fac X n)

lemma seqRepπ_app (n : ℕ) : (seqRepπ X).app n = (seqStage X n).2 := rfl

theorem seqRepπ_rlp (n : ℕ) : genI.rlp ((seqRepπ X).app n) := by
  rw [seqRepπ_app]
  cases n with
  | zero => exact MorphismProperty.rlp_of_isIso _ (𝟙 _)
  | succ n => exact cofData.hp _

theorem seqTr_levelMono (n : ℕ) : levelMono (seqTr X n) :=
  genI_cof_levelMono _ (cofData.hi _)

lemma seqRepπ_levelW (n : ℕ) : levelW ((seqRepπ X).app n) :=
  ((levelF_levelW_iff _).2 ((rlp_genI_iff _).1 (seqRepπ_rlp X n))).2

theorem seqTr_levelW (hX : ∀ n, levelW (X.map (homOfLE (Nat.le_succ n)))) (n : ℕ) :
    levelW (seqTr X n) := by
  refine levelW_of_comp_left (seqRepπ_levelW X (n + 1)) ?_
  change levelW (seqTr X n ≫ (seqStage X (n + 1)).2)
  rw [seqTr_fac]
  exact levelW_comp (seqRepπ_levelW X n) (hX n)

/-- **`X₀ ⟶ colim X` is level weak for every sequence `X` of level weak equivalences.** -/
theorem levelW_colimit_ι_zero (hX : ∀ n, levelW (X.map (homOfLE (Nat.le_succ n)))) :
    levelW (colimit.ι X 0) := by
  have hY : levelW (colimit.ι (seqRep X) 0) := by
    refine levelW_colimit_ι_zero_of_levelMono (seqRep X) (fun i => ?_) (fun i => ?_)
    · erw [Functor.ofSequence_map_homOfLE_succ]; exact seqTr_levelMono X i
    · exact nat_functor_map_mem (seqRep X) (fun f => levelW f) (fun Y => levelW_iso (Iso.refl Y))
        (fun _ _ hf hg => levelW_comp hf hg)
        (fun k => by erw [Functor.ofSequence_map_homOfLE_succ]; exact seqTr_levelW X hX k)
        0 i (Nat.zero_le i)
  have hπ : levelW (colimMap (seqRepπ X)) :=
    ((levelF_levelW_iff _).2 ((rlp_genI_iff _).1
      (StableAdams.FiniteCellSpectra.FilteredRLP.rlp_colimMap (seqRepπ X) (seqRepπ_rlp X)))).2
  have e : colimit.ι (seqRep X) 0 ≫ colimMap (seqRepπ X) = colimit.ι X 0 := by
    rw [ι_colimMap, seqRepπ_app]
    exact Category.id_comp _
  rw [← e]
  exact levelW_comp hY hπ

end

end StableAdams.ConnectiveComplexKTheory.SymStab
