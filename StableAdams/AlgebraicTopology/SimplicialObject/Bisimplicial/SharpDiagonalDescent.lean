module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.BoundaryAttachingSquare
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanGluing
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SequentialUnion
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.AttachingSquares
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanBaseComparison
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharp diagonal descent

Let `p : E ⟶ Y` be a map of bisimplicial sets
(`BisSet = Δᵒᵖ ⥤ SSet`, outer index first, rows `E_j`) with every row map `p_j` sharp
(`StrictSequentialSpectrumModel.IsSharp`) and every outer operator square homotopy cartesian (`MappingComplexComponents.OuterHC`). Then
`diag p` is sharp, and every actual chart square
`E_j × Δ[j] → diag E` over `Y_j × Δ[j] → diag Y` (the chart `HammockTwoSidedGrothendieck.SkelDiag.comp`,
`(x, β) ↦ E(β) x`) is homotopy cartesian. The same holds for the canonical coend charts
`E_j × Δ[j] → F_∞ E` (`MappingComplexComponents.chartInf`) and the coend map `F_∞ p`, identified with the diagonal
charts and `diag p` by the diagonal isomorphism `HammockTwoSidedGrothendieck.SkelDiag.skelFInfIso`
(`chartInf_toDiag`, `skelFInfMap_toDiag`).

Proof: induction over the skeletal filtration `F_n` maintaining sharpness of `F_n p`
and homotopy-cartesianness of all charts of degree `≤ n` (`inv_zero`, `inv_succ`): the latching
map `L_N p` is sharp with homotopy-cartesian latching square (`latch_sharp_hc`); `P_N p` is sharp
(`Pp_sharp`); both attaching squares are homotopy cartesian (`attach_hc`, `incl_hc`); sharp
mono-span gluing on the actual skeletal pushout (`SkeletalCoendPresentation.SkelPush.skelPushout`) gives sharpness of
`F_N p`, the transition square and the new chart square; sharp sequential gluing
(`HammockTwoSidedGrothendieck.Seq.simplicial_sharp_sequential_unions`) passes to `F_∞`, and the diagonal isomorphism
to `diag`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MorphismProperty
  HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
  StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelFilt StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelPush
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

attribute [local instance] KanQuillen.modelCategory

variable {E Y : BisSet.{u}} (p : E ⟶ Y)

lemma chart_skelMap (n j : ℕ) (hj : j ≤ n) :
    chart E n j hj ≫ skelMap E n = chart E (n + 1) j (hj.trans (Nat.le_succ n)) :=
  ι_skelMap E n ⟨⦋j⦌, hj⟩

lemma chart_skelToInf (j : ℕ) : chart E j j le_rfl ≫ skelToInf E j = chartInf E j :=
  ι_skelToInf E j ⟨⦋j⦌, le_rfl⟩

/-- **Base case**: `F_0 p` is sharp and the degree-zero chart square is homotopy cartesian. -/
theorem inv_zero (hp : ∀ q, IsSharp (p.app q)) : IsSharp (Fp p 0) ∧ ChartHC p 0 := by
  have := chart_zero_isIso E
  have := chart_zero_isIso Y
  have hs : IsSharp (Fp p 0) := by
    refine isSharp_of_iso (IsSharp.whiskerRight (hp (op ⦋0⦌)) Δ[0])
      (inv (chart E 0 0 le_rfl)) (inv (chart Y 0 0 le_rfl)) ?_
    rw [IsIso.inv_comp_eq, ← Category.assoc, chart_Fp, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨hs, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact isHomotopyCartesian_of_isPullback_of_isSharp
    (IsPullback.of_horiz_isIso ⟨chart_Fp p 0 0 hj⟩) hs

/-- **Inductive step** `n → n + 1`, with the transition square. -/
theorem inv_succ (hp : ∀ q, IsSharp (p.app q))
    (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) (n : ℕ)
    (hF : IsSharp (Fp p n)) (hch : ChartHC p n) :
    (IsSharp (Fp p (n + 1)) ∧ ChartHC p (n + 1)) ∧
      IsHomotopyCartesian sSetFact (skelMap Y n) (Fp p (n + 1)) (Fp p n) (skelMap E n)
        (skelMap_Fp p n).symm := by
  obtain ⟨hL, hLc⟩ := latch_sharp_hc (n + 1) p hp hsq
  have hP := Pp_sharp p hp hL hLc
  have hA := attach_hc p hp hsq hF hch hLc
  have hI := incl_hc p hp hLc
  obtain ⟨hq, hV₁, hV₂, -⟩ := HammockTwoSidedGrothendieck.simplicial_sharp_mono_span_gluing (skelPushout E n)
    (skelPushout Y n) (skelMap_Fp p n) (chart_Fp p (n + 1) (n + 1) le_rfl) (attach_Fp p n).symm
    (Pp_ι p (n + 1)) hA hI hP hF (IsSharp.whiskerRight (hp _) _)
  refine ⟨⟨hq, fun j hj => ?_⟩, hV₁⟩
  rcases Nat.lt_or_ge j (n + 1) with hlt | hge
  · have hjn : j ≤ n := by omega
    have h := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _ (hch j hjn) hV₁
    exact HammockTwoSidedGrothendieck.Seq.hc_congr (chart_skelMap n j hjn) (chart_skelMap n j hjn) h
  · obtain rfl : j = n + 1 := le_antisymm hj hge
    exact hV₂

/-- **The invariant at every level.** -/
theorem inv_all (hp : ∀ q, IsSharp (p.app q))
    (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) :
    ∀ n, IsSharp (Fp p n) ∧ ChartHC p n := by
  intro n
  induction n with
  | zero => exact inv_zero p hp
  | succ n ih => exact (inv_succ p hp hsq n ih.1 ih.2).1

/-- **Sharp sequential gluing to `F_∞`.** -/
theorem infty_sharp_hc (hp : ∀ q, IsSharp (p.app q))
    (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) :
    IsSharp (skelFInfMap E p) ∧ ∀ n, IsHomotopyCartesian sSetFact (skelToInf Y n)
      (skelFInfMap E p) (Fp p n) (skelToInf E n) (skelToInf_Fp p n).symm := by
  have hall := inv_all p hp hsq
  have hX : ∀ n, Mono ((skelSeq E).map (homOfLE (Nat.le_succ n))) := fun n => by
    simp only [skelSeq, Functor.ofSequence_map_homOfLE_succ]; exact mono_skelMap _ n
  have hY : ∀ n, Mono ((skelSeq Y).map (homOfLE (Nat.le_succ n))) := fun n => by
    simp only [skelSeq, Functor.ofSequence_map_homOfLE_succ]; exact mono_skelMap _ n
  have htr : ∀ n, IsHomotopyCartesian sSetFact ((skelSeq Y).map (homOfLE (Nat.le_succ n)))
      ((skelSeqMap p).app (n + 1)) ((skelSeqMap p).app n)
      ((skelSeq E).map (homOfLE (Nat.le_succ n))) ((skelSeqMap p).naturality _).symm := fun n =>
    HammockTwoSidedGrothendieck.Seq.hc_congr (Functor.ofSequence_map_homOfLE_succ _ n).symm
      (Functor.ofSequence_map_homOfLE_succ _ n).symm
      (inv_succ p hp hsq n (hall n).1 (hall n).2).2
  exact HammockTwoSidedGrothendieck.Seq.simplicial_sharp_sequential_unions (skelSeqMap p) hX hY (fun n => (hall n).1)
    htr (skelColimit E) (skelColimit Y) (skelFInfMap E p) (fun n => skelToInf_Fp p n)

/-- Naturality of the coend charts. -/
lemma chartInf_nat (j : ℕ) :
    (p.app (op ⦋j⦌) ▷ Δ[j]) ≫ chartInf Y j = chartInf E j ≫ skelFInfMap E p := by
  rw [← chart_skelToInf, ← chart_skelToInf, Category.assoc, skelToInf_Fp,
    reassoc_of% (chart_Fp p j j le_rfl)]

/-- The coend charts are the diagonal charts under the diagonal isomorphism. -/
lemma chartInf_toDiag (j : ℕ) : chartInf E j ≫ (skelFInfIso E).hom = comp E ⦋j⦌ :=
  ι_toDiag E ⦋j⦌

/-- `F_∞ p` is `diag p` under the diagonal isomorphism. -/
lemma skelFInfMap_toDiag :
    skelFInfMap E p ≫ (skelFInfIso Y).hom = (skelFInfIso E).hom ≫ diag.map p :=
  toDiag_naturality E p

/-- Let `p : E ⟶ Y` be a map of bisimplicial sets with
every row map `p_j` sharp and every outer operator square homotopy cartesian. Then `diag p` is
sharp, and every actual chart square `E_j × Δ[j] → diag E` over `Y_j × Δ[j] → diag Y` is
homotopy cartesian; the canonical coend charts `E_j × Δ[j] → F_∞ E` over `F_∞ p` give homotopy
cartesian squares too, and they are identified with the diagonal charts and `diag p` by the
diagonal isomorphism `F_∞ ≅ diag`. -/
theorem bisimplicial_sharp_diagonal_descent (hp : ∀ q, IsSharp (p.app q))
    (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) :
    IsSharp (diag.map p) ∧
      (∀ j : ℕ, IsHomotopyCartesian sSetFact (comp Y ⦋j⦌) (diag.map p)
        (p.app (op ⦋j⦌) ▷ Δ[j]) (comp E ⦋j⦌) (compNat p ⦋j⦌)) ∧
      (∀ j : ℕ, IsHomotopyCartesian sSetFact (chartInf Y j) (skelFInfMap E p)
        (p.app (op ⦋j⦌) ▷ Δ[j]) (chartInf E j) (chartInf_nat p j)) ∧
      (∀ j : ℕ, chartInf E j ≫ (skelFInfIso E).hom = comp E ⦋j⦌) ∧
      skelFInfMap E p ≫ (skelFInfIso Y).hom = (skelFInfIso E).hom ≫ diag.map p := by
  have hall := inv_all p hp hsq
  obtain ⟨hinf, hstage⟩ := infty_sharp_hc p hp hsq
  have hdiag : IsSharp (diag.map p) := by
    refine isSharp_of_iso hinf (skelFInfIso E).inv (skelFInfIso Y).inv ?_
    rw [Iso.eq_comp_inv, Category.assoc, skelFInfMap_toDiag, Iso.inv_hom_id_assoc]
  have hInf : ∀ j : ℕ, IsHomotopyCartesian sSetFact (chartInf Y j) (skelFInfMap E p)
      (p.app (op ⦋j⦌) ▷ Δ[j]) (chartInf E j) (chartInf_nat p j) := fun j =>
    HammockTwoSidedGrothendieck.Seq.hc_congr (chart_skelToInf j) (chart_skelToInf j)
      (PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _ ((hall j).2 j le_rfl) (hstage j))
  refine ⟨hdiag, fun j => ?_, hInf, chartInf_toDiag, skelFInfMap_toDiag p⟩
  have hiso : IsHomotopyCartesian sSetFact (skelFInfIso Y).hom (diag.map p) (skelFInfMap E p)
      (skelFInfIso E).hom (skelFInfMap_toDiag p) :=
    isHomotopyCartesian_of_isPullback_of_isSharp
      (IsPullback.of_horiz_isIso ⟨(skelFInfMap_toDiag p).symm⟩) hdiag
  exact HammockTwoSidedGrothendieck.Seq.hc_congr (chartInf_toDiag j) (chartInf_toDiag j)
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _ (hInf j) hiso)

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement
