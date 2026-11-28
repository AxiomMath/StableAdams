module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.Pushout
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the skeletal coend presentation

For `p : E ⟶ Y` of bisimplicial
sets:

* `compNat`: the actual charts `E_j × Δ[j] ⟶ diag E` are natural;
* `Fp p n : F_n E ⟶ F_n Y`, the restriction of `diag p` to the skeleta (`Fp_ιF`), commuting with
  the charts (`chart_Fp`), the transitions (`skelMap_Fp`), the colimit legs (`skelToInf_Fp`);
* `Pp p N : P_N E ⟶ P_N Y`, the restriction of `p_N × 1`, commuting with the attaching maps
  (`attach_Fp`) and with the two legs of the latching pushout (`ι₁_Pp`, `ι₂_Pp`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelFilt
  StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.SkelPush StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

variable {E Y : BisSet.{u}} (p : E ⟶ Y)

lemma diag_map_app_apply (r : SimplexCategoryᵒᵖ) (z : (diag.obj E).obj r) :
    (diag.map p).app r z = (p.app r).app r z := rfl

/-- **The charts are natural.** -/
lemma compNat (j : SimplexCategory) :
    (p.app (op j) ▷ SSet.stdSimplex.obj j) ≫ comp Y j = comp E j ≫ diag.map p := by
  ext r ⟨x, α⟩
  change (Y.map (SSet.stdSimplex.objEquiv α).op).app r ((p.app (op j)).app r x) =
    (p.app r).app r ((E.map (SSet.stdSimplex.objEquiv α).op).app r x)
  exact (congrArg (fun φ => φ.app r x) (p.naturality (SSet.stdSimplex.objEquiv α).op)).symm

lemma mem_skelSub_map {n : ℕ} {r : SimplexCategoryᵒᵖ} {z : (diag.obj E).obj r}
    (hz : z ∈ (skelSub E n).obj r) : (diag.map p).app r z ∈ (skelSub Y n).obj r := by
  obtain ⟨m, hm, τ, y, rfl⟩ := hz
  refine ⟨m, hm, τ, (p.app (op ⦋m⦌)).app r y, ?_⟩
  have h := congrArg (fun φ => φ.app r y) (p.naturality τ.op)
  change (p.app r).app r ((E.map τ.op).app r y) =
    (Y.map τ.op).app r ((p.app (op ⦋m⦌)).app r y) at h
  exact h

/-- **`F_n p : F_n E ⟶ F_n Y`.** -/
noncomputable def Fp (n : ℕ) : skelF E n ⟶ skelF Y n :=
  SSet.Subcomplex.lift (ιF E n ≫ diag.map p) (by
    rintro r _ ⟨w, rfl⟩
    have hz : (ιF E n).app r w ∈ (skelSub E n).obj r := by rw [← range_ιF]; exact ⟨w, rfl⟩
    exact mem_skelSub_map p hz) ≫ fromSkel Y n

@[reassoc]
lemma Fp_ιF (n : ℕ) : Fp p n ≫ ιF Y n = ιF E n ≫ diag.map p := by
  unfold Fp ιF
  rw [Category.assoc, ← Category.assoc (fromSkel Y n), fromSkel_toSkel, Category.id_comp]
  rfl

lemma chart_ιF (n j : ℕ) (hj : j ≤ n) : chart E n j hj ≫ ιF E n = comp E ⦋j⦌ :=
  ι_ιF E n ⟨⦋j⦌, hj⟩

lemma chart_Fp (n j : ℕ) (hj : j ≤ n) :
    chart E n j hj ≫ Fp p n = (p.app (op ⦋j⦌) ▷ Δ[j]) ≫ chart Y n j hj := by
  rw [← cancel_mono (ιF Y n), Category.assoc, Fp_ιF, reassoc_of% (chart_ιF n j hj),
    Category.assoc, chart_ιF, compNat]

lemma skelMap_Fp (n : ℕ) : skelMap E n ≫ Fp p (n + 1) = Fp p n ≫ skelMap Y n := by
  rw [← cancel_mono (ιF Y (n + 1)), Category.assoc, Fp_ιF, reassoc_of% (skelMap_ιF E n),
    Category.assoc, skelMap_ιF, Fp_ιF]

lemma skelToInf_Fp (n : ℕ) : skelToInf E n ≫ skelFInfMap E p = Fp p n ≫ skelToInf Y n := by
  have : IsIso (toDiag Y) := (skelFInfIso Y).isIso_hom
  rw [← cancel_mono (toDiag Y), Category.assoc, toDiag_naturality, reassoc_of% (skelToInf_toDiag E n),
    Category.assoc, skelToInf_toDiag, Fp_ιF]

lemma mem_latchSub_map {N : ℕ} {r : SimplexCategoryᵒᵖ} {x : (E.obj (op ⦋N⦌)).obj r}
    (hx : x ∈ (latchSub E N).obj r) : (p.app (op ⦋N⦌)).app r x ∈ (latchSub Y N).obj r := by
  obtain ⟨l, rfl⟩ := hx
  refine ⟨(latchFMap reedyOp p (op ⦋N⦌)).app r l, ?_⟩
  exact (congrArg (fun φ => φ.app r l) (latchMap_comm reedyOp p (op ⦋N⦌))).symm

/-- **`P_N p : P_N E ⟶ P_N Y`.** -/
noncomputable def Pp (N : ℕ) : (P E N : SSet.{u}) ⟶ (P Y N : SSet.{u}) :=
  SSet.Subcomplex.lift ((P E N).ι ≫ (p.app (op ⦋N⦌) ▷ Δ[N])) (by
    rintro r _ ⟨⟨⟨x, b⟩, hP⟩, rfl⟩
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hP with hb | hx
    · exact (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hb)
    · exact (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (mem_latchSub_map p hx)))

@[reassoc]
lemma Pp_ι (N : ℕ) : Pp p N ≫ (P Y N).ι = (P E N).ι ≫ (p.app (op ⦋N⦌) ▷ Δ[N]) := rfl

lemma attach_Fp (n : ℕ) : attach E n ≫ Fp p n = Pp p (n + 1) ≫ attach Y n := by
  rw [← cancel_mono (ιF Y n), Category.assoc, Fp_ιF, reassoc_of% (attach_ιF E n),
    Category.assoc, attach_ιF, Pp_ι_assoc, compNat]

lemma ι₁_Pp (N : ℕ) :
    SSet.Subcomplex.unionProd.ι₁ (latchSub E N) ∂Δ[N] ≫ Pp p N =
      (p.app (op ⦋N⦌) ▷ (∂Δ[N] : SSet.{u})) ≫ SSet.Subcomplex.unionProd.ι₁ (latchSub Y N) ∂Δ[N] := by
  rw [← cancel_mono (P Y N).ι, Category.assoc, Pp_ι]
  erw [SSet.Subcomplex.unionProd.ι₁_ι_assoc]

lemma ι₂_Pp (N : ℕ) :
    (SSet.Subcomplex.toRange (outerLatchMap E N) ▷ Δ[N] ≫
        SSet.Subcomplex.unionProd.ι₂ (latchSub E N) ∂Δ[N]) ≫ Pp p N =
      (latchFMap reedyOp p (op ⦋N⦌) ▷ Δ[N]) ≫
        (SSet.Subcomplex.toRange (outerLatchMap Y N) ▷ Δ[N] ≫
          SSet.Subcomplex.unionProd.ι₂ (latchSub Y N) ∂Δ[N]) := by
  rw [← cancel_mono (P Y N).ι]
  simp only [Category.assoc, Pp_ι]
  erw [SSet.Subcomplex.unionProd.ι₂_ι_assoc, SSet.Subcomplex.unionProd.ι₂_ι,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  erw [SSet.Subcomplex.toRange_ι]
  exact congrArg (· ▷ Δ[N]) (latchMap_comm reedyOp p (op ⦋N⦌))

/-- The map of skeletal sequences. -/
noncomputable def skelSeqMap : skelSeq E ⟶ skelSeq Y :=
  NatTrans.ofSequence (Fp p) fun n => by
    simp only [skelSeq, Functor.ofSequence_map_homOfLE_succ]
    exact skelMap_Fp p n

lemma skelSeqMap_app (n : ℕ) : (skelSeqMap p).app n = Fp p n := rfl

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement
