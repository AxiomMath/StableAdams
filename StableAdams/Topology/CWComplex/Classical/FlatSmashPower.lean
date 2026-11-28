module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Power
public import StableAdams.Topology.Category.CGWH.Smash.Iterated.CWComplex
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Topology.CWComplex.Classical.ZeroCellRefinement
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.SubcomplexIntersection
import StableAdams.Topology.Category.CGWH.Smash.CWComplex
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology Set

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.CWFlatSmash

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm
  StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower

theorem leaf_allCW (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] : (STree.leaf P).AllCW := by
  obtain ⟨C, ⟨j, hj⟩, _⟩ := CWHEP.cw_arbitrary_point_zero_cell_refinement
    (inferInstance : CWComplex (univ : Set P.X)) (mem_univ P.pt)
  refine ⟨inferInstance, C, j, ?_⟩
  letI := C
  rw [Topology.RelCWComplex.closedCell_zero_eq_singleton]
  exact congrArg singleton hj

theorem eval_allCW (T : STree.{u}) (h : T.AllCW) : (STree.leaf T.eval).AllCW := by
  induction T with
  | leaf P => exact h
  | node l r ihl ihr =>
    obtain ⟨tl, cl, jl, hjl⟩ := ihl h.1
    obtain ⟨tr, cr, jr, hjr⟩ := ihr h.2
    letI := tl
    letI := tr
    letI := cl
    letI := cr
    letI : T2Space (STree.node l r).eval.X :=
      DegreewiseHammockComparison.CWSmash.t2Space_smash l.eval.pt jl hjl r.eval.pt jr hjr
    letI : CWComplex (univ : Set (STree.node l r).eval.X) :=
      DegreewiseHammockComparison.CWSmash.smashCW l.eval.pt jl hjl r.eval.pt jr hjr
    exact leaf_allCW (STree.node l r).eval

abbrev positive (P : PSpace.{u}) (n : ℕ) : Type u :=
  Flat (fun _ : Fin (n + 1) => P)

def positiveBase (P : PSpace.{u}) (n : ℕ) : positive P n :=
  Flat.base (fun _ : Fin (n + 1) => P)

theorem comb_allCW (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] : ∀ n, (comb P n).AllCW
  | 0 => leaf_allCW P
  | n + 1 => ⟨comb_allCW P n, leaf_allCW P⟩

def positiveHomeo (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] (n : ℕ) : positive P n ≃ₜ (comb P n).eval.X :=
  (Flat.permHomeo (fun _ : Fin (n + 1) => P) (leafEquiv P n)).trans
    ((Flat.congrHomeo (funext fun j => (famEq P n j).symm)).trans
      (STree.flatHomeo (comb P n) (STree.allCG_of_allCW _ (comb_allCW P n))))

theorem congrHomeo_base {ι : Type v} {F G : ι → PSpace.{u}} (h : F = G) :
    Flat.congrHomeo h (Flat.base F) = Flat.base G := by cases h; rfl

theorem positiveHomeo_base (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] (n : ℕ) :
    positiveHomeo P n (positiveBase P n) = (comb P n).eval.pt := by
  simp only [positiveHomeo, positiveBase, Homeomorph.trans_apply, Flat.permHomeo_base]
  exact (congrArg ((comb P n).flatHomeo (STree.allCG_of_allCW _ (comb_allCW P n)))
    (congrHomeo_base (funext fun j => (famEq P n j).symm))).trans
      (STree.flatHomeo_base _ _)

theorem allCW_of_leaves (T : STree.{u})
    (h : ∀ j, (STree.leaf (T.fam j)).AllCW) : T.AllCW := by
  induction T with
  | leaf P => exact h PUnit.unit
  | node l r ihl ihr => exact ⟨ihl (fun j => h (.inl j)), ihr (fun j => h (.inr j))⟩

theorem allCW_of_constant (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] (T : STree.{u}) (h : ∀ j, T.fam j = P) :
    T.AllCW := allCW_of_leaves T fun j => by rw [h j]; exact leaf_allCW P

def treeHomeo (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)]
    (T : STree.{u}) (n : ℕ) (e : T.Leaves ≃ Fin n) (h : ∀ j, T.fam j = P) :
    Flat (fun _ : Fin n => P) ≃ₜ T.eval.X :=
  (Flat.permHomeo (fun _ : Fin n => P) e).trans
    ((Flat.congrHomeo (funext fun j => (h j).symm)).trans
      (STree.flatHomeo T (STree.allCG_of_allCW _ (allCW_of_constant P T h))))

theorem treeHomeo_mk (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)]
    (T : STree.{u}) (n : ℕ) (e : T.Leaves ≃ Fin n) (h : ∀ j, T.fam j = P)
    (v : Fin n → P.X) :
    treeHomeo P T n e h (Flat.mk v) =
      T.flatten (fun j => castPt (h j).symm (v (e j))) := by
  exact congrArg (T.flatHomeo (STree.allCG_of_allCW _ (allCW_of_constant P T h)))
    (Flat.congrHomeo_mk (funext fun j => (h j).symm)
      (show KSpace (∀ _ : T.Leaves, P.X) from fun j => v (e j)))

theorem smashHomeo_mk {A B A' B' : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] {a : A} {b : B} {a' : A'} {b' : B'}
    (f : A ≃ₜ A') (g : B ≃ₜ B') (hf : f a = a') (hg : g b = b') (x : A) (y : B) :
    TopSmash.mapHomeo f g hf hg (TopSmash.mk (kPair x y)) =
      TopSmash.mk (kPair (f x) (g y)) := rfl

theorem positive_t2_cw (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] (n : ℕ) :
    T2Space (positive P n) ∧ Nonempty (CWComplex (univ : Set (positive P n))) := by
  obtain ⟨t, C, _⟩ := eval_allCW (comb P n) (comb_allCW P n)
  letI := t
  letI := C
  exact ⟨(positiveHomeo P n).isEmbedding.t2Space,
    ⟨RealizationIntersections.transportCW (positiveHomeo P n)⟩⟩

theorem positiveHomeo_mk (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] (n : ℕ) (v : Fin (n + 1) → P.X) :
    positiveHomeo P n (Flat.mk v) =
      (comb P n).flatten (fun j => castPt (famEq P n j).symm (v (leafEquiv P n j))) :=
  treeHomeo_mk P (comb P n) (n + 1) (leafEquiv P n) (famEq P n) v

def blockIndex (P : PSpace.{u}) (i j : ℕ) :
    (STree.node (comb P i) (comb P j)).Leaves ≃ Fin ((i + 1) + (j + 1)) :=
  (Equiv.sumCongr (leafEquiv P i) (leafEquiv P j)).trans finSumFinEquiv

theorem blockFam (P : PSpace.{u}) (i j : ℕ)
    (k : (STree.node (comb P i) (comb P j)).Leaves) :
    (STree.node (comb P i) (comb P j)).fam k = P := by
  cases k with
  | inl k => exact famEq P i k
  | inr k => exact famEq P j k

def blockHomeo (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)] (i j : ℕ) :
    Flat (fun _ : Fin ((i + 1) + (j + 1)) => P) ≃ₜ
      TopSmash (positiveBase P i) (positiveBase P j) :=
  (treeHomeo P (.node (comb P i) (comb P j)) _ (blockIndex P i j) (blockFam P i j)).trans
    (TopSmash.mapHomeo (positiveHomeo P i) (positiveHomeo P j)
      (positiveHomeo_base P i) (positiveHomeo_base P j)).symm

theorem blockHomeo_mk (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)]
    (i j : ℕ) (v : Fin (i + 1) → P.X) (w : Fin (j + 1) → P.X) :
    blockHomeo P i j (Flat.mk (Fin.append v w)) =
      TopSmash.mk (kPair (Flat.mk v) (Flat.mk w)) := by
  apply (TopSmash.mapHomeo (positiveHomeo P i) (positiveHomeo P j)
    (positiveHomeo_base P i) (positiveHomeo_base P j)).injective
  change (TopSmash.mapHomeo (positiveHomeo P i) (positiveHomeo P j)
    (positiveHomeo_base P i) (positiveHomeo_base P j))
    ((TopSmash.mapHomeo (positiveHomeo P i) (positiveHomeo P j)
      (positiveHomeo_base P i) (positiveHomeo_base P j)).symm
      (treeHomeo P (.node (comb P i) (comb P j)) _ (blockIndex P i j)
        (blockFam P i j) (Flat.mk (Fin.append v w)))) =
    TopSmash.mk (kPair (positiveHomeo P i (Flat.mk v)) (positiveHomeo P j (Flat.mk w)))
  erw [Homeomorph.apply_symm_apply, treeHomeo_mk, positiveHomeo_mk, positiveHomeo_mk]
  change TopSmash.mk (kPair ((comb P i).flatten _) ((comb P j).flatten _)) = _
  congr 2
  · congr 1
    funext k
    simp only [STree.tl, blockIndex, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
      Fin.append_left]
    rfl
  · congr 1
    funext k
    simp only [STree.tr, blockIndex, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
      Fin.append_right]
    rfl

abbrev Q (P : PSpace.{u}) (n : ℕ) := Flat (fun _ : Fin n => P)

def base (P : PSpace.{u}) (n : ℕ) : Q P n := Flat.base (fun _ : Fin n => P)

instance zero_subsingleton (P : PSpace.{u}) : Subsingleton (Q P 0) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨v, rfl⟩ := Quot.mk_surjective x
  obtain ⟨w, rfl⟩ := Quot.mk_surjective y
  exact congrArg (Flat.mk (F := fun _ : Fin 0 => P)) (funext fun k => Fin.elim0 k)

theorem all_t2_cw (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)] (n : ℕ) :
    T2Space (Q P n) ∧ Nonempty (CWComplex (univ : Set (Q P n))) := by
  cases n with
  | zero => exact ⟨inferInstance, ⟨inferInstance⟩⟩
  | succ n => exact positive_t2_cw P n

theorem fat_append_left (P : PSpace.{u}) {i j : ℕ} (v : Fin i → P.X) (w : Fin j → P.X)
    (h : Fat (fun _ : Fin i => P) v) : Fat (fun _ : Fin (i + j) => P) (Fin.append v w) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨Fin.castAdd j k, by simpa only [Fin.append_left] using hk⟩

theorem fat_append_right (P : PSpace.{u}) {i j : ℕ} (v : Fin i → P.X) (w : Fin j → P.X)
    (h : Fat (fun _ : Fin j => P) w) : Fat (fun _ : Fin (i + j) => P) (Fin.append v w) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨Fin.natAdd i k, by simpa only [Fin.append_right] using hk⟩

def concat (P : PSpace.{u}) (i j : ℕ) : Q P i → Q P j → Q P (i + j) :=
  Quot.lift (fun v : KSpace (Fin i → P.X) =>
    Quot.lift (fun w : KSpace (Fin j → P.X) => Flat.mk (Fin.append v w))
      (fun w w' h => Quot.sound
        ⟨fat_append_right P v w h.1, fat_append_right P v w' h.2⟩))
    (fun v v' h => by
      funext y
      obtain ⟨w, rfl⟩ := Quot.mk_surjective y
      exact Quot.sound ⟨fat_append_left P v w h.1, fat_append_left P v' w h.2⟩)

theorem concat_mk (P : PSpace.{u}) (i j : ℕ) (v : Fin i → P.X) (w : Fin j → P.X) :
    concat P i j (Flat.mk v) (Flat.mk w) = Flat.mk (Fin.append v w) := rfl

theorem concat_eq_block (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)]
    (i j : ℕ) (x : Q P (i + 1)) (y : Q P (j + 1)) :
    concat P (i + 1) (j + 1) x y =
      (blockHomeo P i j).symm (TopSmash.mk (kPair x y)) := by
  obtain ⟨v, rfl⟩ := Quot.mk_surjective x
  obtain ⟨w, rfl⟩ := Quot.mk_surjective y
  exact ((blockHomeo P i j).symm_apply_eq.mpr (blockHomeo_mk P i j v w).symm).symm

theorem treeHomeo_independent_cw (P : PSpace.{u}) [T2Space P.X]
    (C C' : CWComplex (univ : Set P.X)) (T : STree.{u}) (n : ℕ)
    (e : T.Leaves ≃ Fin n) (h : ∀ j, T.fam j = P) :
    @treeHomeo P _ C T n e h = @treeHomeo P _ C' T n e h := rfl

def zeroHomeo (P : PSpace.{u}) : Q P 0 ≃ₜ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := base P 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

theorem zeroHomeo_base (P : PSpace.{u}) : zeroHomeo P (base P 0) = PUnit.unit := rfl

end StableAdams.ArithmeticFractureSquare.CWFlatSmash
