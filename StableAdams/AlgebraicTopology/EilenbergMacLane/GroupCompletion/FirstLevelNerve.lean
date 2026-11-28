module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveConeNerve
public import StableAdams.AlgebraicTopology.KTheory.Connective.Rank
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.CircleRow
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The first level of a discrete Γ-space is the nerve, in partial-sum coordinates

For an abelian group `G`, the simplicial set underlying `∇(H G)₁` has `p`-simplices `v : (S¹_p ∧ 𝟏 → G)₀`; its
partial sums `a_i = ∑_{j ≤ i} v(j ∧ 1)` identify it with the nerve `ng G` (**`levelOneNG`**, natural in the
simplicial direction and an isomorphism, `levelOneNG_bijective`).  The face `θ` acts on
coordinates by summing over the fibres of
`j ↦ #{t | θ t < j}`, and the fibres over `1, …, i'` are exactly the interval `(θ 0, θ i']`
(**`filter_act_eq_Ioc`**).
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite Finset

namespace StableAdams.ConnectiveComplexKTheory.HZ.ConeBar

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

/-- The simplicial set underlying `∇(H M)₁`. -/
abbrev L1 (M : Type) [AddCommMonoid M] : SSet.{0} := PtSSet.toSSet.obj ((gammaSpace M).nablaLevel 1)

/-- The coordinate `v(j ∧ 1)`. -/
def cval {M : Type} [AddCommMonoid M] {p : ℕ} (v : (L1 M) _⦋p⦌) (j : Fin (p + 1)) : M :=
  (v : Vec M (smashObj (FinPt.of p) (FinPt.of 1))).1 (smashPair j (0 : Fin 1).succ)

theorem cval_zero {M : Type} [AddCommMonoid M] {p : ℕ} (v : (L1 M) _⦋p⦌) : cval v 0 = 0 := by
  have h : (v : Vec M (smashObj (FinPt.of p) (FinPt.of 1))).1 0 = 0 := (v : Vec M _).2
  have e : smashPair (0 : Fin (p + 1)) (0 : Fin 1).succ = 0 := smashPair_zero_left _
  exact (congrArg (v : Vec M (smashObj (FinPt.of p) (FinPt.of 1))).1 e).trans h

/-- Partial sums of coordinates. -/
def psumL {M : Type} [AddCommMonoid M] {p : ℕ} (v : (L1 M) _⦋p⦌) (i : Fin (p + 1)) : M :=
  ∑ j ∈ Iic i, cval v j

theorem psumL_zero {M : Type} [AddCommMonoid M] {p : ℕ} (v : (L1 M) _⦋p⦌) : psumL v 0 = 0 := by
  unfold psumL
  rw [show Iic (0 : Fin (p + 1)) = {0} from by ext j; simp [Fin.le_zero_iff'], sum_singleton, cval_zero]

/-- **The fibres of the circle action over `1, …, i'`.** -/
theorem filter_act_eq_Ioc {m p : ℕ} (θ : ⦋m⦌ ⟶ ⦋p⦌) (i' : Fin (m + 1)) :
    univ.filter (fun j : Fin (p + 1) => Circle.act θ.toOrderHom j ≠ 0 ∧ Circle.act θ.toOrderHom j ≤ i') =
      Ioc (θ.toOrderHom 0) (θ.toOrderHom i') := by
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_Ioc]
  have k0 := Circle.lt_iff_lt_cnt θ.toOrderHom.monotone j 0
  have ki := Circle.lt_iff_lt_cnt θ.toOrderHom.monotone j i'
  have hle := Circle.cnt_le θ.toOrderHom j
  simp only [Fin.lt_def, Fin.val_zero] at k0 ki
  unfold Circle.act
  split_ifs with h
  · simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.le_def, Fin.lt_def]
    omega
  · simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_and, not_le, Fin.lt_def]
    intro _
    have := i'.isLt
    omega

theorem smashPair_succ_one_val {p : ℕ} (k : Fin p) :
    ((smashPair k.succ (0 : Fin 1).succ : Fin (p * 1 + 1)) : ℕ) = k + 1 := by
  rw [smashPair_succ_succ, Fin.val_succ, finProdFinEquiv_apply_val]
  simp

/-- A simplex of `∇(H M)₁` from its coordinates. -/
def mkL1 {M : Type} [AddCommMonoid M] {p : ℕ} (c : Fin p → M) : (L1 M) _⦋p⦌ :=
  (⟨fun k : Fin (p * 1 + 1) => if h : (k : ℕ) = 0 then 0 else c ⟨k - 1, by have := k.isLt; omega⟩,
    by simp⟩ : Vec M (smashObj (FinPt.of p) (FinPt.of 1)))

theorem cval_mkL1 {M : Type} [AddCommMonoid M] {p : ℕ} (c : Fin p → M) (k : Fin p) :
    cval (mkL1 c) k.succ = c k := by
  unfold cval mkL1
  change (if h : ((smashPair k.succ (0 : Fin 1).succ : Fin (p * 1 + 1)) : ℕ) = 0 then 0 else _) = c k
  rw [dite_eq_right (by rw [smashPair_succ_one_val]; omega)]
  exact congrArg c (Fin.ext (by
    change ((smashPair k.succ (0 : Fin 1).succ : Fin (p * 1 + 1)) : ℕ) - 1 = k
    rw [smashPair_succ_one_val]; simp))

theorem L1_ext {M : Type} [AddCommMonoid M] {p : ℕ} {v w : (L1 M) _⦋p⦌}
    (h : ∀ k : Fin p, cval v k.succ = cval w k.succ) : v = w := by
  let v' : Vec M (smashObj (FinPt.of p) (FinPt.of 1)) := v
  let w' : Vec M (smashObj (FinPt.of p) (FinPt.of 1)) := w
  change v' = w'
  refine Subtype.ext (funext fun k => ?_)
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
  · rw [v'.2, w'.2]
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k'
    rw [Subsingleton.elim b 0]
    have := h a
    unfold cval at this
    have e : smashPair a.succ (0 : Fin 1).succ = (finProdFinEquiv (a, (0 : Fin 1))).succ := smashPair_succ_succ a 0
    rw [← e]
    exact this

theorem Iic_succ {p : ℕ} (k : Fin p) : Iic k.succ = insert k.succ (Iic k.castSucc) := by
  ext j; simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega

theorem psumL_succ {M : Type} [AddCommMonoid M] {p : ℕ} (v : (L1 M) _⦋p⦌) (k : Fin p) :
    psumL v k.succ = cval v k.succ + psumL v k.castSucc := by
  unfold psumL
  rw [Iic_succ, sum_insert (by simp [Fin.le_def])]

section Group

variable {G : Type} [AddCommGroup G]

theorem cval_map {p m : ℕ} (θ : ⦋m⦌ ⟶ ⦋p⦌) (v : (L1 G) _⦋p⦌) (j' : Fin (m + 1)) (hj : j' ≠ 0) :
    cval ((L1 G).map θ.op v) j' =
      ∑ j ∈ univ.filter (fun j : Fin (p + 1) => Circle.act θ.toOrderHom j = j'), cval v j := by
  unfold cval
  exact push_smashLeft_apply (M := G) (circle.map θ.op) (v : Vec G _) (0 : Fin 1) hj

theorem psumL_map {p m : ℕ} (θ : ⦋m⦌ ⟶ ⦋p⦌) (v : (L1 G) _⦋p⦌) (i' : Fin (m + 1)) :
    psumL ((L1 G).map θ.op v) i' = psumL v (θ.toOrderHom i') - psumL v (θ.toOrderHom 0) := by
  have h1 : psumL ((L1 G).map θ.op v) i' = ∑ j' ∈ (Iic i').filter (· ≠ 0),
      ∑ j ∈ univ.filter (fun j : Fin (p + 1) => Circle.act θ.toOrderHom j = j'), cval v j := by
    unfold psumL
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j' _ => ?_
    split_ifs with h
    · exact cval_map θ v j' h
    · push Not at h; subst h; exact cval_zero _
  have h2 : ∑ j' ∈ (Iic i').filter (· ≠ 0),
      ∑ j ∈ univ.filter (fun j : Fin (p + 1) => Circle.act θ.toOrderHom j = j'), cval v j =
      ∑ j ∈ univ.filter (fun j : Fin (p + 1) =>
        Circle.act θ.toOrderHom j ≠ 0 ∧ Circle.act θ.toOrderHom j ≤ i'), cval v j := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Iic i').filter (· ≠ 0))
      (g := fun j => Circle.act θ.toOrderHom j)]
    · refine Finset.sum_congr rfl fun j' hj' => ?_
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_Iic] at hj' ⊢
      constructor
      · intro h; exact ⟨⟨h ▸ hj'.2, h ▸ hj'.1⟩, h⟩
      · exact fun h => h.2
    · intro j hj
      simp only [mem_filter, mem_univ, true_and, mem_Iic] at hj ⊢
      exact ⟨hj.2, hj.1⟩
  rw [h1, h2, filter_act_eq_Ioc]
  have hsub : Iic (θ.toOrderHom 0) ⊆ Iic (θ.toOrderHom i') :=
    Finset.Iic_subset_Iic.2 (θ.toOrderHom.monotone (Fin.zero_le _))
  unfold psumL
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  congr 1
  ext j
  simp only [mem_Ioc, mem_sdiff, mem_Iic, not_le]
  tauto

variable (G) in
/-- **`∇(H G)₁ → ng G`, partial sums.** -/
def levelOneNG [Lattice G] [IsOrderedAddMonoid G] : L1 G ⟶ ng G where
  app K := TypeCat.ofHom fun v => ⟨fun i => psumL (p := K.unop.len) v i, psumL_zero v⟩
  naturality K K' θ := by
    ext v
    apply Subtype.ext; funext i
    exact psumL_map θ.unop v i

theorem levelOneNG_app_val [Lattice G] [IsOrderedAddMonoid G] {p : ℕ} (v : (L1 G) _⦋p⦌) (i : Fin (p + 1)) :
    ((levelOneNG G).app (op ⦋p⦌) v).1 i = psumL v i := rfl

theorem levelOneNG_bijective [Lattice G] [IsOrderedAddMonoid G] (p : ℕ) :
    Function.Bijective ((levelOneNG G).app (op ⦋p⦌)) := by
  refine ⟨fun v w h => L1_ext fun k => ?_, fun b => ?_⟩
  · have hv := congrArg (fun x : NGt G ⦋p⦌ => x.1 k.succ - x.1 k.castSucc) h
    simp only [levelOneNG_app_val, psumL_succ, add_sub_cancel_right] at hv
    exact hv
  · refine ⟨mkL1 (fun k => b.1 k.succ - b.1 k.castSucc), Subtype.ext (funext fun i => ?_)⟩
    rw [levelOneNG_app_val]
    induction i using Fin.induction with
    | zero => rw [psumL_zero, b.2]
    | succ k ih => rw [psumL_succ, cval_mkL1, ih]; abel

instance [Lattice G] [IsOrderedAddMonoid G] : IsIso (levelOneNG G) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (levelOneNG G) fun K => ?_
  obtain ⟨p⟩ := K
  induction p using SimplexCategory.rec with | _ p => ?_
  exact (isIso_iff_bijective _).2 (levelOneNG_bijective p)

end Group

section Cone

open KGeom

variable {N G : Type} [AddCommMonoid N] [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] (f : N →+ G)

/-- The first level of `H f`. -/
abbrev L1map : L1 N ⟶ L1 G := PtSSet.toSSet.map (GammaSpace.nablaLevelMap (gammaMonoidMap f) 1)

theorem cval_L1map {p : ℕ} (v : (L1 N) _⦋p⦌) (j : Fin (p + 1)) :
    cval ((L1map f).app (op ⦋p⦌) v) j = f (cval v j) := rfl

theorem psumL_mono {p : ℕ} (w : (L1 G) _⦋p⦌) (hw : ∀ j, 0 ≤ cval w j) : Monotone (psumL w) :=
  fun _ _ hij => Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.2 hij) fun j _ _ => hw j

variable (hpos : ∀ n, 0 ≤ f n)
include hpos

/-- **`∇(H N)₁ → nm G`**, for `f : N → G` landing in the positive cone. -/
def levelOneNM : L1 N ⟶ nm G where
  app K := TypeCat.ofHom fun v =>
    ⟨((L1map f ≫ levelOneNG G).app K v).1,
      psumL_mono _ fun j => hpos _, ((L1map f ≫ levelOneNG G).app K v).2⟩
  naturality K K' θ := by
    ext v
    apply Subtype.ext
    have := congrArg Subtype.val (ConcreteCategory.congr_hom ((L1map f ≫ levelOneNG G).naturality θ) v)
    simp only [ConcreteCategory.comp_apply] at this ⊢
    exact this

theorem levelOneNM_val (K : SimplexCategoryᵒᵖ) (v : (L1 N).obj K) :
    ((levelOneNM f hpos).app K v).1 = ((L1map f ≫ levelOneNG G).app K v).1 := rfl

theorem levelOneNM_incl : levelOneNM f hpos ≫ nmIncl G = L1map f ≫ levelOneNG G := rfl

theorem levelOneNM_bijective (hinj : Function.Injective f) (hcone : ∀ g : G, 0 ≤ g → ∃ n, f n = g) (p : ℕ) :
    Function.Bijective ((levelOneNM f hpos).app (op ⦋p⦌)) := by
  refine ⟨fun v w h => ?_, fun a => ?_⟩
  · have h' : (L1map f ≫ levelOneNG G).app (op ⦋p⦌) v = (L1map f ≫ levelOneNG G).app (op ⦋p⦌) w :=
      Subtype.ext (by rw [← levelOneNM_val f hpos, ← levelOneNM_val f hpos, h])
    have h2 := (levelOneNG_bijective (G := G) p).1 h'
    refine L1_ext fun k => hinj ?_
    have := congrArg (fun x => cval x k.succ) h2
    exact this
  · have hd : ∀ k : Fin p, 0 ≤ a.1 k.succ - a.1 k.castSucc :=
      fun k => sub_nonneg.2 (a.2.1 (Fin.castSucc_lt_succ).le)
    choose n hn using fun k => hcone _ (hd k)
    refine ⟨mkL1 n, Subtype.ext (funext fun i => ?_)⟩
    change psumL ((L1map f).app (op ⦋p⦌) (mkL1 n)) i = a.1 i
    induction i using Fin.induction with
    | zero => rw [psumL_zero, a.2.2]
    | succ k ih => rw [psumL_succ, cval_L1map, cval_mkL1, hn, ih]; abel

/-- **The first level of `H f` is an integral homology isomorphism** for the inclusion `f : N ≅ G₊ ⊂ G` of the
positive cone of a lattice-ordered abelian group. -/
theorem quasiIso_L1map (hinj : Function.Injective f) (hcone : ∀ g : G, 0 ≤ g → ∃ n, f n = g) :
    QuasiIso (SSet.chainComplexMap (L1map f) Cone.Zc) := by
  have hiso : IsIso (levelOneNM f hpos) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (levelOneNM f hpos) fun K => ?_
    obtain ⟨q⟩ := K
    induction q using SimplexCategory.rec with | _ q => ?_
    exact (isIso_iff_bijective _).2 (levelOneNM_bijective f hpos hinj hcone q)
  have hNM := quasiIso_nmIncl G
  have : QuasiIso (SSet.chainComplexMap (L1map f) Cone.Zc ≫ SSet.chainComplexMap (levelOneNG G) Cone.Zc) := by
    rw [← Functor.map_comp, ← levelOneNM_incl f hpos, Functor.map_comp]
    infer_instance
  exact quasiIso_of_comp_right _ (SSet.chainComplexMap (levelOneNG G) Cone.Zc)

end Cone

end StableAdams.ConnectiveComplexKTheory.HZ.ConeBar
