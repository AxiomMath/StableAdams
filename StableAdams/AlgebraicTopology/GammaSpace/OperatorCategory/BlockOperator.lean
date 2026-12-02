module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.EffectiveNormalForm
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.BalancedProduct
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Shuffle
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block operators, `C_𝐤 = ∏_j E(k_j)` and `H_𝐤 = ∏_j Σ_{k_j}`

For an ordered list `𝐤 = (k_1, …, k_n)` with
`∑ k_j = p` (`Lists n p`):

* `bEq 𝐤 : (Σ j, Fin k_j) ≃ Fin p`, the consecutive blocks, and the block map `blockα 𝐤 : 𝐩 → 𝐧`;
* `Hk 𝐤 = ∏_j Σ_{k_j}` acting by block permutations `blockPerm` (a homomorphism);
* `Ck 𝐤 = ∏_j E(k_j)`, a simplicial set with the Barratt–Eccles right `H_𝐤`-action (`CkAct`);
  `Ck_iso_tup`: it is isomorphic to `tup H_𝐤 = E H_𝐤`, equivariantly (`Ck_iso_tup_equivariant`);
* `dBlk 𝐤 c`: the operator with block map and operations `c` (consecutive fibers);
* `dBlk_act`: `dBlk (c·h) = σ_h^* (dBlk c)` (the coend relation for the stabilizer);
* `dBlk_eq_perm`: `dBlk_𝐤 c = τ^* dBlk_𝐤' c'` forces `𝐤 = 𝐤'` and `τ = σ_h`, `c = c'·h`;
* `exists_block`: every fully effective operator is `τ^* dBlk_𝐤 c` (sorting);
* `ePi_effS_comp`: `e_E^* d = d` for the effective inputs `E` of `d`;
* `opList_permComp`: precomposition with a permutation relabels the fiber lists.

Universe-general: the label universe is an arbitrary `u`.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Blocks

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiLatch StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.EffNF FinPt
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-! ### Fiber lists -/

lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

lemma fibL_eq_singleton {A B : FinPt} (β : A ⟶ B) (j : Fin B.n) (a : A.Elt)
    (h : ∀ x, β.toFun x = j.succ ↔ x = a) : fibL β j = [a] := by
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup_fibL _ _)
    (List.nodup_singleton _)).2 fun i => ?_)
  rw [mem_fibL, List.mem_singleton, h]

/-- **Precomposition with a permutation relabels the fiber lists.** -/
lemma opList_permComp {q p : ℕ} {B : FinPt} (τ : Equiv.Perm (Fin p)) (e : DHom q (FinPt.of p) B)
    (j : Fin B.n) (t : Fin (q + 1)) :
    opList ((piLift q (permPi τ).hom).comp e).α j (((piLift q (permPi τ).hom).comp e).ops j t) =
      (opList e.α j (e.ops j t)).map (permFun τ⁻¹) := by
  rw [opList_comp, List.map_eq_flatMap]
  refine List.flatMap_congr fun i hi => ?_
  have hi0 : i ≠ 0 := fun h0 => by
    rw [mem_opList, h0, e.α.map_zero] at hi
    exact Fin.succ_ne_zero j hi.symm
  unfold blk
  rw [dite_eq_right hi0]
  change opList (permPi τ).hom (i.pred hi0) 1 = _
  rw [opList_one]
  refine fibL_eq_singleton _ _ _ fun x => ?_
  induction x using Fin.cases with
  | zero =>
    change (0 : Fin (p + 1)) = (i.pred hi0).succ ↔ 0 = permFun τ⁻¹ i
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi0
    simp only [Fin.pred_succ, permFun, Fin.cases_succ]
    exact ⟨fun h => absurd h.symm (Fin.succ_ne_zero _), fun h => absurd h.symm (Fin.succ_ne_zero _)⟩
  | succ x =>
    change (τ x).succ = (i.pred hi0).succ ↔ x.succ = permFun τ⁻¹ i
    obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi0
    simp only [Fin.pred_succ, permFun, Fin.cases_succ, Fin.succ_inj]
    constructor
    · rintro rfl; simp
    · rintro rfl; simp

lemma permComp_α {q p : ℕ} {B : FinPt} (τ : Equiv.Perm (Fin p)) (e : DHom q (FinPt.of p) B) :
    ((piLift q (permPi τ).hom).comp e).α = (permPi τ).hom ≫ e.α := rfl

/-- **`e_E^* d = d`** for the effective inputs `E` of `d`. -/
lemma ePi_effS_comp {q a : ℕ} {B : FinPt} (d : DHom q (FinPt.of a) B) :
    (piLift q (ePi (effS d)).hom).comp d = d := by
  classical
  have hα : (ePi (effS d)).hom ≫ d.α = d.α := by
    refine FinPt.hom_ext fun x => ?_
    induction x using Fin.cases with
    | zero => rfl
    | succ i =>
      change d.α.toFun (eFun (effS d) i.succ) = d.α.toFun i.succ
      rw [eFun_succ]
      by_cases hi : i ∈ effS d
      · rw [ite_eq_left hi]
      · rw [ite_eq_right hi, d.α.map_zero]
        rw [mem_effS, not_not] at hi
        exact hi.symm
  refine DHom.ext_opList hα fun j t => ?_
  rw [opList_comp]
  conv_rhs => rw [← List.flatMap_singleton' (opList d.α j (d.ops j t))]
  refine List.flatMap_congr fun i hi => ?_
  have hi0 : i ≠ 0 := fun h0 => by
    rw [mem_opList, h0, d.α.map_zero] at hi
    exact Fin.succ_ne_zero j hi.symm
  unfold blk
  rw [dite_eq_right hi0]
  change opList (ePi (effS d)).hom (i.pred hi0) 1 = _
  rw [opList_one]
  obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi0
  have hE : i' ∈ effS d := by
    rw [mem_effS, (mem_opList).1 hi]; exact Fin.succ_ne_zero _
  refine fibL_eq_singleton _ _ _ fun x => ?_
  simp only [Fin.pred_succ]
  induction x using Fin.cases with
  | zero =>
    change (0 : Fin (a + 1)) = i'.succ ↔ 0 = i'.succ
    rfl
  | succ x =>
    change eFun (effS d) x.succ = i'.succ ↔ x.succ = i'.succ
    rw [eFun_succ]
    by_cases hx : x ∈ effS d
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx]
      constructor
      · intro h; exact absurd h.symm (Fin.succ_ne_zero _)
      · intro h
        rw [Fin.succ_inj] at h
        exact absurd (h ▸ hE) hx

/-! ### Lists, blocks and block permutations -/

/-- Ordered lists `𝐤 = (k_1, …, k_n)` with `∑ k_j = p`. -/
def Lists (n p : ℕ) : Type := {k : Fin n → ℕ // ∑ j, k j = p}

variable {n p : ℕ}

/-- The consecutive blocks. -/
def bEq (k : Lists n p) : (Σ j : Fin n, Fin (k.1 j)) ≃ Fin p :=
  finSigmaFinEquiv.trans (finCongr k.2)

/-- The `a`-th element of the `j`-th block, as an element of `𝐩`. -/
def emb (k : Lists n p) (j : Fin n) (a : Fin (k.1 j)) : Fin (p + 1) := (bEq k ⟨j, a⟩).succ

lemma emb_injective (k : Lists n p) (j : Fin n) : Function.Injective (emb k j) := fun a b h => by
  have := (bEq k).injective (Fin.succ_injective _ h)
  simpa using this

/-- The block map `𝐩 → 𝐧`. -/
def blockα (k : Lists n p) : FinPt.of p ⟶ FinPt.of n :=
  ⟨Fin.cases 0 fun i => ((bEq k).symm i).1.succ, rfl⟩

lemma blockα_succ (k : Lists n p) (i : Fin p) :
    (blockα k).toFun i.succ = ((bEq k).symm i).1.succ := rfl

lemma blockα_emb (k : Lists n p) (j : Fin n) (a : Fin (k.1 j)) :
    (blockα k).toFun (emb k j a) = j.succ := by
  rw [emb, blockα_succ, Equiv.symm_apply_apply]

lemma mem_blockList (k : Lists n p) (j : Fin n) (σ : Equiv.Perm (Fin (k.1 j))) (i : Fin (p + 1)) :
    i ∈ List.ofFn (fun a => emb k j (σ a)) ↔ (blockα k).toFun i = j.succ := by
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨a, rfl⟩; exact blockα_emb k j _
  · intro h
    induction i using Fin.cases with
    | zero => exact absurd h.symm (Fin.succ_ne_zero _)
    | succ i =>
      obtain ⟨⟨j', b⟩, rfl⟩ := (bEq k).surjective i
      rw [blockα_succ, Equiv.symm_apply_apply, Fin.succ_inj] at h
      subst h
      exact ⟨σ⁻¹ b, by rw [perm_apply_inv]; rfl⟩

lemma blockList_perm (k : Lists n p) (j : Fin n) (σ : Equiv.Perm (Fin (k.1 j))) :
    (List.ofFn (fun a => emb k j (σ a))).Perm (fibL (blockα k) j) := by
  refine (List.perm_ext_iff_of_nodup ?_ (nodup_fibL _ _)).2 fun i => ?_
  · exact List.nodup_ofFn.2 ((emb_injective k j).comp σ.injective)
  · rw [mem_blockList, mem_fibL]

/-- `H_𝐤 = ∏_j Σ_{k_j}`. -/
abbrev Hk (k : Lists n p) : Type := ∀ j : Fin n, Equiv.Perm (Fin (k.1 j))

/-- The block permutation `σ_h` of `𝐩`: the block sum `h_1 ⊕ ⋯ ⊕ h_n`. -/
def blockPerm (k : Lists n p) (h : Hk k) : Equiv.Perm (Fin p) :=
  (finCongr k.2).permCongr (Equiv.Perm.blockSum k.1 h)

lemma blockPerm_bEq (k : Lists n p) (h : Hk k) (s : Σ j : Fin n, Fin (k.1 j)) :
    blockPerm k h (bEq k s) = bEq k ⟨s.1, h s.1 s.2⟩ := by
  obtain ⟨j, a⟩ := s
  simp [blockPerm, bEq, Equiv.permCongr_apply, Equiv.Perm.blockSum_apply]

lemma blockPerm_mul (k : Lists n p) (h h' : Hk k) :
    blockPerm k (h * h') = blockPerm k h * blockPerm k h' := by
  refine Equiv.ext fun i => ?_
  obtain ⟨s, rfl⟩ := (bEq k).surjective i
  rw [Equiv.Perm.mul_apply, blockPerm_bEq, blockPerm_bEq, blockPerm_bEq]
  rfl

lemma blockPerm_one (k : Lists n p) : blockPerm k 1 = 1 := by
  refine Equiv.ext fun i => ?_
  obtain ⟨s, rfl⟩ := (bEq k).surjective i
  rw [blockPerm_bEq]; rfl

lemma blockPerm_inv (k : Lists n p) (h : Hk k) : (blockPerm k h)⁻¹ = blockPerm k h⁻¹ := by
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← blockPerm_mul, inv_mul_cancel, blockPerm_one]

lemma permFun_emb (k : Lists n p) (h : Hk k) (j : Fin n) (a : Fin (k.1 j)) :
    permFun (blockPerm k h) (emb k j a) = emb k j (h j a) := by
  change (blockPerm k h (bEq k ⟨j, a⟩)).succ = _
  rw [blockPerm_bEq]; rfl

/-! ### `C_𝐤 = ∏_j E(k_j)` -/

/-- **`C_𝐤 = ∏_j E(k_j)`**, the product of the Barratt–Eccles spaces. -/
def Ck (k : Lists n p) : SSet.{0} where
  obj q := ∀ j : Fin n, (barrattEccles.O (k.1 j)).obj q
  map θ := TypeCat.ofHom fun c j => (barrattEccles.O (k.1 j)).map θ (c j)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Barratt–Eccles right action of `H_𝐤` on `C_𝐤`, coordinatewise. -/
def CkAct (k : Lists n p) : Orbit.RAct (Hk k) (Ck k) where
  act c h := fun j => (barrattEccles.str _).act (c j) (h j)
  act_one c := funext fun j => (barrattEccles.str _).act_one (c j)
  act_mul c g h := funext fun j => (barrattEccles.str _).act_mul (c j) (g j) (h j)
  natural _ _ _ := rfl

lemma CkAct_apply (k : Lists n p) {q : SimplexCategoryᵒᵖ} (c : (Ck k).obj q) (h : Hk k)
    (j : Fin n) (t : Fin (q.unop.len + 1)) : (CkAct k).act c h j t = (h j)⁻¹ * c j t := rfl

/-- `C_𝐤 ≅ E H_𝐤 = tup H_𝐤`, swapping the product and tuple coordinates. -/
def Ck_iso_tup (k : Lists n p) : Ck k ≅ tup (Hk k) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun c t j => c j t
      invFun := fun c j t => c t j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

lemma Ck_iso_tup_equivariant (k : Lists n p) :
    Orbit.REquivariant (CkAct k) (Orbit.tupAct (Hk k)) (Ck_iso_tup k).hom := fun _ _ => rfl

/-! ### Block operators -/

/-- The block operator with operations `c`. -/
def dBlk (k : Lists n p) {q : SimplexCategoryᵒᵖ} (c : (Ck k).obj q) :
    DHom q.unop.len (FinPt.of p) (FinPt.of n) :=
  ⟨blockα k, fun j t => ofOpList (blockα k) j (List.ofFn fun a => emb k j (c j t a))
    (blockList_perm k j (c j t))⟩

lemma dBlk_α (k : Lists n p) {q : SimplexCategoryᵒᵖ} (c : (Ck k).obj q) :
    (dBlk k c).α = blockα k := rfl

lemma opList_dBlk (k : Lists n p) {q : SimplexCategoryᵒᵖ} (c : (Ck k).obj q) (j : Fin n)
    (t : Fin (q.unop.len + 1)) :
    opList (dBlk k c).α j ((dBlk k c).ops j t) = List.ofFn fun a => emb k j (c j t a) :=
  opList_ofOpList _ _ _ (blockList_perm k j (c j t))

lemma effS_dBlk (k : Lists n p) {q : SimplexCategoryᵒᵖ} (c : (Ck k).obj q) :
    effS (dBlk k c) = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  rw [mem_effS]
  change (blockα k).toFun i.succ ≠ 0
  rw [blockα_succ]; exact Fin.succ_ne_zero _

lemma dBlk_map (k : Lists n p) {q q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') (c : (Ck k).obj q) :
    (dBlk k c).map θ.unop = dBlk k ((Ck k).map θ c) := by
  refine DHom.ext_opList rfl fun j t => ?_
  exact (opList_dBlk k c j (θ.unop.toOrderHom t)).trans (opList_dBlk k ((Ck k).map θ c) j t).symm

/-- **The stabilizer relation**: `dBlk (c·h) = σ_h^* dBlk c`. -/
lemma dBlk_act (k : Lists n p) {q : SimplexCategoryᵒᵖ} (c : (Ck k).obj q) (h : Hk k) :
    dBlk k ((CkAct k).act c h) = (piLift _ (permPi (blockPerm k h)).hom).comp (dBlk k c) := by
  have hα : blockα k = (permPi (blockPerm k h)).hom ≫ blockα k := by
    refine FinPt.hom_ext fun x => ?_
    induction x using Fin.cases with
    | zero => rfl
    | succ i =>
      change (blockα k).toFun i.succ = (blockα k).toFun (blockPerm k h i).succ
      obtain ⟨s, rfl⟩ := (bEq k).surjective i
      rw [blockα_succ, blockα_succ, blockPerm_bEq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine DHom.ext_opList hα fun j t => ?_
  rw [opList_permComp, opList_dBlk, opList_dBlk, List.map_ofFn]
  congr 1
  funext a
  change emb k j (((h j)⁻¹ * c j t) a) = permFun (blockPerm k h)⁻¹ (emb k j (c j t a))
  rw [blockPerm_inv, permFun_emb]
  rfl

/-- **Comparison of block forms.** If `dBlk_𝐤 c = τ^* dBlk_𝐤' c'`, then `𝐤 = 𝐤'`, and
`τ = σ_h`, `c = c'·h` for some `h ∈ H_𝐤`. -/
theorem dBlk_eq_perm {k k' : Lists n p} {q : SimplexCategoryᵒᵖ} (c : (Ck k).obj q)
    (c' : (Ck k').obj q) (τ : Equiv.Perm (Fin p))
    (he : dBlk k c = (piLift _ (permPi τ).hom).comp (dBlk k' c')) :
    ∃ hk : k = k', ∃ h : Hk k', (hk ▸ c) = (CkAct k').act c' h ∧ τ = blockPerm k' h := by
  have hlist : ∀ j t, List.ofFn (fun a => emb k j (c j t a)) =
      (List.ofFn fun a => emb k' j (c' j t a)).map (permFun τ⁻¹) := by
    intro j t
    have := congrArg (fun f : DHom _ (FinPt.of p) (FinPt.of n) => opList f.α j (f.ops j t)) he
    simp only at this
    rw [opList_dBlk, opList_permComp, opList_dBlk] at this
    exact this
  have hk : k = k' := by
    refine Subtype.ext (funext fun j => ?_)
    have := congrArg List.length (hlist j 0)
    simpa using this
  subst hk
  have hpt : ∀ j t a, emb k j (c j t a) = permFun τ⁻¹ (emb k j (c' j t a)) := by
    intro j t a
    have := congrArg (fun l => l[a.1]?) (hlist j t)
    simp only [List.getElem?_map, List.getElem?_ofFn] at this
    simpa [a.2] using this
  -- `h' = c_0 c'_0⁻¹`
  let h' : Hk k := fun j => c j 0 * (c' j 0)⁻¹
  have hτ : τ⁻¹ = blockPerm k h' := by
    refine Equiv.ext fun i => ?_
    obtain ⟨⟨j, b⟩, rfl⟩ := (bEq k).surjective i
    rw [blockPerm_bEq]
    apply Fin.succ_injective
    change permFun τ⁻¹ (emb k j b) = emb k j (h' j b)
    have := (hpt j 0 ((c' j 0)⁻¹ b)).symm
    rw [perm_apply_inv] at this
    rw [this]
    rfl
  refine ⟨rfl, h'⁻¹, ?_, ?_⟩
  · funext j t
    apply Equiv.ext
    intro a
    apply emb_injective k j
    rw [hpt j t a, hτ, permFun_emb]
    rfl
  · rw [← inv_inv τ, hτ, blockPerm_inv]

/-- **Sorting**: every fully effective operator is a permutation of a block operator. -/
theorem exists_block {q : SimplexCategoryᵒᵖ} (e : DHom q.unop.len (FinPt.of p) (FinPt.of n))
    (he : effS e = Finset.univ) :
    ∃ (k : Lists n p) (τ : Equiv.Perm (Fin p)) (c : (Ck k).obj q),
      e = (piLift _ (permPi τ).hom).comp (dBlk k c) := by
  classical
  have hne : ∀ i : Fin p, e.α.toFun i.succ ≠ 0 := fun i =>
    (mem_effS e i).1 (he ▸ Finset.mem_univ i)
  have hrne : ∀ (j : Fin n) (a : Fin (r e.α j)), refE e.α j a ≠ 0 := by
    intro j a h0
    have : refE e.α j a ∈ fibL e.α j := List.getElem_mem _
    rw [mem_fibL, h0, e.α.map_zero] at this
    exact Fin.succ_ne_zero j this.symm
  let ψf : (Σ j : Fin n, Fin (r e.α j)) → Fin p := fun s => (refE e.α s.1 s.2).pred (hrne _ _)
  have hψs : ∀ s, (ψf s).succ = refE e.α s.1 s.2 := fun s => Fin.succ_pred _ _
  have hψ : Function.Bijective ψf := by
    constructor
    · rintro ⟨j, a⟩ ⟨j', a'⟩ h
      have h1 : refE e.α j a = refE e.α j' a' := by
        have h2 := congrArg Fin.succ h
        rwa [hψs, hψs] at h2
      have hj : j = j' := by
        have m1 : refE e.α j a ∈ fibL e.α j := List.getElem_mem _
        have m2 : refE e.α j' a' ∈ fibL e.α j' := List.getElem_mem _
        rw [mem_fibL] at m1 m2
        exact Fin.succ_injective _ (m1.symm.trans (h1 ▸ m2))
      subst hj
      have := refE_injective e.α j h1
      rw [this]
    · intro i
      let j := (e.α.toFun i.succ).pred (hne i)
      have hmem : i.succ ∈ fibL e.α j := by rw [mem_fibL, Fin.succ_pred]
      obtain ⟨a, ha⟩ := List.getElem_of_mem hmem
      refine ⟨⟨j, ⟨a, ha.1⟩⟩, Fin.succ_injective _ ?_⟩
      rw [hψs]
      exact ha.2
  let ψ : (Σ j : Fin n, Fin (r e.α j)) ≃ Fin p := Equiv.ofBijective ψf hψ
  have hsum : ∑ j, r e.α j = p := by
    have := Fintype.card_congr ψ
    simpa [Fintype.card_sigma] using this
  let k : Lists n p := ⟨fun j => r e.α j, hsum⟩
  let τ : Equiv.Perm (Fin p) := ψ.symm.trans (bEq k)
  have hτinv : ∀ s : Σ j : Fin n, Fin (k.1 j), τ⁻¹ (bEq k s) = ψf s := by
    intro s
    change ψ ((bEq k).symm (bEq k s)) = ψf s
    rw [Equiv.symm_apply_apply]; rfl
  let c : (Ck k).obj q := fun j t => e.ops j t
  refine ⟨k, τ, c, ?_⟩
  have hα : e.α = (permPi τ).hom ≫ blockα k := by
    refine FinPt.hom_ext fun x => ?_
    induction x using Fin.cases with
    | zero => exact e.α.map_zero
    | succ i =>
      change e.α.toFun i.succ = (blockα k).toFun (τ i).succ
      rw [blockα_succ]
      change e.α.toFun i.succ = ((bEq k).symm ((bEq k) (ψ.symm i))).1.succ
      rw [Equiv.symm_apply_apply]
      have hs : refE e.α (ψ.symm i).1 (ψ.symm i).2 = i.succ := by
        rw [← hψs]; congr 1; exact ψ.apply_symm_apply i
      have hm : refE e.α (ψ.symm i).1 (ψ.symm i).2 ∈ fibL e.α (ψ.symm i).1 := List.getElem_mem _
      rw [mem_fibL, hs] at hm
      exact hm
  refine DHom.ext_opList hα fun j t => ?_
  rw [opList_permComp, opList_dBlk, List.map_ofFn]
  change List.ofFn (fun a => refE e.α j (e.ops j t a)) = _
  congr 1
  funext a
  change refE e.α j (e.ops j t a) = permFun τ⁻¹ (bEq k ⟨j, e.ops j t a⟩).succ
  simp only [permFun, Fin.cases_succ]
  rw [hτinv, hψs]

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Blocks
