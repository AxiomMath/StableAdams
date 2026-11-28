module

public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.Degreewise
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison `D R ≅ R T`

For a pointed simplicial set `Z`, the coend
`(D R Z)(𝐧)` (`OperadicCoendMonad.Coend`, `R Z = (𝐧 ↦ Zⁿ)` of `SignedWordHammockDiagram.PiSegal`) is naturally isomorphic to
`(R T Z)(𝐧) = (T Z)ⁿ`:

* `phiSet`: `[d, z] ↦ ([d_j; z|_{α⁻¹(j)}])_j`, the operation of `d` over the output `j` applied
  to the inputs of its fiber (listed in reference order), well defined on the coend
  (`phi_rel`);
* `psiSet`: a tuple of classes, represented canonically, is placed side by side
  (`blockD`, `zb`);
* `DRiso : R ⋙ D ≅ T ⋙ R`, natural in `Z`, the simplicial degree and `𝐧 ∈ Π`;
* compatibility with the units (`DRiso_unit`) and multiplications (`DRiso_mul`).

Universe-general version of
`StableAdams/AlgebraicTopology/GammaSpace/FreeAlgebraMonad/UniverseZero/CoendBijection.lean`: the label universe is `u`.
-/

open CategoryTheory Opposite Simplicial Equiv

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.PermList StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.FinPt
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-! ### Lists and fibers -/

lemma flatMap_ite_singleton {α : Type*} (L : List α) (p : α → Bool) :
    L.flatMap (fun e => if p e then [e] else []) = L.filter p := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    split <;> rfl

lemma flatMap_ite_singleton' {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] :
    L.flatMap (fun e => if p e then [e] else []) = L.filter fun e => decide (p e) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases h : p a <;> simp [h]

lemma list_eq_of_map_eq {α β : Type*} {f : α → β} {P : α → Prop}
    (hf : ∀ x y, P x → P y → f x = f y → x = y) (l₁ l₂ : List α) (h₁ : ∀ x ∈ l₁, P x)
    (h₂ : ∀ x ∈ l₂, P x) (h : l₁.map f = l₂.map f) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with
    | nil => rfl
    | cons => simp at h
  | cons a l₁ ih => cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf a b (h₁ a (by simp)) (h₂ b (by simp)) h.1,
        ih l₂ (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) h.2]

variable {X Y : FinPt}

lemma opList_eq_map (α : X ⟶ Y) (j : Fin Y.n) (σ : Perm (Fin (r α j))) :
    opList α j σ = (toList σ).map (refE α j) := by
  rw [opList, toList, List.map_ofFn]
  rfl

lemma α_refE (α : X ⟶ Y) (j : Fin Y.n) (p : Fin (r α j)) : α.toFun (refE α j p) = j.succ :=
  mem_fibL.1 (List.get_mem _ _)

lemma refE_ne_zero (α : X ⟶ Y) (j : Fin Y.n) (p : Fin (r α j)) : refE α j p ≠ 0 := fun h => by
  have := α_refE α j p
  rw [h, α.map_zero] at this
  exact Fin.succ_ne_zero j this.symm

lemma ne_zero_of_mem_opList {α : X ⟶ Y} {j : Fin Y.n} {σ : Perm (Fin (r α j))} {e : X.Elt}
    (h : e ∈ opList α j σ) : e ≠ 0 := fun h0 => by
  rw [mem_opList, h0, α.map_zero] at h
  exact Fin.succ_ne_zero j h.symm

lemma fibL_of {u : X ⟶ Y} (hu : IsPi u) {i : Fin X.n} {j : Fin Y.n} (h : u.toFun i.succ = j.succ) :
    fibL u j = [i.succ] := by
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup_fibL _ _)
    (List.nodup_singleton _)).2 fun x => ?_)
  rw [mem_fibL, List.mem_singleton]
  constructor
  · intro hx
    exact (isPi_iff_injOn u).1 hu _ _ (hx.trans h.symm) (by rw [hx]; exact Fin.succ_ne_zero j)
  · rintro rfl; exact h

lemma fibL_none {u : X ⟶ Y} {j : Fin Y.n} (h : ¬ ∃ i : Fin X.n, u.toFun i.succ = j.succ) :
    fibL u j = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
  rw [mem_fibL] at hx
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · rw [u.map_zero] at hx; exact Fin.succ_ne_zero j hx.symm
  · exact h ⟨i, hx⟩

lemma blk_succ (β : X ⟶ Y) (y : ∀ j : Fin Y.n, Perm (Fin (r β j))) (j : Fin Y.n) :
    blk β y j.succ = opList β j (y j) := by
  unfold blk
  rw [dite_eq_right (Fin.succ_ne_zero j)]
  have key : ∀ i, i = j → opList β i (y i) = opList β j (y j) := by rintro _ rfl; rfl
  exact key _ (Fin.pred_succ j)

/-- The partial-injection blocks: a nonzero element has its unique preimage or none. -/
lemma blk_piLift_map {u : X ⟶ Y} (hu : IsPi u) (q : ℕ) (t : Fin (q + 1)) {e : Y.Elt}
    (he : e ≠ 0) [Decidable (∃ i : Fin X.n, u.toFun i.succ = e)] :
    (blk (piLift q u).α (fun j => (piLift q u).ops j t) e).map u.toFun =
      if ∃ i : Fin X.n, u.toFun i.succ = e then [e] else [] := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 he
  rw [blk_succ]
  change (opList u j 1).map u.toFun = _
  rw [opList_one]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [fibL_of hu hi]
    simp [hi]
  · rw [fibL_none h]
    rfl

/-! ### Fiber representatives -/

section Fib

variable {S S' : Pointed.{u}} {k : SimplexCategoryᵒᵖ}

/-- The inputs indexed by `𝐦 = {0, …, m}`, with the basepoint at `0`. -/
def zE {N : ℕ} (z : Fin N → S) (e : Fin (N + 1)) : S :=
  if h : e = 0 then S.point else z (e.pred h)

@[simp] lemma zE_zero {N : ℕ} (z : Fin N → S) : zE z 0 = S.point := by simp [zE]

@[simp] lemma zE_succ {N : ℕ} (z : Fin N → S) (i : Fin N) : zE z i.succ = z i := by
  simp [zE, Fin.succ_ne_zero]

lemma zE_comp {N : ℕ} (z : Fin N → S) (f : S → S') (hf : f S.point = S'.point)
    (e : Fin (N + 1)) : zE (fun i => f (z i)) e = f (zE z e) := by
  rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨i, rfl⟩
  · simp [hf]
  · simp

/-- The representative over the output `j`: the operation of `d` at `j` applied to the inputs of
the fiber `α⁻¹(j)` in reference order. -/
def fibRep {X Y : FinPt} (d : DHom k.unop.len X Y) (z : Fin X.n → S) (j : Fin Y.n) : Rep S k :=
  ⟨r d.α j, d.ops j, fun p => zE z (refE d.α j p)⟩

/-- The inputs of a fiber representative are the elements of the fiber. -/
def fibIdx {X Y : FinPt} (d : DHom k.unop.len X Y) (z : Fin X.n → S) (j : Fin Y.n) :
    Fin (fibRep d z j).1 → X.Elt := refE d.α j

lemma fibIdx_injective {X Y : FinPt} (d : DHom k.unop.len X Y) (z : Fin X.n → S)
    (j : Fin Y.n) : Function.Injective (fibIdx d z j) := refE_injective _ _

lemma Ml_fibRep {X Y : FinPt} (d : DHom k.unop.len X Y) (z : Fin X.n → S) (j : Fin Y.n)
    (t : Fin (k.unop.len + 1)) :
    (Ml (fibRep d z j) t).map (fibIdx d z j) =
      (opList d.α j (d.ops j t)).filter fun e => nb (zE z e) := by
  rw [Ml_map (zE z) (fibRep d z j) (fibIdx d z j) rfl t, opList_eq_map]
  rfl

lemma mk_eq_pt_of_Ml_nil (a : Rep S k) (h : ∀ t, Ml a t = []) : mk a = (TPt S k).point :=
  mk_eq_of_emb (Y := Fin a.1) a.2.2 id Fin.elim0 Function.injective_id (fun i => i.elim0) rfl
    (funext fun i => i.elim0) fun t => by rw [h t, Ml_zero (ptRep S k) rfl]; rfl

lemma Ml_nil_of_pt (a : Rep S k) (h : ∀ p, a.2.2 p = S.point) (t : Fin (k.unop.len + 1)) :
    Ml a t = [] :=
  List.filter_eq_nil_iff.2 fun x _ => by simp [h, nb_point]

lemma mk_congr_lab {r : ℕ} {x : Op k r} {z z' : Fin r → S} (h : z = z') :
    mk (S := S) ⟨r, x, z⟩ = mk ⟨r, x, z'⟩ := by rw [h]

end Fib

/-! ### The map `φ : D R Z → R T Z` -/

section Phi

variable {Z : PtSSet.{u}} {k : SimplexCategoryᵒᵖ}

lemma zE_powFun {u : X ⟶ Y} (hu : IsPi u) (z : Fin X.n → Z.obj k) {e : X.Elt}
    (he : u.toFun e ≠ 0) : zE (powFun u z) (u.toFun e) = zE z e := by
  have he0 : e ≠ 0 := fun h => he (by rw [h, u.map_zero])
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 he0
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 he
  rw [← hj, zE_succ, zE_succ, powFun_of hu z hj.symm]

/-- The partial-injection list identity behind `phi_rel`. -/
lemma list_piLift {u : X ⟶ Y} (hu : IsPi u) (q : ℕ) (t : Fin (q + 1)) (z : Fin X.n → Z.obj k)
    (L : List Y.Elt) (hL : ∀ e ∈ L, e ≠ 0) :
    ((L.flatMap (blk (piLift q u).α fun j => (piLift q u).ops j t)).filter
      fun x => nb (zE z x)).map u.toFun =
      L.filter fun e => nb (zE (powFun u z) e) := by
  classical
  rw [List.filter_flatMap, List.map_flatMap, ← flatMap_ite_singleton]
  refine List.flatMap_congr fun e he => ?_
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (hL e he)
  rw [blk_succ]
  change ((opList u j 1).filter _).map u.toFun = _
  rw [opList_one]
  by_cases h : ∃ i : Fin X.n, u.toFun i.succ = j.succ
  · obtain ⟨i, hi⟩ := h
    rw [fibL_of hu hi, zE_succ, powFun_of hu z hi, List.filter_cons, List.filter_nil, zE_succ]
    split <;> simp [hi]
  · rw [fibL_none h, zE_succ, powFun_none u z h, nb_point]
    rfl

/-- **`φ` respects the coend relation.** -/
lemma phi_rel {n m' m : PiCat} (u : m' ⟶ m) (d : DHom k.unop.len m.obj n.obj)
    (z : Fin m'.obj.n → Z.obj k) (j : Fin n.obj.n) :
    mk (fibRep ((piLift _ u.hom).comp d) z j) = mk (fibRep d (powFun u.hom z) j) := by
  obtain ⟨uu, hu⟩ := u
  change mk (fibRep ((piLift _ uu).comp d) z j) = mk (fibRep d (powFun uu z) j)
  have hp : ∀ p, uu.toFun (fibIdx ((piLift _ uu).comp d) z j p) ≠ 0 := fun p h0 => by
    have := α_refE (uu ≫ d.α) j p
    simp only [comp_toFun, Function.comp_apply] at this
    change d.α.toFun (uu.toFun (fibIdx ((piLift _ uu).comp d) z j p)) = _ at this
    rw [h0, d.α.map_zero] at this
    exact Fin.succ_ne_zero j this.symm
  refine mk_eq_of_emb (zE (powFun uu z)) (uu.toFun ∘ fibIdx ((piLift _ uu).comp d) z j)
    (fibIdx d (powFun uu z) j) ?_ (fibIdx_injective _ _ _) ?_ rfl fun t => ?_
  · intro p p' h
    exact fibIdx_injective _ _ _ ((isPi_iff_injOn _).1 hu _ _ h (hp p))
  · funext p
    exact (zE_powFun hu z (hp p)).symm
  · rw [← List.map_map, Ml_fibRep, Ml_fibRep]
    change ((opList ((piLift _ uu).comp d).α j
      (((piLift _ uu).comp d).ops j t)).filter _).map _ = _
    rw [opList_comp]
    exact list_piLift hu _ t z _ fun e he => ne_zero_of_mem_opList he

/-- **`φ`**, degreewise: `[d, z] ↦ ([d_j; z|_{α⁻¹(j)}])_j`. -/
def phiSet {n : PiCat} : DSet (Rfun Z) n k → (Fin n.obj.n → TSet (Z.obj k) k) :=
  DSet.lift (fun _ d z j => mk (fibRep d z j)) fun u d z => funext (phi_rel u d z)

@[simp] lemma phiSet_mk {n m : PiCat} (d : DHom k.unop.len m.obj n.obj)
    (z : Fin m.obj.n → Z.obj k) :
    phiSet (DSet.mk (X := Rfun Z) d z) = fun j => mk (fibRep d z j) := rfl

lemma phiSet_pt (n : PiCat) : phiSet (DSet.pt (X := Rfun Z) n k) = fun _ => (TPt (Z.obj k) k).point := by
  funext j
  refine mk_eq_pt_of_Ml_nil _ (Ml_nil_of_pt _ fun p => ?_)
  change zE _ _ = _
  unfold zE
  rw [dite_eq_left (Subsingleton.elim (α := Fin 1) _ _)]

/-! ### The inverse `ψ` -/

/-- The block map `𝐍 → 𝐧`, `N = Σ_j r_j`, sending block `j` to `j`. -/
def bα {n : FinPt} (b : Fin n.n → Rep (Z.obj k) k) : FinPt.of (∑ j, (b j).1) ⟶ n :=
  ⟨fun e => if h : e = 0 then 0 else (finSigmaFinEquiv.symm (e.pred h)).1.succ, by simp⟩

lemma bα_succ {n : FinPt} (b : Fin n.n → Rep (Z.obj k) k) (c : Fin (∑ j, (b j).1)) :
    (bα b).toFun c.succ = (finSigmaFinEquiv.symm c).1.succ := by
  simp [bα, Fin.succ_ne_zero]

/-- The fiber of `j` in the order of coordinate `t` of the `j`-th operation. -/
def blockList {n : FinPt} (b : Fin n.n → Rep (Z.obj k) k) (j : Fin n.n)
    (t : Fin (k.unop.len + 1)) : List (FinPt.of (∑ j, (b j).1)).Elt :=
  (toList ((b j).2.1 t)).map fun i => (finSigmaFinEquiv (⟨j, i⟩ : Σ j, Fin (b j).1)).succ

lemma blockList_perm {n : FinPt} (b : Fin n.n → Rep (Z.obj k) k) (j : Fin n.n)
    (t : Fin (k.unop.len + 1)) : (blockList b j t).Perm (fibL (bα b) j) := by
  have hnd : (blockList b j t).Nodup :=
    ((toList_perm _).nodup_iff.2 (List.nodup_finRange _)).map
      fun i i' h => by simpa using h
  refine (List.perm_ext_iff_of_nodup hnd (nodup_fibL _ _)).2 fun e => ?_
  rw [mem_fibL (α := bα b), blockList, List.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    rw [bα_succ, Equiv.symm_apply_apply]
  · intro he
    have he0 : e ≠ 0 := fun h => by
      rw [h, (bα b).map_zero] at he; exact Fin.succ_ne_zero j he.symm
    obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 he0
    rw [bα_succ, Fin.succ_inj] at he
    obtain ⟨⟨j', i⟩, hc⟩ : ∃ p, finSigmaFinEquiv.symm c = p := ⟨_, rfl⟩
    rw [hc] at he
    simp only at he
    subst he
    refine ⟨i, (toList_perm _).mem_iff.2 (List.mem_finRange _), ?_⟩
    rw [← hc, Equiv.apply_symm_apply]

/-- The block operator `𝐍 → 𝐧`, whose operation over `j` is that of the `j`-th
representative. -/
def blockD {n : FinPt} (b : Fin n.n → Rep (Z.obj k) k) :
    DHom k.unop.len (FinPt.of (∑ j, (b j).1)) n :=
  ⟨bα b, fun j t => ofOpList (bα b) j (blockList b j t) (blockList_perm b j t)⟩

/-- The concatenated inputs. -/
def zb {n : FinPt} (b : Fin n.n → Rep (Z.obj k) k) : Fin (∑ j, (b j).1) → Z.obj k :=
  fun c => (b (finSigmaFinEquiv.symm c).1).2.2 (finSigmaFinEquiv.symm c).2

/-- **`ψ`**, degreewise: canonical representatives placed side by side. -/
def psiSet {n : PiCat} (w : Fin n.obj.n → TSet (Z.obj k) k) : DSet (Rfun Z) n k :=
  DSet.mk (X := Rfun Z) (m := P (∑ j, (canT (w j)).1)) (blockD fun j => canT (w j))
    (zb fun j => canT (w j))

/-- The fiber representatives of a block operator are the blocks. -/
lemma mk_fibRep_blockD {n : FinPt} (b : Fin n.n → Rep (Z.obj k) k) (j : Fin n.n) :
    mk (fibRep (blockD b) (zb b) j) = mk (b j) := by
  have hzb : (b j).2.2 = zE (zb b) ∘ fun i => (finSigmaFinEquiv (⟨j, i⟩ : Σ j, Fin (b j).1)).succ := by
    funext i
    simp only [Function.comp_apply, zE_succ]
    change _ = (fun p : Σ j, Fin (b j).1 => (b p.1).2.2 p.2)
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, i⟩))
    rw [Equiv.symm_apply_apply]
  refine mk_eq_of_emb (zE (zb b)) (fibIdx (blockD b) (zb b) j)
    (fun i => (finSigmaFinEquiv (⟨j, i⟩ : Σ j, Fin (b j).1)).succ) (fibIdx_injective _ _ _)
    (fun i i' h => by simpa using h) rfl hzb fun t => ?_
  rw [Ml_fibRep, Ml_map _ (b j) _ hzb]
  change ((opList (bα b) j (ofOpList (bα b) j (blockList b j t) (blockList_perm b j t))).filter
    _) = _
  rw [opList_ofOpList]
  rfl

theorem phi_psi {n : PiCat} (w : Fin n.obj.n → TSet (Z.obj k) k) : phiSet (psiSet w) = w := by
  funext j
  exact (mk_fibRep_blockD _ j).trans (mk_canT _)

/-! #### `ψ ∘ φ = 1` -/

section PsiPhi

variable {n m : PiCat} (d : DHom k.unop.len m.obj n.obj) (z : Fin m.obj.n → Z.obj k)

/-- The canonical fiber representatives. -/
abbrev cb : Fin n.obj.n → Rep (Z.obj k) k := fun j => can (fibRep d z j)

/-- The position in `𝐦` of an input of a canonical fiber representative. -/
def Hpos (p : Σ j, Fin (cb d z j).1) : m.obj.Elt := fibIdx d z p.1 (gcan (fibRep d z p.1) p.2)

lemma α_fibIdx (j : Fin n.obj.n) (p : Fin (fibRep d z j).1) :
    d.α.toFun (fibIdx d z j p) = j.succ := α_refE _ _ _

lemma Hpos_injective : Function.Injective (Hpos d z) := by
  rintro ⟨j, i⟩ ⟨j', i'⟩ h
  have hj : j = j' := by
    have h1 := α_fibIdx d z j (gcan _ i)
    have h2 := α_fibIdx d z j' (gcan _ i')
    unfold Hpos at h
    simp only at h
    rw [h] at h1
    exact Fin.succ_injective _ (h1.symm.trans h2)
  subst hj
  unfold Hpos at h
  simp only at h
  rw [gcan_injective _ (fibIdx_injective _ _ _ h)]

/-- The inclusion `𝐍 → 𝐦` of the non-basepoint fiber inputs. -/
def uHom : FinPt.of (∑ j, (cb d z j).1) ⟶ m.obj :=
  ⟨fun e => if h : e = 0 then 0 else Hpos d z (finSigmaFinEquiv.symm (e.pred h)), by simp⟩

lemma uHom_succ (c : Fin (∑ j, (cb d z j).1)) :
    (uHom d z).toFun c.succ = Hpos d z (finSigmaFinEquiv.symm c) := by
  simp [uHom, Fin.succ_ne_zero]

lemma uHom_succ_ne_zero (c : Fin (∑ j, (cb d z j).1)) : (uHom d z).toFun c.succ ≠ 0 := by
  rw [uHom_succ]; exact refE_ne_zero _ _ _

lemma isPi_uHom : IsPi (uHom d z) := by
  rw [isPi_iff_injOn]
  intro x y h hx
  have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0, (uHom d z).map_zero])
  have hy0 : y ≠ 0 := fun h0 => hx (by rw [h, h0, (uHom d z).map_zero])
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hx0
  obtain ⟨c', rfl⟩ := Fin.exists_succ_eq.2 hy0
  rw [uHom_succ, uHom_succ] at h
  rw [finSigmaFinEquiv.symm.injective (Hpos_injective d z h)]

/-- `u` as a map of `Π`. -/
def uPi : P (∑ j, (cb d z j).1) ⟶ m := ⟨uHom d z, isPi_uHom d z⟩

lemma nb_Hpos (p : Σ j, Fin (cb d z j).1) : nb (zE z (Hpos d z p)) = true := by
  have := nb_can (fibRep d z p.1) p.2
  rw [can_z] at this
  exact this

/-- **The image of `u` is the set of non-basepoint fiber inputs.** -/
lemma mem_range_uHom {j : Fin n.obj.n} {e : m.obj.Elt} (he : d.α.toFun e = j.succ) :
    (∃ c : Fin (∑ j, (cb d z j).1), (uHom d z).toFun c.succ = e) ↔ nb (zE z e) = true := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [uHom_succ]
    exact nb_Hpos d z _
  · intro hnb
    have hmem : e ∈ fibL d.α j := mem_fibL.2 he
    set p0 : Fin (fibRep d z j).1 := ⟨(fibL d.α j).idxOf e, List.idxOf_lt_length_of_mem hmem⟩
    have hp0 : fibIdx d z j p0 = e := List.getElem_idxOf _
    have hp0M : p0 ∈ Ml (fibRep d z j) 0 := by
      refine List.mem_filter.2 ⟨(toList_perm _).mem_iff.2 (List.mem_finRange _), ?_⟩
      change nb (zE z (fibIdx d z j p0)) = true
      rw [hp0]; exact hnb
    set i0 : Fin (cb d z j).1 := ⟨(Ml (fibRep d z j) 0).idxOf p0, by
      rw [len_can]; exact List.idxOf_lt_length_of_mem hp0M⟩
    have hi0 : gcan (fibRep d z j) i0 = p0 := List.getElem_idxOf _
    refine ⟨finSigmaFinEquiv ⟨j, i0⟩, ?_⟩
    rw [uHom_succ, Equiv.symm_apply_apply]
    change fibIdx d z j (gcan _ i0) = e
    rw [hi0, hp0]

lemma zb_cb (c : Fin (∑ j, (cb d z j).1)) : zb (cb d z) c = zE z ((uHom d z).toFun c.succ) := by
  rw [uHom_succ]
  change (fun p : Σ j, Fin (cb d z j).1 => (cb d z p.1).2.2 p.2) (finSigmaFinEquiv.symm c) = _
  generalize finSigmaFinEquiv.symm c = p
  change (can (fibRep d z p.1)).2.2 p.2 = _
  rw [can_z]
  rfl

/-- **`u ∘ d` is the block operator of the canonical fiber representatives.** -/
lemma piLift_uHom_comp :
    (piLift _ (uHom d z)).comp d = blockD (Z := Z) (k := k) (n := n.obj) (cb d z) := by
  classical
  refine DHom.ext_opList ?_ fun j t => ?_
  · refine FinPt.hom_ext fun e => ?_
    rcases Fin.eq_zero_or_eq_succ e with rfl | ⟨c, rfl⟩
    · simp
    · change d.α.toFun ((uHom d z).toFun c.succ) = (bα (cb d z)).toFun c.succ
      rw [uHom_succ, bα_succ]
      exact α_refE _ _ _
  · rw [opList_comp]
    change _ = opList (bα (cb d z)) j
      (ofOpList (bα (cb d z)) j (blockList (cb d z) j t) (blockList_perm _ j t))
    rw [opList_ofOpList]
    refine list_eq_of_map_eq (f := (uHom d z).toFun) (P := fun x => (uHom d z).toFun x ≠ 0)
      (fun x y _ hy hxy => (isPi_iff_injOn _).1 (isPi_uHom d z) _ _ hxy (hxy ▸ hy)) _ _ ?_ ?_ ?_
    · intro x hx
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
      have he0 := ne_zero_of_mem_opList he
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 he0
      rw [blk_succ] at hx
      change x ∈ opList (uHom d z) j' 1 at hx
      rw [mem_opList] at hx
      rw [hx]; exact Fin.succ_ne_zero _
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      exact uHom_succ_ne_zero d z _
    · rw [List.map_flatMap]
      rw [List.flatMap_congr fun e he => blk_piLift_map (isPi_uHom d z) _ t
        (ne_zero_of_mem_opList he)]
      rw [flatMap_ite_singleton']
      have e1 : (blockList (cb d z) j t).map (uHom d z).toFun =
          ((toList ((cb d z j).2.1 t)).map (gcan (fibRep d z j))).map (fibIdx d z j) := by
        simp only [blockList, List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, uHom_succ, Equiv.symm_apply_apply]
        rfl
      rw [e1, can_list, Ml_fibRep]
      refine List.filter_congr fun e he => ?_
      have := mem_range_uHom d z (mem_opList.1 he)
      by_cases h : nb (zE z e) = true
      · simp [h, this.2 h]
      · simp only [Bool.not_eq_true] at h
        simp [h, mt this.1 (by simp [h])]

/-- The idempotent of `Π` killing the inputs outside all fibers. -/
def vHom : m.obj ⟶ m.obj :=
  ⟨fun e => if d.α.toFun e = 0 then 0 else e, by simp⟩

lemma isPi_vHom : IsPi (vHom d) := by
  rw [isPi_iff_injOn]
  intro x y h hx
  simp only [vHom] at h hx
  by_cases h1 : d.α.toFun x = 0
  · rw [ite_eq_left h1] at hx; exact absurd rfl hx
  · by_cases h2 : d.α.toFun y = 0
    · rw [ite_eq_right h1, ite_eq_left h2] at h; rw [ite_eq_right h1] at hx; exact absurd h hx
    · rwa [ite_eq_right h1, ite_eq_right h2] at h

lemma piLift_vHom_comp : (piLift _ (vHom d)).comp d = d := by
  refine DHom.ext_opList ?_ fun j t => ?_
  · refine FinPt.hom_ext fun e => ?_
    change d.α.toFun ((vHom d).toFun e) = d.α.toFun e
    simp only [vHom]
    split_ifs with h
    · rw [h, d.α.map_zero]
    · rfl
  · rw [opList_comp]
    conv_rhs => rw [← List.flatMap_singleton' (opList d.α j (d.ops j t))]
    refine List.flatMap_congr fun e he => ?_
    have he0 := ne_zero_of_mem_opList he
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 he0
    have hα : d.α.toFun i.succ ≠ 0 := by rw [mem_opList.1 he]; exact Fin.succ_ne_zero _
    have hv : (vHom d).toFun i.succ = i.succ := by simp [vHom, hα]
    obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.2 (show i.succ ≠ 0 from Fin.succ_ne_zero i)
    rw [show i.succ = i.succ from rfl, blk_succ]
    change opList (vHom d) i 1 = [i.succ]
    rw [opList_one, fibL_of (isPi_vHom d) hv]

/-- `v` as a map of `Π`. -/
def vPi : m ⟶ m := ⟨vHom d, isPi_vHom d⟩

lemma powFun_u_eq :
    powFun (Z := Z) (k := k) (uHom d z) (zb (cb d z)) = powFun (vHom d) z := by
  classical
  funext i
  by_cases hi : ∃ c : Fin (∑ j, (cb d z j).1), (uHom d z).toFun c.succ = i.succ
  · obtain ⟨c, hc⟩ := hi
    rw [powFun_of (isPi_uHom d z) _ hc, zb_cb, hc, zE_succ]
    have hα : d.α.toFun i.succ ≠ 0 := by
      rw [← hc, uHom_succ]; unfold Hpos; rw [α_fibIdx]; exact Fin.succ_ne_zero _
    exact (powFun_of (isPi_vHom d) z (show (vHom d).toFun i.succ = i.succ by
      simp [vHom, hα])).symm
  · rw [powFun_none (uHom d z) (zb (cb d z)) hi]
    by_cases hα : d.α.toFun i.succ = 0
    · refine (powFun_none _ _ fun ⟨i', hi'⟩ => ?_).symm
      simp only [vHom] at hi'
      split_ifs at hi' with h'
      · exact Fin.succ_ne_zero i hi'.symm
      · rw [Fin.succ_inj] at hi'; subst hi'; exact h' hα
    · rw [powFun_of (isPi_vHom d) z (show (vHom d).toFun i.succ = i.succ by simp [vHom, hα])]
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hα
      have := (mem_range_uHom d z hj.symm).not.1 hi
      rw [zE_succ] at this
      simp only [nb, decide_eq_true_eq, not_not] at this
      exact this.symm

theorem psi_phi : psiSet (phiSet (DSet.mk (X := Rfun Z) d z)) = DSet.mk d z := by
  change DSet.mk (X := Rfun Z) (m := P (∑ j, (cb d z j).1)) (blockD (cb d z)) (zb (cb d z)) = _
  rw [← piLift_uHom_comp d z]
  refine (DSet.mk_rel (X := Rfun Z) (uPi d z) d (zb (cb d z))).trans ?_
  change DSet.mk (X := Rfun Z) d (powFun (uHom d z) (zb (cb d z))) = _
  rw [powFun_u_eq]
  conv_rhs => rw [← piLift_vHom_comp d]
  exact (DSet.mk_rel (X := Rfun Z) (vPi d) d z).symm

end PsiPhi

/-- **The degreewise bijection** `(D R Z)(𝐧)_k ≃ ((T Z)_k)ⁿ`. -/
def phiEquiv (n : PiCat) : DSet (Rfun Z) n k ≃ (Fin n.obj.n → TSet (Z.obj k) k) where
  toFun := phiSet
  invFun := psiSet
  left_inv := DSet.ind fun _ d z => psi_phi d z
  right_inv := phi_psi

end Phi

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

end
