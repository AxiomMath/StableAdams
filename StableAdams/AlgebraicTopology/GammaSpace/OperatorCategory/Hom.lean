module

public import StableAdams.CategoryTheory.Operad.BarrattEccles
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Barratt–Eccles operator category: hom simplicial sets and composition

Objects are the finite pointed sets `𝐧 = {0, …, n}` (`StableAdams.GammaSpaceHomotopyTheory.FinPt`). In simplicial degree `q`
a morphism `𝐦 → 𝐧` (`DHom q`) is a based map `α` together with, for every nonbase output
`j ∈ {1, …, n}`, an operation in `E(|α⁻¹(j)|)_q` of the Barratt–Eccles operad
(`RelativeCategoryHammocks.barrattEccles`):
`𝒟(m, n)_q = ∐_α ∏_{j=1}^n E(|α⁻¹(j)|)_q`.

* The fiber `α⁻¹(j)` is listed in its reference order, increasing input index (`fibL`,
  `strictMono_refE`); `r α j = |α⁻¹(j)|` (`r_eq_card`).
* An operation `σ ∈ Σ_r` orders its fiber: `opList α j σ` is the fiber listed in the order `σ`.
* Composition substitutes these lists and then expresses the result in the reference order of the
  composite fiber (`opList_comp`): this is the defining property of `DHom.comp`, and `opList` is
  injective (`opList_injective`), so it determines the composite.
-/

open CategoryTheory Opposite Simplicial Equiv

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp

open FinPt RelativeCategoryHammocks RelativeCategoryHammocks.PermList

variable {X Y Z W : FinPt}

/-! ### Fibers in reference order -/

/-- The fiber `α⁻¹(j+1)` over the nonbase element `j+1`, in increasing order. -/
def fibL (α : X ⟶ Y) (j : Fin Y.n) : List X.Elt :=
  (List.finRange (X.n + 1)).filter fun i => decide (α.toFun i = j.succ)

/-- The cardinality `|α⁻¹(j+1)|`. -/
def r (α : X ⟶ Y) (j : Fin Y.n) : ℕ := (fibL α j).length

lemma mem_fibL {α : X ⟶ Y} {j : Fin Y.n} {i : X.Elt} : i ∈ fibL α j ↔ α.toFun i = j.succ := by
  simp [fibL]

lemma nodup_fibL (α : X ⟶ Y) (j : Fin Y.n) : (fibL α j).Nodup :=
  (List.nodup_finRange _).filter _

lemma r_eq_card (α : X ⟶ Y) (j : Fin Y.n) :
    r α j = Fintype.card {i : X.Elt // α.toFun i = j.succ} := by
  rw [Fintype.card_subtype, r, ← List.toFinset_card_of_nodup (nodup_fibL α j)]
  congr 1
  ext i
  simp [fibL]

/-- The reference enumeration of the fiber. -/
def refE (α : X ⟶ Y) (j : Fin Y.n) : Fin (r α j) → X.Elt := (fibL α j).get

/-- **The reference order is increasing input index.** -/
lemma strictMono_refE (α : X ⟶ Y) (j : Fin Y.n) : StrictMono (refE α j) :=
  List.SortedLT.strictMono_get ((List.pairwise_lt_finRange _).filter _).sortedLT

lemma refE_injective (α : X ⟶ Y) (j : Fin Y.n) : Function.Injective (refE α j) :=
  (strictMono_refE α j).injective

/-! ### Operations order their fibers -/

/-- The fiber of `j`, listed in the order given by the operation `σ`. -/
def opList (α : X ⟶ Y) (j : Fin Y.n) (σ : Perm (Fin (r α j))) : List X.Elt :=
  List.ofFn fun a => refE α j (σ a)

lemma opList_perm (α : X ⟶ Y) (j : Fin Y.n) (σ : Perm (Fin (r α j))) :
    (opList α j σ).Perm (fibL α j) := by
  have h1 : opList α j σ = (toList σ).map (refE α j) := by
    rw [opList, toList, List.map_ofFn]
    rfl
  have h2 : (List.finRange (r α j)).map (refE α j) = fibL α j := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_get _
  rw [h1, ← h2]
  exact (toList_perm σ).map _

lemma opList_one (α : X ⟶ Y) (j : Fin Y.n) : opList α j 1 = fibL α j :=
  List.ofFn_get _

lemma opList_injective (α : X ⟶ Y) (j : Fin Y.n) : Function.Injective (opList α j) := by
  intro σ τ h
  have := List.ofFn_injective h
  ext a
  have h' := congrFun this a
  exact congrArg Fin.val (refE_injective α j h')

lemma mem_opList {α : X ⟶ Y} {j : Fin Y.n} {σ : Perm (Fin (r α j))} {i : X.Elt} :
    i ∈ opList α j σ ↔ α.toFun i = j.succ :=
  (opList_perm α j σ).mem_iff.trans mem_fibL

/-- The operation with a given ordering of the fiber. -/
def ofOpList (α : X ⟶ Y) (j : Fin Y.n) (l : List X.Elt) (h : l.Perm (fibL α j)) :
    Perm (Fin (r α j)) :=
  have hlen : l.length = r α j := h.length_eq
  have hmem : ∀ a : Fin (r α j), l[a.1]'(by rw [hlen]; exact a.2) ∈ fibL α j := fun a =>
    h.mem_iff.1 (List.getElem_mem _)
  Equiv.ofBijective (fun a => ⟨(fibL α j).idxOf (l[a.1]'(by rw [hlen]; exact a.2)),
      List.idxOf_lt_length_iff.2 (hmem a)⟩) (by
    refine Finite.injective_iff_bijective.1 fun a b hab => ?_
    have h1 := congrArg Fin.val hab
    simp only at h1
    have h2 := (List.idxOf_inj (hmem a)).1 h1
    have hnd : l.Nodup := h.nodup_iff.2 (nodup_fibL α j)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h2))

lemma opList_ofOpList (α : X ⟶ Y) (j : Fin Y.n) (l : List X.Elt) (h : l.Perm (fibL α j)) :
    opList α j (ofOpList α j l h) = l := by
  have hlen : l.length = r α j := h.length_eq
  apply List.ext_getElem
  · simp [opList, hlen]
  · intro n h1 h2
    simp only [opList, List.getElem_ofFn, refE, ofOpList, Equiv.ofBijective_apply]
    exact List.getElem_idxOf _

/-! ### Substitution of lists -/

/-- The block of an intermediate element `i`: the ordering of the fiber over `i` given by `y`
(empty over the basepoint). -/
def blk (β : X ⟶ Y) (y : ∀ j : Fin Y.n, Perm (Fin (r β j))) (i : Y.Elt) : List X.Elt :=
  if h : i = 0 then [] else opList β (i.pred h) (y (i.pred h))

lemma mem_blk {β : X ⟶ Y} {y : ∀ j : Fin Y.n, Perm (Fin (r β j))} {i : Y.Elt} {x : X.Elt} :
    x ∈ blk β y i ↔ i ≠ 0 ∧ β.toFun x = i := by
  unfold blk
  split_ifs with h
  · simp [h]
  · rw [mem_opList, Fin.succ_pred]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩

lemma nodup_blk (β : X ⟶ Y) (y : ∀ j : Fin Y.n, Perm (Fin (r β j))) (i : Y.Elt) :
    (blk β y i).Nodup := by
  unfold blk
  split_ifs with h
  · exact List.nodup_nil
  · exact (opList_perm _ _ _).nodup_iff.2 (nodup_fibL _ _)

/-- The substituted list: the outer ordering of the fiber of `k`, with every intermediate element
replaced by the ordering of its own fiber. -/
def compList (β : X ⟶ Y) (α : Y ⟶ Z) (y : ∀ j : Fin Y.n, Perm (Fin (r β j))) (k : Fin Z.n)
    (σ : Perm (Fin (r α k))) : List X.Elt :=
  (opList α k σ).flatMap (blk β y)

lemma compList_perm (β : X ⟶ Y) (α : Y ⟶ Z) (y : ∀ j : Fin Y.n, Perm (Fin (r β j)))
    (k : Fin Z.n) (σ : Perm (Fin (r α k))) : (compList β α y k σ).Perm (fibL (β ≫ α) k) := by
  have hnd : (compList β α y k σ).Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => nodup_blk β y i, ?_⟩
    have := (opList_perm α k σ).nodup_iff.2 (nodup_fibL α k)
    refine List.Pairwise.imp (fun {i i'} (hii : i ≠ i') => ?_) this
    intro x hx hx'
    exact hii ((mem_blk.1 hx).2.symm.trans (mem_blk.1 hx').2)
  refine (List.perm_ext_iff_of_nodup hnd (nodup_fibL _ _)).2 fun x => ?_
  rw [mem_fibL, compList, List.mem_flatMap, comp_toFun, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, hx⟩
    rw [(mem_blk.1 hx).2]
    exact mem_opList.1 hi
  · intro hx
    refine ⟨β.toFun x, mem_opList.2 hx, mem_blk.2 ⟨fun h0 => ?_, rfl⟩⟩
    rw [h0, α.map_zero] at hx
    exact Fin.succ_ne_zero k hx.symm

/-! ### Morphisms in simplicial degree `q` -/

/-- A `q`-simplex of `𝒟(X, Y) = ∐_α ∏_j E(|α⁻¹(j)|)`. -/
@[ext]
structure DHom (q : ℕ) (X Y : FinPt) where
  /-- The underlying based map. -/
  α : X ⟶ Y
  /-- An operation of arity `|α⁻¹(j)|` for every nonbase output `j`. -/
  ops : ∀ j : Fin Y.n, Fin (q + 1) → Perm (Fin (r α j))

variable {q : ℕ}

lemma DHom.ext_opList {f g : DHom q X Y} (hα : f.α = g.α)
    (h : ∀ j t, opList f.α j (f.ops j t) = opList g.α j (g.ops j t)) : f = g := by
  obtain ⟨α, x⟩ := f
  obtain ⟨α', x'⟩ := g
  subst hα
  congr
  funext j t
  exact opList_injective _ _ (h j t)

/-- The identity: the identity map with the unit operations. -/
def DHom.id (q : ℕ) (X : FinPt) : DHom q X X := ⟨𝟙 X, fun _ _ => 1⟩

/-- **Composition**: substitute the lists and express the result in the reference order of the
composite fiber, in every coordinate. -/
def DHom.comp (f : DHom q X Y) (g : DHom q Y Z) : DHom q X Z :=
  ⟨f.α ≫ g.α, fun k t => ofOpList (f.α ≫ g.α) k (compList f.α g.α (fun j => f.ops j t) k (g.ops k t))
    (compList_perm f.α g.α (fun j => f.ops j t) k (g.ops k t))⟩

@[simp] lemma DHom.id_α (q : ℕ) (X : FinPt) : (DHom.id q X).α = 𝟙 X := rfl

@[simp] lemma DHom.comp_α (f : DHom q X Y) (g : DHom q Y Z) : (f.comp g).α = f.α ≫ g.α := rfl

/-- **The composition law** (the defining property): the composite orders each composite fiber
by substituting the orderings of the inner fibers into the outer ordering. -/
lemma opList_comp (f : DHom q X Y) (g : DHom q Y Z) (k : Fin Z.n) (t : Fin (q + 1)) :
    opList (f.comp g).α k ((f.comp g).ops k t) =
      (opList g.α k (g.ops k t)).flatMap (blk f.α fun j => f.ops j t) :=
  opList_ofOpList (f.α ≫ g.α) k _ (compList_perm f.α g.α (fun j => f.ops j t) k (g.ops k t))

lemma fibL_id (j : Fin X.n) : fibL (𝟙 X) j = [j.succ] := by
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup_fibL _ _)
    (List.nodup_singleton _)).2 fun i => ?_)
  rw [mem_fibL, List.mem_singleton]
  rfl

lemma opList_id (j : Fin X.n) (t : Fin (q + 1)) :
    opList (DHom.id q X).α j ((DHom.id q X).ops j t) = [j.succ] := by
  change opList (𝟙 X) j 1 = _
  rw [opList_one, fibL_id]

lemma blk_id (i : X.Elt) (h : i ≠ 0) (t : Fin (q + 1)) :
    blk (DHom.id q X).α (fun j => (DHom.id q X).ops j t) i = [i] := by
  unfold blk
  rw [dite_eq_right h, opList_id, Fin.succ_pred]

lemma DHom.id_comp (f : DHom q X Y) : (DHom.id q X).comp f = f := by
  refine DHom.ext_opList (Category.id_comp _) fun k t => ?_
  rw [opList_comp]
  have : ∀ i ∈ opList f.α k (f.ops k t),
      blk (DHom.id q X).α (fun j => (DHom.id q X).ops j t) i = [i] :=
    fun i hi => blk_id i (fun h0 => by
      rw [mem_opList, h0, f.α.map_zero] at hi
      exact Fin.succ_ne_zero k hi.symm) t
  rw [List.flatMap_congr this, List.flatMap_singleton']

lemma DHom.comp_id (f : DHom q X Y) : f.comp (DHom.id q Y) = f := by
  refine DHom.ext_opList (Category.comp_id _) fun k t => ?_
  rw [opList_comp, opList_id, List.flatMap_singleton]
  unfold blk
  rw [dite_eq_right (Fin.succ_ne_zero k)]
  rfl

lemma blk_comp (f : DHom q X Y) (g : DHom q Y Z) (t : Fin (q + 1)) (i : Z.Elt) :
    blk (f.comp g).α (fun j => (f.comp g).ops j t) i =
      (blk g.α (fun j => g.ops j t) i).flatMap (blk f.α fun j => f.ops j t) := by
  unfold blk
  split_ifs with h
  · rfl
  · exact opList_comp f g _ t

lemma DHom.assoc (f : DHom q X Y) (g : DHom q Y Z) (h : DHom q Z W) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  refine DHom.ext_opList (Category.assoc _ _ _) fun k t => ?_
  rw [opList_comp, opList_comp]
  rw [opList_comp, List.flatMap_assoc]
  refine List.flatMap_congr fun i _ => ?_
  exact blk_comp f g t i

/-! ### Simplicial operators -/

/-- A simplicial operator acts on all operations at once. -/
def DHom.map {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (f : DHom q X Y) : DHom q' X Y :=
  ⟨f.α, fun j => (barrattEccles.O (r f.α j)).map θ.op (f.ops j)⟩

/-- The operations of a `q`-simplex are `q`-simplices of the Barratt–Eccles operad. -/
lemma DHom.ops_type (α : X ⟶ Y) (j : Fin Y.n) :
    (Fin (q + 1) → Perm (Fin (r α j))) = (barrattEccles.O (r α j)).obj (op ⦋q⦌) := rfl

@[simp] lemma DHom.map_α {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (f : DHom q X Y) : (f.map θ).α = f.α := rfl

lemma DHom.map_ops {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (f : DHom q X Y) (j : Fin Y.n) (t : Fin (q' + 1)) :
    (f.map θ).ops j t = f.ops j (θ.toOrderHom t) := rfl

/-- **Composition commutes with all simplicial operators.** -/
lemma DHom.map_comp' {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (f : DHom q X Y) (g : DHom q Y Z) :
    (f.comp g).map θ = (f.map θ).comp (g.map θ) := rfl

lemma DHom.map_id' {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) : (DHom.id q X).map θ = DHom.id q' X := rfl

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp
