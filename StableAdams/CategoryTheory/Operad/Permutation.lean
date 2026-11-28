module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The permutation set operad

The symmetric set operad with
`O(r) = Σ_r`, a permutation viewed as the ordered list `List.ofFn σ = [σ 0, …, σ (r-1)]` of the
input labels.

* Block labels: the inputs of the `a`-th block of a substitution with block sizes `n` are labelled
  by `finSigmaFinEquiv ⟨a, i⟩`, consecutively (`enum`).
* `SetOperad.Str O`: a unital symmetric operad structure on a family `O : ℕ → Type u` (right
  `Σ_r`-actions, substitution `comp n x y : O (∑ a, n a)`, unit, associativity, two unit laws,
  the two equivariance laws with the block permutations `blockPerm`, `blockSum`).
* `permStr : SetOperad.Str (fun r => Equiv.Perm (Fin r))`: relabeling `x · τ = τ⁻¹ * x`
  (the list `(ofFn x).map τ⁻¹`), substitution replacing each letter `a` of the outer list by the
  ordered list of the inputs of block `a` (`toList_comp`).
* `SetOperad.Str.pi`: the pointwise power of a structure (used degreewise for `(Σ_r)^{q+1}`).
-/

open Equiv

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

/-! ### Block labels and the enumeration lemma -/

section Enum

/-- `(finRange k).flatMap` of consecutive blocks, valued in `ℕ`. -/
private lemma enum_val : ∀ (k : ℕ) (n : Fin k → ℕ),
    (List.finRange k).flatMap (fun a => (List.range (n a)).map
        (fun i => (∑ j : Fin a, n (Fin.castLE a.2.le j)) + i)) =
      List.range (∑ a, n a)
  | 0, n => by simp
  | k + 1, n => by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, Fin.sum_univ_castSucc,
      List.range_add, ← enum_val k (fun a => n a.castSucc)]
    simp only [List.flatMap_singleton, Fin.val_last, Fin.val_castSucc]
    congr 1

/-- **Enumeration**: listing the blocks in order, each block in order, enumerates `Fin (∑ n)`. -/
theorem enum (k : ℕ) (n : Fin k → ℕ) :
    (List.finRange k).flatMap
        (fun a => (List.finRange (n a)).map (fun i => finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a)))) =
      List.finRange (∑ a, n a) := by
  apply List.map_injective_iff.2 Fin.val_injective
  rw [List.map_flatMap, List.map_coe_finRange_eq_range, ← enum_val k n]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp

/-- Two `flatMap`s over the same list with blocks of equal lengths agree blockwise. -/
lemma flatMap_eq_blockwise {α β : Type*} :
    ∀ (l : List α) (f g : α → List β), (∀ a ∈ l, (f a).length = (g a).length) →
      l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a
  | [], _, _, _, _, _, h => by simp at h
  | b :: l, f, g, hl, h, a, ha => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (hl b (by simp))
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1
    · exact flatMap_eq_blockwise l f g (fun a ha => hl a (by simp [ha])) h2 a ha

lemma map_finRange_injective {β : Type*} {p : ℕ} {f g : Fin p → β}
    (h : (List.finRange p).map f = (List.finRange p).map g) : f = g := by
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map] at h
  exact List.ofFn_injective h

lemma map_cast_finRange {a b : ℕ} (h : a = b) :
    (List.finRange a).map (Fin.cast h) = List.finRange b := by
  subst h; simp

/-- The arity identity for iterated substitution. -/
lemma sum_sigma_fin {k : ℕ} (n : Fin k → ℕ) (m : Fin (∑ a, n a) → ℕ) :
    ∑ c, m c = ∑ a, ∑ i : Fin (n a), m (finSigmaFinEquiv ⟨a, i⟩) := by
  rw [← Fintype.sum_sigma (fun (x : Σ a, Fin (n a)) => m (finSigmaFinEquiv x))]
  exact (Fintype.sum_equiv finSigmaFinEquiv _ _ (fun _ => rfl)).symm

/-- **Reassociation of block labels.** -/
theorem finSigmaFinEquiv_assoc {k : ℕ} (n : Fin k → ℕ) (m : Fin (∑ a, n a) → ℕ) (a : Fin k)
    (i : Fin (n a)) (l : Fin (m (finSigmaFinEquiv ⟨a, i⟩))) :
    Fin.cast (sum_sigma_fin n m)
        (finSigmaFinEquiv (⟨finSigmaFinEquiv ⟨a, i⟩, l⟩ : Σ c, Fin (m c))) =
      finSigmaFinEquiv (⟨a, finSigmaFinEquiv (⟨i, l⟩ : Σ i, Fin (m (finSigmaFinEquiv ⟨a, i⟩)))⟩ :
        Σ a, Fin (∑ i : Fin (n a), m (finSigmaFinEquiv ⟨a, i⟩))) := by
  set M : Fin k → ℕ := fun a => ∑ i : Fin (n a), m (finSigmaFinEquiv ⟨a, i⟩)
  have hL : (List.finRange (∑ c, m c)).map (Fin.cast (sum_sigma_fin n m)) =
      List.finRange (∑ a, M a) := map_cast_finRange _
  rw [← enum _ m, ← enum k n, List.flatMap_assoc, List.map_flatMap, ← enum k M] at hL
  have hblock := flatMap_eq_blockwise _ _ _ ?_ hL a (List.mem_finRange a)
  · simp only [List.flatMap_map, List.map_flatMap, List.map_map] at hblock
    rw [← enum (n a) (fun i => m (finSigmaFinEquiv ⟨a, i⟩)), List.map_flatMap] at hblock
    have hinner := flatMap_eq_blockwise _ _ _ (fun _ _ => by simp) hblock i (List.mem_finRange i)
    simp only [List.map_map] at hinner
    exact congrFun (map_finRange_injective hinner) l
  · intro b _
    simp only [List.flatMap_map, List.map_flatMap, List.length_map, List.length_finRange]
    rw [← List.length_finRange (n := M b),
      ← enum (n b) (fun i => m (finSigmaFinEquiv ⟨b, i⟩))]
    simp [List.length_flatMap]

end Enum

/-! ### Symmetric set operads -/

namespace SetOperad

/-- Transport along an equality of arities. -/
def castArity {O : ℕ → Type u} {r r' : ℕ} (h : r = r') (x : O r) : O r' := h ▸ x

@[simp] lemma castArity_rfl {O : ℕ → Type u} {r : ℕ} (x : O r) : castArity (O := O) rfl x = x := rfl

/-- The arity identity `∑ a, n (σ⁻¹ a) = ∑ a, n a`. -/
lemma sum_perm {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) : ∑ a, n (σ.symm a) = ∑ a, n a :=
  Equiv.sum_comp σ.symm n

/-- The block permutation `σ⟨n₀, …, n_{k-1}⟩` moving whole blocks according to `σ`; its inverse
sends the label `i` of the `a`-th block for the sizes `n ∘ σ⁻¹` to the label `i` of the
`σ⁻¹ a`-th block for the sizes `n` (`blockPerm_symm_apply`). -/
def blockPerm {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) : Perm (Fin (∑ a, n a)) :=
  ((finCongr (sum_perm σ n)).symm.trans (finSigmaFinEquiv.symm.trans
    ((Equiv.sigmaCongrLeft (β := fun b => Fin (n b)) σ.symm).trans finSigmaFinEquiv))).symm

lemma blockPerm_symm_apply {k : ℕ} (σ : Perm (Fin k)) (n : Fin k → ℕ) (a : Fin k)
    (i : Fin (n (σ.symm a))) :
    (blockPerm σ n).symm (Fin.cast (sum_perm σ n)
        (finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n (σ.symm a))))) =
      finSigmaFinEquiv (⟨σ.symm a, i⟩ : Σ b, Fin (n b)) := by
  simp [blockPerm]

/-- The block sum `τ₀ ⊕ ⋯ ⊕ τ_{k-1}` acting inside each block. -/
def blockSum {k : ℕ} (n : Fin k → ℕ) (τ : ∀ a, Perm (Fin (n a))) : Perm (Fin (∑ a, n a)) :=
  (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight τ)).trans finSigmaFinEquiv

lemma blockSum_symm_apply {k : ℕ} (n : Fin k → ℕ) (τ : ∀ a, Perm (Fin (n a))) (a : Fin k)
    (i : Fin (n a)) :
    (blockSum n τ).symm (finSigmaFinEquiv (⟨a, i⟩ : Σ a, Fin (n a))) =
      finSigmaFinEquiv (⟨a, (τ a).symm i⟩ : Σ a, Fin (n a)) := by
  simp [blockSum, Equiv.sigmaCongrRight]

/-- A unital symmetric operad structure on a family of types `O : ℕ → Type u`. -/
structure Str (O : ℕ → Type u) where
  /-- The right action of `Σ_r` on `O r`. -/
  act : ∀ {r : ℕ}, O r → Perm (Fin r) → O r
  act_one : ∀ {r : ℕ} (x : O r), act x 1 = x
  act_mul : ∀ {r : ℕ} (x : O r) (σ τ : Perm (Fin r)), act x (σ * τ) = act (act x σ) τ
  /-- Substitution `γ(x; y₀, …, y_{k-1})`. -/
  comp : ∀ {k : ℕ} (n : Fin k → ℕ), O k → (∀ a, O (n a)) → O (∑ a, n a)
  /-- The unit. -/
  unit : O 1
  unit_comp : ∀ (n : Fin 1 → ℕ) (y : ∀ a, O (n a)),
    comp n unit y = castArity (Fin.sum_univ_one n).symm (y 0)
  comp_unit : ∀ {k : ℕ} (x : O k),
    comp (fun _ => 1) x (fun _ => unit) = castArity (by simp) x
  assoc : ∀ {k : ℕ} (n : Fin k → ℕ) (m : Fin (∑ a, n a) → ℕ) (x : O k) (y : ∀ a, O (n a))
    (z : ∀ c, O (m c)),
    castArity (sum_sigma_fin n m) (comp m (comp n x y) z) =
      comp (fun a => ∑ i : Fin (n a), m (finSigmaFinEquiv ⟨a, i⟩)) x
        (fun a => comp (fun i => m (finSigmaFinEquiv ⟨a, i⟩)) (y a)
          (fun i => z (finSigmaFinEquiv ⟨a, i⟩)))
  equivariance_outer : ∀ {k : ℕ} (n : Fin k → ℕ) (x : O k) (σ : Perm (Fin k))
    (y : ∀ a, O (n a)),
    comp n (act x σ) y =
      act (castArity (sum_perm σ n) (comp (fun a => n (σ.symm a)) x (fun a => y (σ.symm a))))
        (blockPerm σ n)
  equivariance_inner : ∀ {k : ℕ} (n : Fin k → ℕ) (x : O k) (y : ∀ a, O (n a))
    (τ : ∀ a, Perm (Fin (n a))),
    comp n x (fun a => act (y a) (τ a)) = act (comp n x y) (blockSum n τ)

end SetOperad

/-! ### Permutations as ordered lists -/

namespace PermList

/-- The ordered list of input labels of a permutation. -/
def toList {r : ℕ} (σ : Perm (Fin r)) : List (Fin r) := List.ofFn σ

lemma toList_injective {r : ℕ} : Function.Injective (toList (r := r)) := fun _ _ h =>
  Equiv.coe_fn_injective (List.ofFn_injective h)

lemma toList_perm {r : ℕ} (σ : Perm (Fin r)) : (toList σ).Perm (List.finRange r) :=
  (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 σ.injective) (List.nodup_finRange r)).2
    fun a => by simpa using ⟨σ.symm a, by simp⟩

/-- The permutation with a given ordered list of labels. -/
def ofList {N : ℕ} (l : List (Fin N)) (h : l.Perm (List.finRange N)) : Perm (Fin N) :=
  Equiv.ofBijective (fun i => l[i.1]'(by rw [h.length_eq]; simp)) (by
    refine Finite.injective_iff_bijective.1 ?_
    intro i j hij
    have hnd : l.Nodup := h.nodup_iff.2 (List.nodup_finRange N)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij))

@[simp] lemma toList_ofList {N : ℕ} (l : List (Fin N)) (h : l.Perm (List.finRange N)) :
    toList (ofList l h) = l := by
  apply List.ext_getElem
  · simp [toList, h.length_eq]
  · intro i _ _
    simp [toList, ofList]

@[simp] lemma toList_mul {r : ℕ} (σ τ : Perm (Fin r)) : toList (σ * τ) = (toList τ).map σ := by
  simp [toList, List.map_ofFn]

@[simp] lemma toList_one {r : ℕ} : toList (1 : Perm (Fin r)) = List.finRange r := by
  simp [toList, List.ofFn_eq_map]

lemma toList_castArity {r r' : ℕ} (h : r = r') (σ : Perm (Fin r)) :
    toList (SetOperad.castArity (O := fun r => Perm (Fin r)) h σ) = (toList σ).map (Fin.cast h) := by
  subst h; simp [toList]

lemma finRange_one' : List.finRange 1 = [0] := rfl

end PermList

open PermList SetOperad

/-- The substituted list: each letter `a` of the outer list is replaced by the ordered list of the
inputs of block `a`. -/
def substList {k : ℕ} (n : Fin k → ℕ) (σ : Perm (Fin k)) (τ : ∀ a, Perm (Fin (n a))) :
    List (Fin (∑ a, n a)) :=
  (toList σ).flatMap (fun a => (toList (τ a)).map (fun i => finSigmaFinEquiv ⟨a, i⟩))

lemma substList_perm {k : ℕ} (n : Fin k → ℕ) (σ : Perm (Fin k)) (τ : ∀ a, Perm (Fin (n a))) :
    (substList n σ τ).Perm (List.finRange (∑ a, n a)) := by
  rw [← enum k n]
  exact ((toList_perm σ).flatMap_right _).trans
    (List.Perm.flatMap_left _ fun a _ => (toList_perm (τ a)).map _)

/-- Substitution of permutations. -/
def permComp {k : ℕ} (n : Fin k → ℕ) (σ : Perm (Fin k)) (τ : ∀ a, Perm (Fin (n a))) :
    Perm (Fin (∑ a, n a)) :=
  ofList (substList n σ τ) (substList_perm n σ τ)

@[simp] lemma toList_permComp {k : ℕ} (n : Fin k → ℕ) (σ : Perm (Fin k))
    (τ : ∀ a, Perm (Fin (n a))) :
    toList (permComp n σ τ) =
      (toList σ).flatMap (fun a => (toList (τ a)).map (fun i => finSigmaFinEquiv ⟨a, i⟩)) :=
  toList_ofList _ _

/-- **The permutation operad** `Σ_*`: relabeling right action `x · τ = τ⁻¹ * x` and list
substitution. -/
def permStr : SetOperad.Str (fun r => Perm (Fin r)) where
  act x τ := τ⁻¹ * x
  act_one x := by simp
  act_mul x σ τ := by simp [mul_assoc]
  comp n σ τ := permComp n σ τ
  unit := 1
  unit_comp n y := by
    apply toList_injective
    rw [toList_permComp, toList_castArity, toList_one]
    simp only [finRange_one', List.flatMap_singleton]
    refine List.map_congr_left fun i _ => ?_
    exact Fin.ext (by simp)
  comp_unit x := by
    apply toList_injective
    rw [toList_permComp, toList_castArity]
    simp only [toList_one, finRange_one', List.map_singleton]
    rw [List.map_eq_flatMap]
    refine List.flatMap_congr fun a _ => ?_
    exact congrArg (fun z => [z]) (Fin.ext (by simp))
  assoc n m x y z := by
    apply toList_injective
    rw [toList_castArity]
    simp only [toList_permComp, List.flatMap_assoc, List.flatMap_map, List.map_flatMap,
      List.map_map]
    refine List.flatMap_congr fun a _ => ?_
    refine List.flatMap_congr fun i _ => ?_
    refine List.map_congr_left fun l _ => ?_
    exact finSigmaFinEquiv_assoc n m a i l
  equivariance_outer n x σ y := by
    apply toList_injective
    simp only [toList_mul, toList_permComp, toList_castArity, List.flatMap_map,
      List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun a _ => ?_
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Equiv.Perm.inv_def]
    rw [blockPerm_symm_apply]
  equivariance_inner n x y τ := by
    apply toList_injective
    simp only [toList_mul, toList_permComp, List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun a _ => ?_
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Equiv.Perm.inv_def]
    rw [blockSum_symm_apply]

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

end
