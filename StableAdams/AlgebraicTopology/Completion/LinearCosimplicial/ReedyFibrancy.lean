module

public import StableAdams.CategoryTheory.Monad.CosimplicialResolution
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.ReducedFree
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.HornFillers

@[expose] public section

/-!
# Reedy fibrancy from linear matching splittings

For a cosimplicial simplicial set `Z^•`, the matching object in degree `m + 1` is the
simplicial set of tuples `(x_0, …, x_m)` with `x_i ∈ Z^m` and `s^i x_j = s^{j-1} x_i` for
`i < j`; degreewise it is identified with compatible families indexed by the proper
surjections out of `[m + 1]` (the limit defining the matching object). The matching map
sends `z` to `(s^0 z, …, s^m z)`. If each `Z^n` is a simplicial module, all codegeneracies
and all positive cofaces are linear, then every matching map has a simplicial linear section,
`z_0 = 0`, `z_{r+1} = z_r + d^{r+1}(x_r - s^r z_r)`, hence is a Kan fibration.
-/

open CategoryTheory Opposite Simplicial

universe w v u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Reedy

/-! ### Simplex category combinatorics -/

lemma σ_apply_val (n : ℕ) (i : Fin (n + 1)) (x : Fin (n + 2)) :
    ((SimplexCategory.σ i).toOrderHom x).val = if i.val < x.val then x.val - 1 else x.val := by
  change (i.predAbove x).val = _
  split_ifs with h
  · rw [Fin.predAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; simp
  · rw [Fin.predAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp

lemma δ_apply_val (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 1)) :
    ((SimplexCategory.δ i).toOrderHom x).val = if x.val < i.val then x.val else x.val + 1 := by
  change (i.succAbove x).val = _
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; simp

lemma hom_ext_val {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ x, (f.toOrderHom x).val = (g.toOrderHom x).val) : f = g := by
  ext x : 3
  exact Fin.ext (h x)

/-- `σ_j ≫ σ_i = σ_i ≫ σ_{j-1}` for `i < j`, as maps `[k+2] ⟶ [k]`. -/
lemma σ_comp_σ_lt (k i j : ℕ) (hij : i < j) (hj : j < k + 2) :
    SimplexCategory.σ (⟨j, hj⟩ : Fin (k + 2)) ≫ SimplexCategory.σ (⟨i, by omega⟩ : Fin (k + 1)) =
      SimplexCategory.σ (⟨i, by omega⟩ : Fin (k + 2)) ≫
        SimplexCategory.σ (⟨j - 1, by omega⟩ : Fin (k + 1)) := by
  apply hom_ext_val
  intro x
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    σ_apply_val]
  split_ifs <;> omega

/-! ### Matching tuples and matching families for a cosimplicial type -/

section Tuples

variable (W : CosimplicialObject (Type w))

/-- The matching relations `s^i x_j = s^{j-1} x_i` (`i < j`) on a tuple in degree `m + 1`. -/
def TupleRel : (m : ℕ) → (Fin (m + 1) → W.obj ⦋m⦌) → Prop
  | 0, _ => True
  | k + 1, x => ∀ i j (hij : i < j) (hj : j < k + 2),
      W.σ ⟨i, by omega⟩ (x ⟨j, hj⟩) = W.σ ⟨j - 1, by omega⟩ (x ⟨i, by omega⟩)

/-- Matching tuples in degree `m + 1`. -/
def MatchingTuple (m : ℕ) : Type w := {x : Fin (m + 1) → W.obj ⦋m⦌ // TupleRel W m x}

lemma tupleRel_σ (m : ℕ) (z : W.obj ⦋m + 1⦌) : TupleRel W m fun i => W.σ i z := by
  rcases m with _ | k
  · trivial
  · intro i j hij hj
    change (W.map (SimplexCategory.σ _) ≫ W.map (SimplexCategory.σ _)) z =
      (W.map (SimplexCategory.σ _) ≫ W.map (SimplexCategory.σ _)) z
    rw [← W.map_comp, ← W.map_comp, σ_comp_σ_lt k i j hij hj]

/-- The matching map `z ↦ (s^0 z, …, s^m z)`. -/
def tupleOf (m : ℕ) (z : W.obj ⦋m + 1⦌) : MatchingTuple W m :=
  ⟨fun i => W.σ i z, tupleRel_σ W m z⟩

/-- A compatible family indexed by the proper surjections `α : [m + 1] ↠ [k]` (`k ≤ m`),
i.e. an element of the limit defining the matching object. -/
@[ext]
structure MatchingFamily (m : ℕ) where
  /-- The component at a proper surjection. -/
  val : ∀ (k : SimplexCategory) (α : ⦋m + 1⦌ ⟶ k), Epi α → k.len ≤ m → W.obj k
  /-- Compatibility along the matching category. -/
  compat : ∀ (k k' : SimplexCategory) (α : ⦋m + 1⦌ ⟶ k) (β : k ⟶ k') (hα : Epi α)
    (hk : k.len ≤ m) (hαβ : Epi (α ≫ β)) (hk' : k'.len ≤ m),
    val k' (α ≫ β) hαβ hk' = W.map β (val k α hα hk)

variable {W}

variable (W)

lemma exists_σ_factor {m : ℕ} {k : SimplexCategory} (α : ⦋m + 1⦌ ⟶ k) (hk : k.len ≤ m) :
    ∃ (i : Fin (m + 1)) (β : ⦋m⦌ ⟶ k), α = SimplexCategory.σ i ≫ β :=
  SimplexCategory.eq_σ_comp_of_not_injective α fun hinj => by
    have : Mono α := SimplexCategory.mono_iff_injective.2 hinj
    have := SimplexCategory.len_le_of_mono α
    simp at this
    omega

/-- The chosen elementary codegeneracy through which a proper surjection factors. -/
def factorIdx {m : ℕ} {k : SimplexCategory} (α : ⦋m + 1⦌ ⟶ k) (hk : k.len ≤ m) : Fin (m + 1) :=
  (exists_σ_factor α hk).choose

/-- The remaining factor. -/
def factorMap {m : ℕ} {k : SimplexCategory} (α : ⦋m + 1⦌ ⟶ k) (hk : k.len ≤ m) : ⦋m⦌ ⟶ k :=
  (exists_σ_factor α hk).choose_spec.choose

lemma factor_spec {m : ℕ} {k : SimplexCategory} (α : ⦋m + 1⦌ ⟶ k) (hk : k.len ≤ m) :
    α = SimplexCategory.σ (factorIdx α hk) ≫ factorMap α hk :=
  (exists_σ_factor α hk).choose_spec.choose_spec

variable {W}

lemma tuple_wd_lt {k' : ℕ} (t : MatchingTuple W (k' + 1)) {k : SimplexCategory} (i j : ℕ)
    (hij : i < j) (hj : j < k' + 2) (β γ : ⦋k' + 1⦌ ⟶ k)
    (h : SimplexCategory.σ (⟨i, by omega⟩ : Fin (k' + 2)) ≫ β =
      SimplexCategory.σ (⟨j, hj⟩ : Fin (k' + 2)) ≫ γ) :
    W.map β (t.1 ⟨i, by omega⟩) = W.map γ (t.1 ⟨j, hj⟩) := by
  have key : ∀ x : Fin (k' + 3),
      β.toOrderHom ((SimplexCategory.σ (⟨i, by omega⟩ : Fin (k' + 2))).toOrderHom x) =
        γ.toOrderHom ((SimplexCategory.σ (⟨j, hj⟩ : Fin (k' + 2))).toOrderHom x) := fun x => by
    have := congrArg (fun f => f.toOrderHom x) h
    simpa only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
      using this
  have e1 : (SimplexCategory.σ (⟨i, by omega⟩ : Fin (k' + 2))).toOrderHom
      (⟨j, by omega⟩ : Fin (k' + 3)) = (⟨j - 1, by omega⟩ : Fin (k' + 2)) :=
    Fin.ext (by rw [σ_apply_val]; simp only; split_ifs; omega)
  have e2 : (SimplexCategory.σ (⟨j, hj⟩ : Fin (k' + 2))).toOrderHom
      (⟨j, by omega⟩ : Fin (k' + 3)) = (⟨j, by omega⟩ : Fin (k' + 2)) :=
    Fin.ext (by rw [σ_apply_val]; simp only; split_ifs <;> omega)
  have e3 : (SimplexCategory.σ (⟨i, by omega⟩ : Fin (k' + 2))).toOrderHom
      (⟨j + 1, by omega⟩ : Fin (k' + 3)) = (⟨j, by omega⟩ : Fin (k' + 2)) :=
    Fin.ext (by rw [σ_apply_val]; simp only; split_ifs <;> omega)
  have e4 : (SimplexCategory.σ (⟨j, hj⟩ : Fin (k' + 2))).toOrderHom
      (⟨j + 1, by omega⟩ : Fin (k' + 3)) = (⟨j, by omega⟩ : Fin (k' + 2)) :=
    Fin.ext (by rw [σ_apply_val]; simp only; split_ifs <;> omega)
  have k1 := key ⟨j, by omega⟩
  have k2 := key ⟨j + 1, by omega⟩
  rw [e1, e2] at k1
  rw [e3, e4] at k2
  have hβ : β.toOrderHom (Fin.castSucc (⟨j - 1, by omega⟩ : Fin (k' + 1))) =
      β.toOrderHom (Fin.succ (⟨j - 1, by omega⟩ : Fin (k' + 1))) := by
    have c1 : Fin.castSucc (⟨j - 1, by omega⟩ : Fin (k' + 1)) = ⟨j - 1, by omega⟩ := rfl
    have c2 : Fin.succ (⟨j - 1, by omega⟩ : Fin (k' + 1)) = ⟨j, by omega⟩ := by
      ext; simp; omega
    rw [c1, c2, k1, k2]
  obtain ⟨δ', hδ'⟩ := SimplexCategory.eq_σ_comp_of_not_injective' β _ hβ
  have hγ : γ = SimplexCategory.σ (⟨i, by omega⟩ : Fin (k' + 1)) ≫ δ' := by
    rw [← cancel_epi (SimplexCategory.σ (⟨j, hj⟩ : Fin (k' + 2))), ← h, hδ',
      ← Category.assoc, ← σ_comp_σ_lt k' i j hij hj, Category.assoc]
  have rel : W.σ ⟨i, by omega⟩ (t.1 ⟨j, hj⟩) = W.σ ⟨j - 1, by omega⟩ (t.1 ⟨i, by omega⟩) :=
    t.2 i j hij hj
  rw [hγ, hδ', W.map_comp, W.map_comp]
  change W.map δ' (W.σ _ (t.1 _)) = W.map δ' (W.σ _ (t.1 _))
  rw [rel]

lemma tuple_wd {m : ℕ} (t : MatchingTuple W m) {k : SimplexCategory} (i j : Fin (m + 1))
    (β γ : ⦋m⦌ ⟶ k) (h : SimplexCategory.σ i ≫ β = SimplexCategory.σ j ≫ γ) :
    W.map β (t.1 i) = W.map γ (t.1 j) := by
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · obtain ⟨k', rfl⟩ : ∃ k', m = k' + 1 := ⟨m - 1, by omega⟩
    exact tuple_wd_lt t i.val j.val hlt j.isLt β γ h
  · obtain rfl : i = j := Fin.ext heq
    rw [cancel_epi] at h
    rw [h]
  · obtain ⟨k', rfl⟩ : ∃ k', m = k' + 1 := ⟨m - 1, by omega⟩
    exact (tuple_wd_lt t j.val i.val hgt i.isLt γ β h.symm).symm

variable (W)

/-- The compatible family determined by a matching tuple. -/
def familyOfTuple {m : ℕ} (t : MatchingTuple W m) : MatchingFamily W m where
  val k α _ hk := W.map (factorMap α hk) (t.1 (factorIdx α hk))
  compat k k' α β _ hk _ hk' := by
    rw [← Functor.map_comp_apply]
    apply tuple_wd t
    rw [← factor_spec, ← Category.assoc, ← factor_spec]

variable {W}

lemma familyOfTuple_val {m : ℕ} (t : MatchingTuple W m) {k : SimplexCategory}
    (α : ⦋m + 1⦌ ⟶ k) (hα : Epi α) (hk : k.len ≤ m) (i : Fin (m + 1)) (β : ⦋m⦌ ⟶ k)
    (h : α = SimplexCategory.σ i ≫ β) :
    (familyOfTuple W t).val k α hα hk = W.map β (t.1 i) :=
  tuple_wd t _ _ _ _ ((factor_spec α hk).symm.trans h)

variable (W)

end Tuples

/-! ### Cosimplicial simplicial sets with linear codegeneracies and positive cofaces -/

/-- A cosimplicial simplicial set `Z^•` in which every `Z^n` carries a simplicial `R`-module
structure (`e n` identifies the underlying simplicial set of `M n` with `Z^n`), all
codegeneracies `s^i` are linear, and every coface `d^i` with `i > 0` is linear. Nothing is
assumed of `d^0`. -/
structure LinearStructure (R : Type v) [Ring R] (Z : CosimplicialObject SSet.{u}) where
  /-- The simplicial module structure on `Z^n`. -/
  M : ℕ → SimplicialObject (ModuleCat.{u} R)
  /-- Its underlying simplicial set is `Z^n`. -/
  e : ∀ n, M n ⋙ forget (ModuleCat.{u} R) ≅ Z.obj ⦋n⦌
  /-- The linear codegeneracies. -/
  s : ∀ n (_ : Fin (n + 1)), M (n + 1) ⟶ M n
  s_comm : ∀ n i, Functor.whiskerRight (s n i) (forget _) ≫ (e n).hom = (e (n + 1)).hom ≫ Z.σ i
  /-- The linear positive cofaces. -/
  d : ∀ n (i : Fin (n + 2)), i ≠ 0 → (M n ⟶ M (n + 1))
  d_comm : ∀ n i hi,
    Functor.whiskerRight (d n i hi) (forget _) ≫ (e (n + 1)).hom = (e n).hom ≫ Z.δ i

namespace LinearStructure

variable {R : Type v} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)

/-- The comparison `M n ≅ Z^n` in simplicial degree `p`. -/
def E (n : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.M n).obj p) : (Z.obj ⦋n⦌).obj p :=
  (L.e n).hom.app p x

lemma E_injective (n : ℕ) (p : SimplexCategoryᵒᵖ) : Function.Injective (L.E n p) := by
  intro x y h
  have hx : (L.e n).inv.app p (L.E n p x) = x := congrArg (fun f => f.app p x) (L.e n).hom_inv_id
  have hy : (L.e n).inv.app p (L.E n p y) = y := congrArg (fun f => f.app p y) (L.e n).hom_inv_id
  rw [← hx, ← hy, h]

/-- `s^i` in simplicial degree `p`, as a linear map. -/
def sL (n i : ℕ) (h : i < n + 1) (p : SimplexCategoryᵒᵖ) :
    (L.M (n + 1)).obj p →ₗ[R] (L.M n).obj p :=
  ((L.s n ⟨i, h⟩).app p).hom

/-- `d^i` (`i > 0`) in simplicial degree `p`, as a linear map. -/
def dL (n i : ℕ) (h : i < n + 2) (h0 : 0 < i) (p : SimplexCategoryᵒᵖ) :
    (L.M n).obj p →ₗ[R] (L.M (n + 1)).obj p :=
  ((L.d n ⟨i, h⟩ (fun e => by simp [Fin.ext_iff] at e; omega)).app p).hom

lemma E_sL (n i : ℕ) (h : i < n + 1) (p : SimplexCategoryᵒᵖ) (x : (L.M (n + 1)).obj p) :
    L.E n p (L.sL n i h p x) = (Z.σ ⟨i, h⟩).app p (L.E (n + 1) p x) :=
  congrArg (fun f => f.app p x) (L.s_comm n ⟨i, h⟩)

lemma E_dL (n i : ℕ) (h : i < n + 2) (h0 : 0 < i) (p : SimplexCategoryᵒᵖ) (x : (L.M n).obj p) :
    L.E (n + 1) p (L.dL n i h h0 p x) = (Z.δ ⟨i, h⟩).app p (L.E n p x) :=
  congrArg (fun f => f.app p x) (L.d_comm n ⟨i, h⟩ _)

lemma sL_map (n i : ℕ) (h : i < n + 1) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p')
    (x : (L.M (n + 1)).obj p) :
    L.sL n i h p' (((L.M (n + 1)).map θ).hom x) = ((L.M n).map θ).hom (L.sL n i h p x) :=
  NatTrans.naturality_apply (L.s n ⟨i, h⟩) θ x

lemma dL_map (n i : ℕ) (h : i < n + 2) (h0 : 0 < i) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p')
    (x : (L.M n).obj p) :
    L.dL n i h h0 p' (((L.M n).map θ).hom x) = ((L.M (n + 1)).map θ).hom (L.dL n i h h0 p x) :=
  NatTrans.naturality_apply (L.d n ⟨i, h⟩ _) θ x

lemma E_map (n : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (x : (L.M n).obj p) :
    L.E n p' (((L.M n).map θ).hom x) = (Z.obj ⦋n⦌).map θ (L.E n p x) :=
  NatTrans.naturality_apply (L.e n).hom θ x

/-- `s^r d^{r+1} = 1`. -/
lemma sL_dL_self (m r : ℕ) (hr : r < m + 1) (p : SimplexCategoryᵒᵖ) (y : (L.M m).obj p) :
    L.sL m r hr p (L.dL m (r + 1) (by omega) (by omega) p y) = y := by
  apply L.E_injective
  rw [E_sL, E_dL]
  change (Z.δ (Fin.succ ⟨r, hr⟩) ≫ Z.σ ⟨r, hr⟩).app p _ = _
  rw [CosimplicialObject.δ_comp_σ_succ]
  rfl

/-- `s^j d^{r+1} = d^r s^j` for `j < r`. -/
lemma sL_dL_lt (k j r : ℕ) (hjr : j < r) (hr : r < k + 2) (p : SimplexCategoryᵒᵖ)
    (y : (L.M (k + 1)).obj p) :
    L.sL (k + 1) j (by omega) p (L.dL (k + 1) (r + 1) (by omega) (by omega) p y) =
      L.dL k r hr (by omega) p (L.sL k j (by omega) p y) := by
  apply L.E_injective
  rw [E_sL, E_dL, E_dL, E_sL]
  change (Z.δ (Fin.succ ⟨r, hr⟩) ≫ Z.σ (Fin.castSucc ⟨j, by omega⟩)).app p _ =
    (Z.σ ⟨j, by omega⟩ ≫ Z.δ ⟨r, hr⟩).app p _
  rw [CosimplicialObject.δ_comp_σ_of_gt (X := Z) (i := ⟨r, hr⟩) (j := ⟨j, by omega⟩)
    (by simp [Fin.lt_def]; omega)]

/-- `s^i s^j = s^{j-1} s^i` for `i < j`. -/
lemma sL_sL_lt (k i j : ℕ) (hij : i < j) (hj : j < k + 2) (p : SimplexCategoryᵒᵖ)
    (z : (L.M (k + 2)).obj p) :
    L.sL k i (by omega) p (L.sL (k + 1) j hj p z) =
      L.sL k (j - 1) (by omega) p (L.sL (k + 1) i (by omega) p z) := by
  apply L.E_injective
  rw [E_sL, E_sL, E_sL, E_sL]
  change (Z.map (SimplexCategory.σ _) ≫ Z.map (SimplexCategory.σ _)).app p _ =
    (Z.map (SimplexCategory.σ _) ≫ Z.map (SimplexCategory.σ _)).app p _
  rw [← Z.map_comp, ← Z.map_comp, σ_comp_σ_lt k i j hij hj]

/-! ### The matching module -/

/-- The matching relations on tuples in `M m`, degree `p`, as a submodule. -/
def matchingSub : (m : ℕ) → (p : SimplexCategoryᵒᵖ) → Submodule R (Fin (m + 1) → (L.M m).obj p)
  | 0, _ => ⊤
  | k + 1, p =>
    { carrier := {x | ∀ i j (hij : i < j) (hj : j < k + 2),
        L.sL k i (by omega) p (x ⟨j, hj⟩) = L.sL k (j - 1) (by omega) p (x ⟨i, by omega⟩)}
      add_mem' := fun ha hb i j hij hj => by
        simp only [Pi.add_apply, map_add, ha i j hij hj, hb i j hij hj]
      zero_mem' := fun i j hij hj => by simp
      smul_mem' := fun c x hx i j hij hj => by
        simp only [Pi.smul_apply, map_smul, hx i j hij hj] }

lemma mem_matchingSub_succ (k : ℕ) (p : SimplexCategoryᵒᵖ) (x : Fin (k + 2) → (L.M (k + 1)).obj p) :
    x ∈ L.matchingSub (k + 1) p ↔ ∀ i j (hij : i < j) (hj : j < k + 2),
      L.sL k i (by omega) p (x ⟨j, hj⟩) = L.sL k (j - 1) (by omega) p (x ⟨i, by omega⟩) :=
  Iff.rfl

/-- Componentwise simplicial operators on tuples. -/
def tupleMap (m : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') :
    (Fin (m + 1) → (L.M m).obj p) →ₗ[R] (Fin (m + 1) → (L.M m).obj p') :=
  LinearMap.pi fun i => ((L.M m).map θ).hom.comp (LinearMap.proj i)

lemma tupleMap_mem (m : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (x : Fin (m + 1) → (L.M m).obj p)
    (hx : x ∈ L.matchingSub m p) : L.tupleMap m θ x ∈ L.matchingSub m p' := by
  rcases m with _ | k
  · exact Submodule.mem_top
  · intro i j hij hj
    simp only [tupleMap, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval]
    rw [L.sL_map, L.sL_map, hx i j hij hj]

/-- **The matching module** `M^{m+1} Z`: tuples `(x_0, …, x_m)` in `Z^m` with
`s^i x_j = s^{j-1} x_i` for `i < j`, as a simplicial module. -/
def matchingMod (m : ℕ) : SimplicialObject (ModuleCat.{u} R) where
  obj p := ModuleCat.of R (L.matchingSub m p)
  map θ := ModuleCat.ofHom ((L.tupleMap m θ).restrict fun x hx => L.tupleMap_mem m θ x hx)
  map_id p := by
    ext x : 2
    apply Subtype.ext
    funext i
    simp [tupleMap]
  map_comp θ θ' := by
    ext x : 2
    apply Subtype.ext
    funext i
    simp [tupleMap]

lemma tuple_σ_mem (m : ℕ) (p : SimplexCategoryᵒᵖ) (z : (L.M (m + 1)).obj p) :
    (fun i : Fin (m + 1) => L.sL m i.val i.isLt p z) ∈ L.matchingSub m p := by
  rcases m with _ | k
  · exact Submodule.mem_top
  · intro i j hij hj
    exact L.sL_sL_lt k i j hij hj p z

/-- **The matching map** `Z^{m+1} → M^{m+1} Z`, `z ↦ (s^0 z, …, s^m z)`, of simplicial
modules. -/
def matchingMapMod (m : ℕ) : L.M (m + 1) ⟶ L.matchingMod m where
  app p := ModuleCat.ofHom (LinearMap.codRestrict (L.matchingSub m p)
    (LinearMap.pi fun i => L.sL m i.val i.isLt p) fun z => L.tuple_σ_mem m p z)
  naturality p p' θ := by
    ext z : 2
    apply Subtype.ext
    funext i
    exact L.sL_map m i.val i.isLt θ z

/-! ### The section -/

/-- The recursion `z_0 = 0`, `z_{r+1} = z_r + d^{r+1}(x_r - s^r z_r)`. -/
def secAux (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : Fin (m + 1) → (L.M m).obj p) :
    ℕ → (L.M (m + 1)).obj p
  | 0 => 0
  | r + 1 =>
    if h : r < m + 1 then
      secAux m p x r + L.dL m (r + 1) (by omega) (by omega) p
        (x ⟨r, h⟩ - L.sL m r h p (secAux m p x r))
    else secAux m p x r

lemma secAux_succ (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : Fin (m + 1) → (L.M m).obj p) (r : ℕ)
    (h : r < m + 1) :
    L.secAux m p x (r + 1) = L.secAux m p x r + L.dL m (r + 1) (by omega) (by omega) p
        (x ⟨r, h⟩ - L.sL m r h p (L.secAux m p x r)) := by
  rw [secAux, dite_eq_left_of_eq_true (eq_true h)]

lemma secAux_add (m : ℕ) (p : SimplexCategoryᵒᵖ) (x y : Fin (m + 1) → (L.M m).obj p) (r : ℕ) :
    L.secAux m p (x + y) r = L.secAux m p x r + L.secAux m p y r := by
  induction r with
  | zero => simp [secAux]
  | succ r ih =>
    by_cases h : r < m + 1
    · rw [secAux_succ _ _ _ _ _ h, secAux_succ _ _ _ _ _ h, secAux_succ _ _ _ _ _ h, ih]
      simp only [Pi.add_apply, map_add, map_sub]
      abel
    · simp only [secAux, dite_eq_right_of_eq_false (eq_false h), ih]

lemma secAux_smul (m : ℕ) (p : SimplexCategoryᵒᵖ) (c : R) (x : Fin (m + 1) → (L.M m).obj p)
    (r : ℕ) : L.secAux m p (c • x) r = c • L.secAux m p x r := by
  induction r with
  | zero => simp [secAux]
  | succ r ih =>
    by_cases h : r < m + 1
    · rw [secAux_succ _ _ _ _ _ h, secAux_succ _ _ _ _ _ h, ih]
      simp only [Pi.smul_apply, map_smul, ← smul_sub, smul_add]
    · simp only [secAux, dite_eq_right_of_eq_false (eq_false h), ih]

lemma secAux_natural (m : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p')
    (x : Fin (m + 1) → (L.M m).obj p) (r : ℕ) :
    L.secAux m p' (L.tupleMap m θ x) r = ((L.M (m + 1)).map θ).hom (L.secAux m p x r) := by
  induction r with
  | zero => simp [secAux]
  | succ r ih =>
    by_cases h : r < m + 1
    · rw [secAux_succ _ _ _ _ _ h, secAux_succ _ _ _ _ _ h, ih, map_add, ← L.dL_map]
      congr 2
      rw [map_sub, ← L.sL_map]
      rfl
    · simp only [secAux, dite_eq_right_of_eq_false (eq_false h), ih]

lemma secAux_spec (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : Fin (m + 1) → (L.M m).obj p)
    (hx : x ∈ L.matchingSub m p) :
    ∀ r (_ : r ≤ m + 1) j (hj : j < r), L.sL m j (by omega) p (L.secAux m p x r) =
      x ⟨j, by omega⟩ := by
  intro r
  induction r with
  | zero => intro _ j hj; omega
  | succ r ih =>
    intro hr j hj
    rw [secAux_succ _ _ _ _ _ (by omega), map_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [L.sL_dL_lt k j r hj (by omega), map_sub, L.sL_sL_lt k j r hj (by omega),
        ih (by omega) j hj, (L.mem_matchingSub_succ k p x).1 hx j r hj
          (by omega), sub_self, map_zero, add_zero]
    · rw [L.sL_dL_self, add_sub_cancel]

/-- **The linear section** of the matching map, `x ↦ z_{m+1}`. -/
def matchingSection (m : ℕ) : L.matchingMod m ⟶ L.M (m + 1) where
  app p := ModuleCat.ofHom
    { toFun := fun x => L.secAux m p x.1 (m + 1)
      map_add' := fun x y => L.secAux_add m p x.1 y.1 _
      map_smul' := fun c x => L.secAux_smul m p c x.1 _ }
  naturality p p' θ := by
    ext x : 2
    exact L.secAux_natural m θ x.1 _

/-- The section splits the matching map. -/
theorem matchingSection_spec (m : ℕ) : L.matchingSection m ≫ L.matchingMapMod m = 𝟙 _ := by
  ext p x : 3
  apply Subtype.ext
  funext i
  exact L.secAux_spec m p x.1 x.2 (m + 1) le_rfl i.val i.isLt

end LinearStructure

/-! ### Matching objects of a cosimplicial simplicial set and Reedy fibrancy -/

section Matching

variable (Z : CosimplicialObject SSet.{u})

/-- The cosimplicial set of `p`-simplices of `Z^•`. -/
abbrev atDegree (p : SimplexCategoryᵒᵖ) : CosimplicialObject (Type u) :=
  Z ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj p

lemma tupleRel_map (m : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p')
    (t : MatchingTuple (atDegree Z p) m) :
    TupleRel (atDegree Z p') m fun i => (Z.obj ⦋m⦌).map θ (t.1 i) := by
  rcases m with _ | k
  · trivial
  · intro i j hij hj
    change (Z.σ _).app p' ((Z.obj _).map θ _) = (Z.σ _).app p' ((Z.obj _).map θ _)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg _ (t.2 i j hij hj)

/-- **The matching object** `M^{m+1} Z`: in degree `p`, the matching tuples of the
`p`-simplices (`familyOfTuple` turns a matching tuple into a compatible family over the proper
surjections out of `[m + 1]`). -/
def matchingSSet (m : ℕ) : SSet.{u} where
  obj p := MatchingTuple (atDegree Z p) m
  map θ := TypeCat.ofHom fun t => ⟨fun i => (Z.obj ⦋m⦌).map θ (t.1 i), tupleRel_map Z m θ t⟩
  map_id p := by
    ext t
    apply Subtype.ext
    funext i
    change (Z.obj ⦋m⦌).map (𝟙 p) (t.1 i) = t.1 i
    simp
  map_comp θ θ' := by
    ext t
    apply Subtype.ext
    funext i
    change (Z.obj ⦋m⦌).map (θ ≫ θ') (t.1 i) = (Z.obj ⦋m⦌).map θ' ((Z.obj ⦋m⦌).map θ (t.1 i))
    simp

/-- **The matching map** `Z^{m+1} → M^{m+1} Z`, `z ↦ (s^0 z, …, s^m z)`. -/
def matchingMapSSet (m : ℕ) : Z.obj ⦋m + 1⦌ ⟶ matchingSSet Z m where
  app p := TypeCat.ofHom fun z => tupleOf (atDegree Z p) m z
  naturality p p' θ := by
    ext z
    apply Subtype.ext
    funext i
    change (Z.σ i).app p' ((Z.obj _).map θ z) = (Z.obj ⦋m⦌).map θ ((Z.σ i).app p z)
    exact NatTrans.naturality_apply (Z.σ i) θ z

/-- The matching object in every degree; in degree `0` it is the point. -/
def matchingObj : ℕ → SSet.{u}
  | 0 => ⊤_ SSet.{u}
  | m + 1 => matchingSSet Z m

/-- The matching map in every degree. -/
def matchingMap : (n : ℕ) → (Z.obj ⦋n⦌ ⟶ matchingObj Z n)
  | 0 => Limits.terminal.from _
  | m + 1 => matchingMapSSet Z m

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- `Z^•` is **Reedy fibrant**: every matching map `Z^n → M^n Z` is a Kan fibration
(with `M^0 Z` the point). -/
def ReedyFibrant : Prop := ∀ n, Fibration (matchingMap Z n)

end Matching

namespace LinearStructure

variable {R : Type v} [Ring R] {Z : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)

/-- The underlying simplicial set of the matching module is the matching object. -/
def matchingIso (m : ℕ) : L.matchingMod m ⋙ forget (ModuleCat.{u} R) ≅ matchingSSet Z m :=
  NatIso.ofComponents (fun p => Equiv.toIso
    { toFun := fun x => ⟨fun i => L.E m p (x.1 i), by
        rcases m with _ | k
        · trivial
        · intro i j hij hj
          change (Z.σ _).app p _ = (Z.σ _).app p _
          rw [← L.E_sL, ← L.E_sL, (L.mem_matchingSub_succ k p x.1).1 x.2 i j hij hj]⟩
      invFun := fun t => ⟨fun i => (L.e m).inv.app p (t.1 i), by
        rcases m with _ | k
        · exact Submodule.mem_top
        · intro i j hij hj
          apply L.E_injective
          rw [L.E_sL, L.E_sL]
          have h1 : ∀ y, L.E (k + 1) p ((L.e (k + 1)).inv.app p y) = y := fun y =>
            congrArg (fun f => f.app p y) (L.e (k + 1)).inv_hom_id
          rw [h1, h1]
          exact t.2 i j hij hj⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        exact congrArg (fun f => f.app p (x.1 i)) (L.e m).hom_inv_id
      right_inv := fun t => by
        apply Subtype.ext
        funext i
        exact congrArg (fun f => f.app p (t.1 i)) (L.e m).inv_hom_id })
    (fun {p p'} θ => by
      ext x
      apply Subtype.ext
      funext i
      exact L.E_map m θ (x.1 i))

lemma matchingIso_comm (m : ℕ) :
    Functor.whiskerRight (L.matchingMapMod m) (forget _) ≫ (L.matchingIso m).hom =
      (L.e (m + 1)).hom ≫ matchingMapSSet Z m := by
  ext p z
  apply Subtype.ext
  funext i
  exact L.E_sL m i.val i.isLt p z

include L in
open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- **Linear matching splittings ⇒ Reedy fibrancy.** -/
theorem reedyFibrant : ReedyFibrant Z := by
  intro n
  rcases n with _ | m
  · have : SSet.KanComplex (L.M 0 ⋙ forget (ModuleCat.{u} R)) :=
      HornFillers.kanComplex_moduleCat (L.M 0)
    have hf := this.mem
    constructor
    refine ((fibrations SSet.{u}).arrow_mk_iso_iff ?_).1 hf
    exact Arrow.isoMk (L.e 0) (Iso.refl _) (Limits.terminal.hom_ext _ _)
  · have hf := (HornFillers.fibration_of_section_moduleCat (L.matchingMapMod m)
      (L.matchingSection m) (L.matchingSection_spec m)).mem
    constructor
    refine ((fibrations SSet.{u}).arrow_mk_iso_iff ?_).1 hf
    exact Arrow.isoMk (L.e (m + 1)) (L.matchingIso m) (L.matchingIso_comm m).symm

include L in
open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Each `Z^n` is a Kan complex. -/
theorem kanComplex (n : ℕ) : SSet.KanComplex (Z.obj ⦋n⦌) := by
  have : SSet.KanComplex (L.M n ⋙ forget (ModuleCat.{u} R)) :=
    HornFillers.kanComplex_moduleCat (L.M n)
  exact ⟨((fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk (L.e n) (Iso.refl _) (Limits.terminal.hom_ext _ _))).1 this.mem⟩

end LinearStructure

/-! ### The affine resolution -/

namespace AffineResolution

open StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.ReducedFree Finsupp

variable (R : Type u) [CommRing R]

lemma mapDomain_mem_K {Y Y' : Type u} (g : Y → Y') (v : Y →₀ R) (hv : v ∈ K (R := R) Y) :
    mapDomain g v ∈ K (R := R) Y' := by
  simp only [LinearMap.mem_ker, augL_apply, aug_mapDomain] at hv ⊢
  exact hv

/-- The augmentation-kernel simplicial module `p ↦ ker(R[S_p] → R)`. -/
def KMod (S : SSet.{u}) : SimplicialObject (ModuleCat.{u} R) where
  obj p := ModuleCat.of R (K (R := R) (S.obj p))
  map θ := ModuleCat.ofHom ((lmapDomain R R (S.map θ)).restrict fun v hv =>
    mapDomain_mem_K R _ v hv)
  map_id p := by
    ext v : 2
    apply Subtype.ext
    change mapDomain (S.map (𝟙 p)) v.1 = v.1
    have : (⇑(S.map (𝟙 p)) : S.obj p → S.obj p) = id := funext fun y => by simp
    rw [this, mapDomain_id]
  map_comp θ θ' := by
    ext v : 2
    apply Subtype.ext
    change mapDomain (S.map (θ ≫ θ')) v.1 = mapDomain (S.map θ') (mapDomain (S.map θ) v.1)
    have : (⇑(S.map (θ ≫ θ')) : S.obj _ → S.obj _) = S.map θ' ∘ S.map θ :=
      funext fun y => by simp
    rw [this, mapDomain_comp]

variable {R}

/-- Pushforward along a map of simplicial sets is linear on augmentation kernels. -/
def KMap {S S' : SSet.{u}} (g : S ⟶ S') : KMod R S ⟶ KMod R S' where
  app p := ModuleCat.ofHom ((lmapDomain R R (g.app p)).restrict fun v hv =>
    mapDomain_mem_K R _ v hv)
  naturality p p' θ := by
    ext v : 2
    apply Subtype.ext
    change mapDomain (g.app p') (mapDomain (S.map θ) v.1) =
      mapDomain (S'.map θ) (mapDomain (g.app p) v.1)
    rw [← mapDomain_comp, ← mapDomain_comp]
    congr 1
    funext y
    exact NatTrans.naturality_apply g θ y

lemma flat_smul {Y : Type u} (c : R) (v : A R Y →₀ R) : flat (c • v) = c • flat v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [flat]
  | add v w hv hw => rw [smul_add, flat_add, flat_add, hv, hw, smul_add]
  | single a d => rw [smul_single, flat_single, flat_single, smul_smul, smul_eq_mul]

/-- `v ↦ Σₐ vₐ a`, as a linear map. -/
def flatL (Y : Type u) : (A R Y →₀ R) →ₗ[R] (Y →₀ R) where
  toFun := flat
  map_add' := flat_add
  map_smul' := flat_smul

lemma flatL_apply (Y : Type u) (v : A R Y →₀ R) : flatL Y v = flat v := rfl

/-- Translation intertwines `A_R g ≫ μ` with `v ↦ flat (g_* v)` for a pointed `g`. -/
lemma flat_mapDomain_translate {Y Y' : Type u} (g : Y → A R Y') (y₀ : Y) (y₀' : Y')
    (hg : g y₀ = unit y₀') (k : Y →₀ R) :
    flat (mapDomain g k) + single y₀' 1 = flat (mapDomain g (k + single y₀ 1)) := by
  rw [mapDomain_add, flat_add, mapDomain_single, flat_single, one_smul, hg]
  rfl

variable (R) in
/-- The multiplication `μ`, after translation to augmentation kernels, is `v ↦ Σₐ vₐ a`; it is
linear. -/
def flatMod (S : SSet.{u}) : KMod R ((simplicialMonad R).obj S) ⟶ KMod R S where
  app p := ModuleCat.ofHom ((flatL (S.obj p)).restrict fun v hv => by
    simp only [LinearMap.mem_ker, augL_apply, flatL_apply, aug_flat] at hv ⊢
    exact hv)
  naturality p p' θ := by
    ext v : 2
    apply Subtype.ext
    exact (mapDomain_flat (S.map θ) v.1).symm

variable (R) in
/-- Translation `a ↦ a - [b]` identifies `A_R S` with the augmentation-kernel module, for a
simplicial basepoint `b`. -/
def eK (S : SSet.{u}) (b : ∀ p, S.obj p) (hb : ∀ {p p'} (θ : p ⟶ p'), S.map θ (b p) = b p') :
    KMod R S ⋙ forget (ModuleCat.{u} R) ≅ (simplicialMonad R).obj S :=
  NatIso.ofComponents (fun p => Equiv.toIso (translate (R := R) (Pointed.of (b p))).symm)
    (fun {p p'} θ => by
      ext k
      apply Subtype.ext
      change mapDomain (S.map θ) k.1 + single (b p') 1 =
        mapDomain (S.map θ) (k.1 + single (b p) 1)
      rw [mapDomain_add, mapDomain_single, hb])

lemma eK_hom_app_val (S : SSet.{u}) (b : ∀ p, S.obj p)
    (hb : ∀ {p p'} (θ : p ⟶ p'), S.map θ (b p) = b p') (p : SimplexCategoryᵒᵖ)
    (k : (KMod R S).obj p) : ((eK R S b hb).hom.app p k).1 = k.1 + single (b p) 1 := rfl

/-! #### Iterated basepoints -/

variable (R) (X : SSet.{u}) (x₀ : X _⦋0⦌)

/-- The degenerate basepoint in simplicial degree `p`. -/
def x0p (p : SimplexCategoryᵒᵖ) : X.obj p :=
  X.map (SimplexCategory.isTerminalZero.from p.unop).op x₀

lemma x0p_map {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') : X.map θ (x0p X x₀ p) = x0p X x₀ p' := by
  rw [x0p, x0p, ← Functor.map_comp_apply]
  congr 2

/-- The iterated basepoint `η^a(x₀)` of `A_R^a X`. -/
def bp (a : ℕ) (p : SimplexCategoryᵒᵖ) : (pw (simplicialMonad R) a X).obj p :=
  (wordMap (simplicialMonad R) X 0 a Fin.elim0 (monotone_elim0 _)).app p (x0p X x₀ p)

lemma bp_map (a : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') :
    (pw (simplicialMonad R) a X).map θ (bp R X x₀ a p) = bp R X x₀ a p' := by
  rw [bp, bp, ← NatTrans.naturality_apply, x0p_map]

lemma wordMap_bp {a b : ℕ} (f : Fin a → Fin b) (hf : Monotone f) (p : SimplexCategoryᵒᵖ) :
    (wordMap (simplicialMonad R) X a b f hf).app p (bp R X x₀ a p) = bp R X x₀ b p := by
  change (wordMap (simplicialMonad R) X 0 a _ _ ≫ wordMap (simplicialMonad R) X a b f hf).app p
    _ = _
  rw [wordMap_comp]
  rw [wordMap_congr (simplicialMonad R) X (f := f ∘ Fin.elim0) (f' := Fin.elim0)
    (funext fun i => i.elim0) _ (monotone_elim0 _)]
  rfl

lemma bp_succ (a : ℕ) (p : SimplexCategoryᵒᵖ) :
    bp R X x₀ (a + 1) p = unit (R := R) (bp R X x₀ a p) := by
  rw [bp, wordMap_of_forall_ne (simplicialMonad R) X Fin.elim0 (monotone_elim0 _)
    (fun i => i.elim0)]
  rw [wordMap_congr (simplicialMonad R) X (f' := Fin.elim0) (funext fun i => i.elim0) _
    (monotone_elim0 _)]
  rfl

/-! #### Linear structure maps -/

/-- The module map attached to a monotone `f : [a] → [b]` with `f 0 = 0`:
`A_R(w) ≫ μ`, with `w` the word map of `f ∘ succ`. -/
def linWord {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (hf : Monotone f) :
    KMod R (pw (simplicialMonad R) a X) ⟶ KMod R (pw (simplicialMonad R) b X) :=
  KMap (wordMap (simplicialMonad R) X a (b + 1) (f ∘ Fin.succ) (monotone_comp_succ hf)) ≫
    flatMod R (pw (simplicialMonad R) b X)

/-- `e` intertwines `linWord f` with the cosimplicial operator of `f`, when `f 0 = 0`. -/
theorem linWord_comm {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (hf : Monotone f) (h0 : f 0 = 0) :
    Functor.whiskerRight (linWord R X f hf) (forget _) ≫
        (eK R _ (bp R X x₀ b) (bp_map R X x₀ b)).hom =
      (eK R _ (bp R X x₀ a) (bp_map R X x₀ a)).hom ≫
        wordMap (simplicialMonad R) X (a + 1) (b + 1) f hf := by
  rw [wordMap_of_eq_zero (simplicialMonad R) X f hf h0]
  ext p k
  apply Subtype.ext
  have := wordMap_bp R X x₀ (f ∘ Fin.succ) (monotone_comp_succ hf) p
  rw [bp_succ] at this
  exact flat_mapDomain_translate _ _ _ this k.1

/-- The linear structure on the affine resolution `C^n = A_R^{n+1} X`. -/
def linearStructure : LinearStructure R (resolution (simplicialMonad R) X) where
  M n := KMod R (pw (simplicialMonad R) n X)
  e n := eK R _ (bp R X x₀ n) (bp_map R X x₀ n)
  s n i := linWord R X (SimplexCategory.σ i).toOrderHom (SimplexCategory.σ i).toOrderHom.monotone
  s_comm n i := linWord_comm R X x₀ _ _ (Fin.ext (by rw [σ_apply_val]; simp))
  d n i _ :=
    linWord R X (SimplexCategory.δ i).toOrderHom (SimplexCategory.δ i).toOrderHom.monotone
  d_comm n i hi := linWord_comm R X x₀ _ _ (Fin.ext (by
    rw [δ_apply_val]
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have h0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
    rw [h0]
    split_ifs <;> first | rfl | omega))

include x₀ in
/-- **Reedy fibrancy of the affine resolution.** For a pointed simplicial set `(X, x₀)` and any
commutative ring `R`, the cosimplicial simplicial set `C^n = A_R^{n+1} X` is Reedy fibrant. -/
theorem reedyFibrant : ReedyFibrant (resolution (simplicialMonad R) X) :=
  (linearStructure R X x₀).reedyFibrant

include x₀ in
/-- In particular each `A_R^{n+1} X` is a Kan complex. -/
theorem kanComplex (n : ℕ) : SSet.KanComplex ((resolution (simplicialMonad R) X).obj ⦋n⦌) :=
  (linearStructure R X x₀).kanComplex n

end AffineResolution

end StableAdams.ArithmeticFractureSquare.Reedy

end
