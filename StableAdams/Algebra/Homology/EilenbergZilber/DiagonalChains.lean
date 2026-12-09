module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Chains on the diagonal of a bisimplicial set

A bisimplicial set is a functor `S : Δᵒᵖ ⥤ Δᵒᵖ ⥤ Type`. Its `(p, q)`-cells are `S.cell p q`. A pair of
maps `a : ⦋p'⦌ ⟶ ⦋p⦌`, `b : ⦋q'⦌ ⟶ ⦋q⦌` acts by `act a b : S.cell p q → S.cell p' q'`.

* `CD S n = S.cell n n →₀ ℤ` with `dD`: the chains on the diagonal;
* `M p q`: the representable bisimplicial set `Δ[p] ⊠ Δ[q]`, with cells
  `(⦋n⦌ ⟶ ⦋p⦌) × (⦋n'⦌ ⟶ ⦋q⦌)`, and the classifying maps `ev s : CD (M p q) n →+ CD S n` of
  `s ∈ S.cell p q`;
* **`model_contraction`**: the diagonal chains of `M p q`, i.e. of `Δ[p] × Δ[q]`, are contracted by
  prepending the vertex `(0, 0)` (`SSet.Augmented.StandardSimplex.shift`);
* **`exists_dD_eq`**, `exists_dD_eq_of_aug`: cycles of positive degree are boundaries, and
  `0`-chains of augmentation `0` are boundaries.

Everything is in universe `0`, which is the universe of the application.
-/

noncomputable section

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

/-- Bisimplicial sets. -/
abbrev Bis := SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type

variable (S : Bis)

/-- The `(p, q)`-cells. -/
abbrev cell (p q : ℕ) : Type := (S.obj (op ⦋p⦌)).obj (op ⦋q⦌)

variable {S}

/-- The action of a pair of simplicial operators. -/
def act {p q p' q' : ℕ} (a : ⦋p'⦌ ⟶ ⦋p⦌) (b : ⦋q'⦌ ⟶ ⦋q⦌) (s : cell S p q) : cell S p' q' :=
  (S.obj (op ⦋p'⦌)).map b.op ((S.map a.op).app (op ⦋q⦌) s)

lemma act_id {p q : ℕ} (s : cell S p q) : act (𝟙 _) (𝟙 _) s = s := by
  simp [act]

lemma act_comp {p q p' q' p'' q'' : ℕ} (a' : ⦋p''⦌ ⟶ ⦋p'⦌) (a : ⦋p'⦌ ⟶ ⦋p⦌)
    (b' : ⦋q''⦌ ⟶ ⦋q'⦌) (b : ⦋q'⦌ ⟶ ⦋q⦌) (s : cell S p q) :
    act (a' ≫ a) (b' ≫ b) s = act a' b' (act a b s) := by
  simp only [act, op_comp, Functor.map_comp, NatTrans.comp_app, types_comp_apply]
  rw [NatTrans.naturality_apply]

lemma act_natural {S' : Bis} (f : S ⟶ S') {p q p' q' : ℕ} (a : ⦋p'⦌ ⟶ ⦋p⦌) (b : ⦋q'⦌ ⟶ ⦋q⦌)
    (s : cell S p q) : (f.app _).app _ (act a b s) = act a b ((f.app _).app _ s) := by
  simp only [act]
  rw [NatTrans.naturality_apply]
  congr 1
  have h := ConcreteCategory.congr_hom (congr_app (f.naturality a.op) (op ⦋q⦌)) s
  simpa only [NatTrans.comp_app, types_comp_apply] using h

/-! ### Diagonal chains -/

variable (S) in
/-- Diagonal `n`-chains. -/
abbrev CD (n : ℕ) : Type := cell S n n →₀ ℤ

/-- The face `δ_i` on diagonal cells. -/
abbrev dface {n : ℕ} (i : Fin (n + 2)) : cell S (n + 1) (n + 1) → cell S n n := act (δ i) (δ i)

variable (S) in
/-- **The diagonal differential** `∑ (-1)^i δ_i`. -/
def dD (n : ℕ) : CD S (n + 1) →+ CD S n where
  toFun c := ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • mapDomain (dface (S := S) i) c
  map_zero' := by simp
  map_add' c c' := by simp [mapDomain_add, smul_add, Finset.sum_add_distrib]

lemma dD_single (n : ℕ) (s : cell S (n + 1) (n + 1)) (z : ℤ) :
    dD S n (single s z) = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • single (dface i s) z := by
  simp only [dD, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mapDomain_single]

variable (S) in
/-- The augmentation of `0`-chains. -/
def aug : CD S 0 →+ ℤ := Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

lemma aug_single (s : cell S 0 0) (z : ℤ) : aug S (single s z) = z := by
  simp [aug]

/-- The map of diagonal chains induced by a map of bisimplicial sets. -/
def CDmap {S' : Bis} (f : S ⟶ S') (n : ℕ) : CD S n →+ CD S' n :=
  mapDomain.addMonoidHom (M := ℤ) ((f.app (op ⦋n⦌)).app (op ⦋n⦌))

lemma CDmap_dD {S' : Bis} (f : S ⟶ S') (n : ℕ) (c : CD S (n + 1)) :
    CDmap f n (dD S n c) = dD S' n (CDmap f (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add, map_add]
  | single s z =>
    simp only [CDmap, dD_single, map_sum, map_zsmul, mapDomain.addMonoidHom_apply, mapDomain_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [act_natural]

/-! ### The representable models `Δ[p] ⊠ Δ[q]` -/

/-- **The model** `Δ[p] ⊠ Δ[q]`. -/
abbrev M (p q : ℕ) : Bis where
  obj m :=
    { obj := fun m' => (m.unop ⟶ ⦋p⦌) × (m'.unop ⟶ ⦋q⦌)
      map := fun {m' m''} θ =>
        TypeCat.ofHom fun (x : (m.unop ⟶ ⦋p⦌) × (m'.unop ⟶ ⦋q⦌)) => (x.1, θ.unop ≫ x.2)
      map_id := fun _ => by
        ext x <;> simp
      map_comp := fun _ _ => by
        ext x <;> simp }
  map {m m'} θ :=
    { app := fun m'' =>
        TypeCat.ofHom fun (x : (m.unop ⟶ ⦋p⦌) × (m''.unop ⟶ ⦋q⦌)) => (θ.unop ≫ x.1, x.2)
      naturality := fun _ _ _ => rfl }
  map_id _ := by
    ext m'' x <;> simp
  map_comp _ _ := by
    ext m'' x <;> simp

/-- The cells of the model, as pairs of simplicial operators. -/
abbrev Mc (p q n n' : ℕ) : Type := (⦋n⦌ ⟶ ⦋p⦌) × (⦋n'⦌ ⟶ ⦋q⦌)

lemma act_M {p q n n' r r' : ℕ} (a : ⦋r⦌ ⟶ ⦋n⦌) (b : ⦋r'⦌ ⟶ ⦋n'⦌) (x : Mc p q n n') :
    act (S := M p q) a b x = ((a ≫ x.1, b ≫ x.2) : Mc p q r r') := rfl

/-- The universal cell of `M p q`. -/
def univ (p q : ℕ) : cell (M p q) p q := ((𝟙 _, 𝟙 _) : Mc p q p q)

lemma act_id_left {p q q' : ℕ} (b : ⦋q'⦌ ⟶ ⦋q⦌) (t : cell S p q) :
    act (𝟙 _) b t = (S.obj (op ⦋p⦌)).map b.op t := by
  simp [act]

lemma act_id_right {p q p' : ℕ} (a : ⦋p'⦌ ⟶ ⦋p⦌) (t : cell S p q) :
    act a (𝟙 _) t = (S.map a.op).app (op ⦋q⦌) t := by
  simp [act]

variable (S) in
/-- **The classifying map** of a cell `s ∈ S.cell p q`. -/
def chi {p q : ℕ} (s : cell S p q) : M p q ⟶ S where
  app m :=
    { app := fun m' => TypeCat.ofHom fun (x : (m.unop ⟶ ⦋p⦌) × (m'.unop ⟶ ⦋q⦌)) =>
        (act (S := S) (p' := m.unop.len) (q' := m'.unop.len) x.1 x.2 s : (S.obj m).obj m')
      naturality := fun m' m'' θ => by
        ext x
        change act x.1 (θ.unop ≫ x.2) s = (S.obj m).map θ (act x.1 x.2 s)
        have h := act_comp (S := S) (𝟙 _) x.1 θ.unop x.2 s
        rw [Category.id_comp] at h
        rw [h, act_id_left]
        rfl }
  naturality m m' θ := by
    ext m'' x
    change act (θ.unop ≫ x.1) x.2 s = (S.map θ).app m'' (act x.1 x.2 s)
    have h := act_comp (S := S) θ.unop x.1 (𝟙 _) x.2 s
    rw [Category.id_comp] at h
    rw [h, act_id_right]
    rfl

lemma chi_apply {p q n n' : ℕ} (s : cell S p q) (x : Mc p q n n') :
    ((chi S s).app (op ⦋n⦌)).app (op ⦋n'⦌) x = act x.1 x.2 s := rfl

lemma chi_univ {p q : ℕ} (s : cell S p q) : ((chi S s).app _).app _ (univ p q) = s := act_id s

/-- **Evaluation of a model chain at a cell.** -/
abbrev ev {p q : ℕ} (s : cell S p q) (n : ℕ) : CD (M p q) n →+ CD S n := CDmap (chi S s) n

lemma ev_single {p q n : ℕ} (s : cell S p q) (x : Mc p q n n) (z : ℤ) :
    ev s n (single x z) = single (act x.1 x.2 s) z := by
  change mapDomain _ (single x z) = _
  rw [mapDomain_single]
  rfl

lemma ev_dD {p q n : ℕ} (s : cell S p q) (c : CD (M p q) (n + 1)) :
    ev s n (dD _ n c) = dD S n (ev s (n + 1) c) := CDmap_dD _ n c

/-! ### The contraction of the models -/

open SSet.Augmented.StandardSimplex in
/-- Prepend the vertex `0`. -/
abbrev pre {n p : ℕ} (a : ⦋n⦌ ⟶ ⦋p⦌) : ⦋n + 1⦌ ⟶ ⦋p⦌ := shift a

lemma pre_apply_zero {n p : ℕ} (a : ⦋n⦌ ⟶ ⦋p⦌) : (pre a).toOrderHom 0 = 0 := rfl

lemma pre_apply_succ {n p : ℕ} (a : ⦋n⦌ ⟶ ⦋p⦌) (i : Fin (n + 1)) :
    (pre a).toOrderHom i.succ = a.toOrderHom i := rfl

lemma δ_zero_pre {n p : ℕ} (a : ⦋n⦌ ⟶ ⦋p⦌) : δ 0 ≫ pre a = a := by
  ext i : 3
  change (pre a).toOrderHom ((δ (0 : Fin (n + 2))).toOrderHom i) = a.toOrderHom i
  simp only [δ, mkHom, Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply,
    Fin.succAbove_zero]
  rfl

lemma δ_succ_pre {n p : ℕ} (a : ⦋n + 1⦌ ⟶ ⦋p⦌) (i : Fin (n + 2)) :
    δ i.succ ≫ pre a = pre (δ i ≫ a) := by
  ext j : 3
  change (pre a).toOrderHom ((δ i.succ).toOrderHom j) =
    (pre (δ i ≫ a)).toOrderHom j
  cases j using Fin.cases with
  | zero =>
    simp only [δ, mkHom, Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe,
      Fin.succAboveOrderEmb_apply, Fin.succ_succAbove_zero]
    rfl
  | succ j =>
    simp only [δ, mkHom, Hom.toOrderHom_mk, OrderEmbedding.toOrderHom_coe,
      Fin.succAboveOrderEmb_apply, Fin.succ_succAbove_succ]
    rfl

lemma δ_one_pre {p : ℕ} (a : ⦋0⦌ ⟶ ⦋p⦌) : δ 1 ≫ pre a = SimplexCategory.const ⦋0⦌ ⦋p⦌ 0 := by
  ext j : 3
  fin_cases j
  rfl

/-- The vertex `(0, 0)` of `M p q`. -/
def vtx (p q : ℕ) : cell (M p q) 0 0 :=
  ((SimplexCategory.const ⦋0⦌ ⦋p⦌ 0, SimplexCategory.const ⦋0⦌ ⦋q⦌ 0) : Mc p q 0 0)

/-- The cone contraction of the diagonal chains of `M p q`. -/
def hM (p q n : ℕ) : CD (M p q) n →+ CD (M p q) (n + 1) :=
  mapDomain.addMonoidHom (M := ℤ) fun (x : Mc p q n n) => ((pre x.1, pre x.2) : Mc p q (n + 1) (n + 1))

/-- **The cone identity** in positive degrees: `d h + h d = id`. -/
theorem model_contraction (p q n : ℕ) (c : CD (M p q) (n + 1)) :
    dD _ (n + 1) (hM p q (n + 1) c) + hM p q n (dD _ n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, map_add, map_add, map_add]
    rw [add_add_add_comm, hc, hc']
  | single x z =>
    simp only [hM, mapDomain.addMonoidHom_apply, mapDomain_single, dD_single, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_smul, Finset.sum_neg_distrib]
    simp only [dface, act_M, δ_zero_pre, δ_succ_pre]
    abel

/-- **The cone identity in degree `0`**: `d h c = c - (aug c) • (0, 0)`. -/
theorem model_contraction_zero (p q : ℕ) (c : CD (M p q) 0) :
    dD _ 0 (hM p q 0 c) = c - single (vtx p q) (aug _ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, map_add, hc, hc', map_add, single_add]
    abel
  | single x z =>
    simp only [hM, mapDomain.addMonoidHom_apply, mapDomain_single, dD_single, aug_single]
    rw [Fin.sum_univ_two]
    simp only [dface, act_M, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      δ_zero_pre]
    rw [show (1 : Fin 2) = 1 from rfl, δ_one_pre, δ_one_pre]
    simp only [vtx]
    simp [sub_eq_add_neg]

/-- **Positive-degree cycles of the models are boundaries.** -/
theorem exists_dD_eq {p q n : ℕ} (w : CD (M p q) (n + 1)) (hw : dD _ n w = 0) :
    ∃ y : CD (M p q) (n + 2), dD _ (n + 1) y = w := by
  refine ⟨hM p q (n + 1) w, ?_⟩
  have h := model_contraction p q n w
  rwa [hw, map_zero, add_zero] at h

/-- **`0`-chains of augmentation `0` are boundaries.** -/
theorem exists_dD_eq_of_aug {p q : ℕ} (w : CD (M p q) 0) (hw : aug _ w = 0) :
    ∃ y : CD (M p q) 1, dD _ 0 y = w := by
  refine ⟨hM p q 0 w, ?_⟩
  rw [model_contraction_zero, hw, single_zero, sub_zero]

end Diag

end StableAdams.EtaleHomotopyType
