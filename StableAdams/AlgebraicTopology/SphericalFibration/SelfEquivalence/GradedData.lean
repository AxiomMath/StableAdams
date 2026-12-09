module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.FixedSmashData
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Building continuous fixed-smash action data from graded data

`GradedData` records pointed compactly generated spaces `Vᵢ`, monoids `Mᵢ` (continuous out of the
k-product) acting on the right, the object and label tensors, and fixed symmetry labels `s_{i,j}`,
with the associativity, unit and symmetry identities stated as equalities of graded elements
(elements of `Σ n, V n` resp. `Σ n, M n`), so that no identification of flat ranks is hidden.

`GradedData.toFixedSmash` is the `FixedSmashData` whose object space is literally
`Σ i, Vᵢ` and whose arrow space is literally `Σ i, Vᵢ ×ₖ Mᵢ`, with the action-category structure
maps, the tensor `(x, y) ↦ x ⊗ y`, `(g, h) ↦ g ⊗ h` and the symmetry `σ(x, y) = (x ⊗ y, s_{|x|,|y|})`;
the coordinate homeomorphisms are identities.

Continuity out of k-products of sums is checked on compact Hausdorff tests, which split along the
clopen pieces of fixed grades (`continuous_kgen_two`).
-/

open CategoryTheory TopologicalSpace Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ContData

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar

/-! ### Compact tests on sums -/

/-- Transport along an equality of grades. -/
def castN {F : ℕ → Type u} {a b : ℕ} (e : a = b) (x : F a) : F b := e ▸ x

@[simp] lemma castN_rfl {F : ℕ → Type u} {a : ℕ} (e : a = a) (x : F a) : castN e x = x := rfl

lemma sig_castN {F : ℕ → Type u} {n m : ℕ} (e : n = m) (z : F n) : (⟨m, castN e z⟩ : Σ k, F k) = ⟨n, z⟩ := by
  subst e; rfl

lemma castN_of_sig {F : ℕ → Type u} {n m : ℕ} {a : F n} {b : F m} (h : (⟨n, a⟩ : Σ k, F k) = ⟨m, b⟩)
    (e : n = m) : castN e a = b := by
  subst e; exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

lemma eq_of_sig {F : ℕ → Type u} {n : ℕ} {a b : F n} (h : (⟨n, a⟩ : Σ k, F k) = ⟨n, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj_iff.1 h).2


/-- A continuous map from a compact Hausdorff space into a sum is continuous as soon as each of its
restrictions to the clopen pieces of fixed grade is. -/
theorem continuous_of_sigma_pieces {A : ℕ → Type u} [∀ i, TopologicalSpace (A i)]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K] {Z : Type*} [TopologicalSpace Z]
    (φ : K → Σ i, A i) (hφ : Continuous φ) (g : K → Z)
    (hg : ∀ (i : ℕ) (U : Set K), IsClopen U → ∀ a : U → A i, Continuous a →
      (∀ k : U, φ k = ⟨i, a k⟩) → Continuous (U.domRestrict g)) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro k
  set i := (φ k).1
  let U : Set K := φ ⁻¹' Set.range (Sigma.mk i)
  have hU : IsClopen U := (isClopen_range_sigmaMk (X := A) (i := i)).preimage hφ
  let e := (Topology.IsOpenEmbedding.sigmaMk (σ := A) (i := i)).isEmbedding.toHomeomorph
  let a : U → A i := fun k' => e.symm ⟨φ k', k'.2⟩
  have ha : Continuous a := e.symm.continuous.comp ((hφ.comp continuous_subtype_val).subtype_mk _)
  have hφa : ∀ k' : U, φ k' = ⟨i, a k'⟩ := fun k' =>
    (congrArg Subtype.val (e.apply_symm_apply ⟨φ k', k'.2⟩)).symm
  have hgU := hg i U hU a ha hφa
  have hk : k ∈ U := ⟨(φ k).2, rfl⟩
  exact ((continuousOn_iff_continuous_domRestrict.2 hgU).continuousAt (hU.isOpen.mem_nhds hk))

/-- **Continuity out of the k-ification, tested on compact pieces of fixed grades.** -/
theorem continuous_kgen_two {X : Type u} [TopologicalSpace X] {A B : ℕ → Type u}
    [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)] {Z : Type*} [TopologicalSpace Z]
    (p₁ : X → Σ i, A i) (p₂ : X → Σ j, B j) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂) (g : X → Z)
    (hg : ∀ (i j : ℕ) (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] (φ : S → X)
      (a : S → A i) (b : S → B j), Continuous φ → Continuous a → Continuous b →
      (∀ s, p₁ (φ s) = ⟨i, a s⟩) → (∀ s, p₂ (φ s) = ⟨j, b s⟩) → Continuous (g ∘ φ)) :
    Continuous[compactlyGenerated.{u} X, _] g := by
  refine continuous_from_compactlyGenerated g fun S φ => ?_
  refine continuous_of_sigma_pieces (p₁ ∘ φ) (hp₁.comp φ.continuous) _ fun i U hU a ha hφa => ?_
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  refine continuous_of_sigma_pieces (fun k : U => p₂ (φ k)) (hp₂.comp (φ.continuous.comp
    continuous_subtype_val)) _ fun j V hV b hb hφb => ?_
  have : CompactSpace V := isCompact_iff_compactSpace.1 hV.isClosed.isCompact
  exact hg i j V (fun k => φ k.1.1) (fun k => a k.1) b (φ.continuous.comp
    (continuous_subtype_val.comp continuous_subtype_val)) (ha.comp continuous_subtype_val) hb
    (fun k => hφa k.1) hφb

/-- A continuous map from a compact Hausdorff space is continuous into the k-ification. -/
lemma continuous_toKSpace {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {Y : Type u} [TopologicalSpace Y] {f : S → Y} (hf : Continuous f) :
    Continuous fun s => (show KSpace Y from f s) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_test_lift S Y f hf

/-- A continuous map from a compactly generated space is continuous into the k-ification. -/
lemma continuous_toKSpace_of_cg {S : Type u} [TopologicalSpace S] [UCompactlyGeneratedSpace.{u} S]
    {Y : Type u} [TopologicalSpace Y] {f : S → Y} (hf : Continuous f) :
    Continuous fun s => (show KSpace Y from f s) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff S Y f).1 hf

lemma continuous_ofKSpace {Y : Type u} [TopologicalSpace Y] :
    Continuous fun p : KSpace Y => (show Y from p) := continuous_kspace_val

/-! ### Graded data -/

/-- **Graded continuous action data**, with the coherence identities as equalities of graded
elements. -/
structure GradedData where
  V : ℕ → Type u
  M : ℕ → Type u
  [monM : ∀ i, Monoid (M i)]
  [topV : ∀ i, TopologicalSpace (V i)]
  [topM : ∀ i, TopologicalSpace (M i)]
  pt : ∀ i, V i
  cgV : ∀ i, UCompactlyGeneratedSpace.{u} (V i)
  subsingleton_V_zero : Subsingleton (V 0)
  subsingleton_M_zero : Subsingleton (M 0)
  continuous_mul : ∀ i, KContinuous₂ (fun g h : M i => g * h)
  act : ∀ i, V i → M i → V i
  act_one : ∀ i x, act i x 1 = x
  act_mul : ∀ i x g h, act i x (g * h) = act i (act i x g) h
  act_pt : ∀ i g, act i (pt i) g = pt i
  continuous_act : ∀ i, Continuous fun p : KSpace (V i × M i) =>
    act i (show V i × M i from p).1 (show V i × M i from p).2
  tV : ∀ i j, V i → V j → V (i + j)
  tM : ∀ i j, M i → M j → M (i + j)
  tM_one : ∀ i j, tM i j 1 1 = 1
  tM_mul : ∀ i j (g g' : M i) (h h' : M j), tM i j (g * g') (h * h') = tM i j g h * tM i j g' h'
  continuous_tV : ∀ i j, Continuous fun p : KSpace (V i × V j) =>
    tV i j (show V i × V j from p).1 (show V i × V j from p).2
  continuous_tM : ∀ i j, Continuous fun p : KSpace (M i × M j) =>
    tM i j (show M i × M j from p).1 (show M i × M j from p).2
  collapse_left : ∀ i j (y : V j), 0 < i → 0 < j → tV i j (pt i) y = pt (i + j)
  collapse_right : ∀ i j (x : V i), 0 < i → 0 < j → tV i j x (pt j) = pt (i + j)
  act_tV : ∀ i j x y g h, act (i + j) (tV i j x y) (tM i j g h) = tV i j (act i x g) (act j y h)
  tV_assoc : ∀ i j k (x : V i) (y : V j) (z : V k),
    (⟨i + j + k, tV _ _ (tV i j x y) z⟩ : Σ n, V n) = ⟨i + (j + k), tV _ _ x (tV j k y z)⟩
  tV_unit_left : ∀ j (y : V j), (⟨0 + j, tV 0 j (pt 0) y⟩ : Σ n, V n) = ⟨j, y⟩
  tV_unit_right : ∀ i (x : V i), (⟨i + 0, tV i 0 x (pt 0)⟩ : Σ n, V n) = ⟨i, x⟩
  tM_assoc : ∀ i j k (g : M i) (h : M j) (l : M k),
    (⟨i + j + k, tM _ _ (tM i j g h) l⟩ : Σ n, M n) = ⟨i + (j + k), tM _ _ g (tM j k h l)⟩
  tM_unit_left : ∀ j (h : M j), (⟨0 + j, tM 0 j 1 h⟩ : Σ n, M n) = ⟨j, h⟩
  tM_unit_right : ∀ i (g : M i), (⟨i + 0, tM i 0 g 1⟩ : Σ n, M n) = ⟨i, g⟩
  /-- the fixed symmetry labels -/
  s : ∀ i j, (M (i + j))ˣ
  s_act : ∀ i j (x : V i) (y : V j),
    (⟨i + j, act _ (tV i j x y) (s i j : M _)⟩ : Σ n, V n) = ⟨j + i, tV j i y x⟩
  s_natural : ∀ i j (g : M i) (h : M j),
    tM i j g h * (s i j : M _) = (s i j : M _) * castN (F := M) (Nat.add_comm j i) (tM j i h g)
  s_unit_left : ∀ j, (⟨0 + j, (s 0 j : M _)⟩ : Σ n, M n) = ⟨j, 1⟩
  s_unit_right : ∀ i, (⟨i + 0, (s i 0 : M _)⟩ : Σ n, M n) = ⟨i, 1⟩
  s_sym : ∀ i j, (s i j : M _) * castN (F := M) (Nat.add_comm j i) (s j i : M _) = 1
  hexagon : ∀ i j k, (⟨i + j + k, (s (i + j) k : M _)⟩ : Σ n, M n) =
    ⟨i + (j + k), tM i (j + k) 1 (s j k : M _) *
      castN (F := M) (by omega) (tM (i + k) j (s i k : M _) 1)⟩

namespace GradedData

variable (D : GradedData.{u})

attribute [instance] GradedData.monM GradedData.topV GradedData.topM

instance (i : ℕ) : UCompactlyGeneratedSpace.{u} (D.V i) := D.cgV i

/-- The object space `∐ Vᵢ`. -/
abbrev Ob : Type u := Σ i, D.V i

/-- The arrow space `∐ Vᵢ ×ₖ Mᵢ`. -/
abbrev Mor : Type u := Σ i, KSpace (D.V i × D.M i)

variable {D}

/-- The source point of an arrow. -/
def mx (f : D.Mor) : D.V f.1 := (show D.V f.1 × D.M f.1 from f.2).1

/-- The label of an arrow. -/
def mg (f : D.Mor) : D.M f.1 := (show D.V f.1 × D.M f.1 from f.2).2

variable (D) in
/-- The arrow `(i, x, g)`. -/
def mkA (i : ℕ) (x : D.V i) (g : D.M i) : D.Mor := ⟨i, show KSpace (D.V i × D.M i) from (x, g)⟩

@[simp] lemma mkA_fst (i : ℕ) (x : D.V i) (g : D.M i) : (D.mkA i x g).1 = i := rfl
@[simp] lemma mx_mkA (i : ℕ) (x : D.V i) (g : D.M i) : mx (D.mkA i x g) = x := rfl
@[simp] lemma mg_mkA (i : ℕ) (x : D.V i) (g : D.M i) : mg (D.mkA i x g) = g := rfl

lemma mkA_mx_mg (f : D.Mor) : D.mkA f.1 (mx f) (mg f) = f := rfl

/-- Arrows with equal graded points and equal graded labels are equal. -/
lemma mkA_eq_mkA {n m : ℕ} {x : D.V n} {y : D.V m} {g : D.M n} {h : D.M m}
    (hx : (⟨n, x⟩ : Σ k, D.V k) = ⟨m, y⟩) (hg : (⟨n, g⟩ : Σ k, D.M k) = ⟨m, h⟩) :
    D.mkA n x g = D.mkA m y h := by
  obtain ⟨e, hx'⟩ := Sigma.mk.inj_iff.1 hx
  subst e
  rw [eq_of_heq hx', eq_of_heq (Sigma.mk.inj_iff.1 hg).2]

variable (D)

/-! ### The action category -/

/-- **The action category** on `∐ Vᵢ` with arrows `∐ Vᵢ ×ₖ Mᵢ`. -/
def toArrowCat : ArrowCat.{u} where
  Ob := D.Ob
  Mor := D.Mor
  src f := ⟨f.1, mx f⟩
  tgt f := ⟨f.1, D.act f.1 (mx f) (mg f)⟩
  ident a := D.mkA a.1 a.2 1
  comp f g h := D.mkA f.1 (mx f) (mg f * castN (F := D.M) (congrArg Sigma.fst h).symm (mg g))
  src_ident _ := rfl
  tgt_ident a := by
    change (⟨a.1, D.act a.1 a.2 1⟩ : D.Ob) = a
    rw [D.act_one]
  src_comp _ _ _ := rfl
  tgt_comp f g h := by
    obtain ⟨i, f⟩ := f
    obtain ⟨j, g⟩ := g
    have e : i = j := congrArg Sigma.fst h
    subst e
    have hy : D.act i (mx (⟨i, f⟩ : D.Mor)) (mg (⟨i, f⟩ : D.Mor)) = mx (⟨i, g⟩ : D.Mor) :=
      eq_of_heq (Sigma.mk.inj_iff.1 h).2
    change (⟨i, D.act i (mx (⟨i, f⟩ : D.Mor)) (mg (⟨i, f⟩ : D.Mor) * mg (⟨i, g⟩ : D.Mor))⟩ : D.Ob) =
      ⟨i, D.act i (mx (⟨i, g⟩ : D.Mor)) (mg (⟨i, g⟩ : D.Mor))⟩
    rw [D.act_mul, hy]
  ident_comp f := by
    change D.mkA f.1 (mx f) (1 * mg f) = f
    rw [one_mul]; rfl
  comp_ident f := by
    change D.mkA f.1 (mx f) (mg f * 1) = f
    rw [mul_one]; rfl
  assoc f g k h₁ h₂ := by
    obtain ⟨i, f⟩ := f
    obtain ⟨j, g⟩ := g
    obtain ⟨l, k⟩ := k
    have e₁ : i = j := congrArg Sigma.fst h₁
    have e₂ : j = l := congrArg Sigma.fst h₂
    subst e₁ e₂
    change D.mkA i _ (mg (⟨i, f⟩ : D.Mor) * mg (⟨i, g⟩ : D.Mor) * mg (⟨i, k⟩ : D.Mor)) =
      D.mkA i _ (mg (⟨i, f⟩ : D.Mor) * (mg (⟨i, g⟩ : D.Mor) * mg (⟨i, k⟩ : D.Mor)))
    rw [mul_assoc]; rfl

/-! ### The permutative structure -/

lemma tgt_eq (f : D.Mor) : D.toArrowCat.tgt f = ⟨f.1, D.act f.1 (mx f) (mg f)⟩ := rfl

/-- **The permutative category** of graded data. -/
def toPermCat : PermCat.{u} where
  toArrowCat := D.toArrowCat
  unit := ⟨0, D.pt 0⟩
  tensorOb a b := ⟨a.1 + b.1, D.tV a.1 b.1 a.2 b.2⟩
  tensorMor f g := D.mkA (f.1 + g.1) (D.tV f.1 g.1 (mx f) (mx g)) (D.tM f.1 g.1 (mg f) (mg g))
  src_tensor _ _ := rfl
  tgt_tensor f g := by
    change (⟨f.1 + g.1, D.act _ (D.tV f.1 g.1 (mx f) (mx g)) (D.tM f.1 g.1 (mg f) (mg g))⟩ : D.Ob) = _
    rw [D.act_tV]; rfl
  tensor_ident a b := by
    change D.mkA _ _ (D.tM a.1 b.1 1 1) = _
    rw [D.tM_one]; rfl
  tensor_comp f f' g g' h h' := by
    obtain ⟨i, f⟩ := f
    obtain ⟨i', f'⟩ := f'
    obtain ⟨j, g⟩ := g
    obtain ⟨j', g'⟩ := g'
    have e : i = i' := congrArg Sigma.fst h
    have e' : j = j' := congrArg Sigma.fst h'
    subst e e'
    change D.mkA _ _ (D.tM i j (mg (⟨i, f⟩ : D.Mor) * mg (⟨i, f'⟩ : D.Mor))
        (mg (⟨j, g⟩ : D.Mor) * mg (⟨j, g'⟩ : D.Mor))) =
      D.mkA _ _ (D.tM i j (mg (⟨i, f⟩ : D.Mor)) (mg (⟨j, g⟩ : D.Mor)) *
        D.tM i j (mg (⟨i, f'⟩ : D.Mor)) (mg (⟨j, g'⟩ : D.Mor)))
    rw [D.tM_mul]; rfl
  tensorOb_assoc a b c := D.tV_assoc a.1 b.1 c.1 a.2 b.2 c.2
  tensorMor_assoc f g k := mkA_eq_mkA (D.tV_assoc _ _ _ _ _ _) (D.tM_assoc _ _ _ _ _ _)
  unit_tensorOb a := D.tV_unit_left a.1 a.2
  tensorOb_unit a := D.tV_unit_right a.1 a.2
  unit_tensorMor f := mkA_eq_mkA (D.tV_unit_left _ _) (D.tM_unit_left _ _)
  tensorMor_unit f := mkA_eq_mkA (D.tV_unit_right _ _) (D.tM_unit_right _ _)
  sym a b := D.mkA (a.1 + b.1) (D.tV a.1 b.1 a.2 b.2) (D.s a.1 b.1).val
  src_sym _ _ := rfl
  tgt_sym a b := D.s_act a.1 b.1 a.2 b.2
  sym_natural f g := by
    obtain ⟨i, f⟩ := f
    obtain ⟨j, g⟩ := g
    change D.mkA (i + j) _ (D.tM i j (mg (⟨i, f⟩ : D.Mor)) (mg (⟨j, g⟩ : D.Mor)) * (D.s i j).val) =
      D.mkA (i + j) _ ((D.s i j).val * castN (F := D.M) (a := j + i) (b := i + j) (Nat.add_comm j i)
        (D.tM j i (mg (⟨j, g⟩ : D.Mor)) (mg (⟨i, f⟩ : D.Mor))))
    rw [D.s_natural]; rfl
  sym_unit_left a := mkA_eq_mkA (D.tV_unit_left _ _) (D.s_unit_left _)
  sym_unit_right a := mkA_eq_mkA (D.tV_unit_right _ _) (D.s_unit_right _)
  sym_sym a b := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    change D.mkA (i + j) (D.tV i j x y) ((D.s i j).val *
        castN (F := D.M) (a := j + i) (b := i + j) (Nat.add_comm j i) (D.s j i).val) =
      D.mkA (i + j) (D.tV i j x y) 1
    rw [D.s_sym]
  hexagon a b c := mkA_eq_mkA (D.tV_assoc _ _ _ _ _ _) (D.hexagon a.1 b.1 c.1)

/-! ### Continuity -/

lemma continuous_mx_i (i : ℕ) : Continuous fun p : KSpace (D.V i × D.M i) => (show D.V i × D.M i from p).1 :=
  continuous_fst.comp continuous_ofKSpace

lemma continuous_mg_i (i : ℕ) : Continuous fun p : KSpace (D.V i × D.M i) => (show D.V i × D.M i from p).2 :=
  continuous_snd.comp continuous_ofKSpace

instance : TopologicalSpace D.toPermCat.Ob := inferInstanceAs (TopologicalSpace D.Ob)
instance : TopologicalSpace D.toPermCat.Mor := inferInstanceAs (TopologicalSpace D.Mor)
instance : TopologicalSpace D.toArrowCat.Ob := inferInstanceAs (TopologicalSpace D.Ob)
instance : TopologicalSpace D.toArrowCat.Mor := inferInstanceAs (TopologicalSpace D.Mor)

theorem ksrc_cont : Continuous (D.toArrowCat.src) := continuous_sigma fun i => continuous_sigmaMk.comp (D.continuous_mx_i i)

theorem ktgt_cont : Continuous (D.toArrowCat.tgt) := continuous_sigma fun i => continuous_sigmaMk.comp (D.continuous_act i)

theorem kident_cont : Continuous (D.toArrowCat.ident) := continuous_sigma fun i =>
  continuous_sigmaMk.comp (continuous_toKSpace_of_cg (Y := D.V i × D.M i)
    (f := fun x => (x, (1 : D.M i))) (continuous_id.prodMk continuous_const))

theorem kcomp_cont : Continuous[compactlyGenerated.{u} {p : D.Mor × D.Mor // D.toArrowCat.tgt p.1 = D.toArrowCat.src p.2}, inferInstance]
    (fun p => D.toArrowCat.comp p.1.1 p.1.2 p.2) := by
  refine continuous_kgen_two (A := fun i => KSpace (D.V i × D.M i))
    (B := fun i => KSpace (D.V i × D.M i)) (fun p => p.1.1) (fun p => p.1.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val) _ ?_
  intro i j S _ _ _ φ a b hφ ha hb h₁ h₂
  rcases isEmpty_or_nonempty S with hS | hS
  · exact continuous_def.2 fun U _ => by rw [Set.eq_empty_of_isEmpty (_ ⁻¹' U)]; exact isOpen_empty
  obtain ⟨s₀⟩ := hS
  have hij : j = i := by
    have := congrArg Sigma.fst (φ s₀).2
    rw [show (φ s₀).1.1 = _ from h₁ s₀, show (φ s₀).1.2 = _ from h₂ s₀] at this
    exact this.symm
  subst hij
  have key : ∀ s, D.toArrowCat.comp (φ s).1.1 (φ s).1.2 (φ s).2 =
      D.mkA j (show D.V j × D.M j from a s).1
        ((show D.V j × D.M j from a s).2 * (show D.V j × D.M j from b s).2) := by
    intro s
    have e₁ := h₁ s
    have e₂ := h₂ s
    generalize φ s = p at e₁ e₂ ⊢
    obtain ⟨⟨f, g⟩, h⟩ := p
    simp only at e₁ e₂
    subst e₁ e₂
    rfl
  refine (continuous_sigmaMk.comp (continuous_toKSpace
    (((D.continuous_mx_i j).comp ha).prodMk ((D.continuous_mul j).comp (continuous_toKSpace
      (((D.continuous_mg_i j).comp ha).prodMk ((D.continuous_mg_i j).comp hb))))))).congr ?_
  intro s
  exact (key s).symm

theorem ktensorOb_cont : Continuous[compactlyGenerated.{u} (D.Ob × D.Ob), inferInstance]
    (fun p : D.Ob × D.Ob => D.toPermCat.tensorOb p.1 p.2) := by
  refine continuous_kgen_two (A := D.V) (B := D.V) (fun p => p.1) (fun p => p.2)
    continuous_fst continuous_snd _ ?_
  intro i j S _ _ _ φ a b hφ ha hb h₁ h₂
  have key : ∀ s, (fun p : D.Ob × D.Ob => (⟨p.1.1 + p.2.1, D.tV p.1.1 p.2.1 p.1.2 p.2.2⟩ : D.Ob)) (φ s) =
      ⟨i + j, D.tV i j (a s) (b s)⟩ := by
    intro s
    have e : φ s = (⟨i, a s⟩, ⟨j, b s⟩) := Prod.ext (h₁ s) (h₂ s)
    rw [e]
  refine (continuous_sigmaMk.comp ((D.continuous_tV i j).comp
    (continuous_toKSpace (ha.prodMk hb)))).congr ?_
  intro s
  exact (key s).symm

theorem ktensorMor_cont : Continuous[compactlyGenerated.{u} (D.Mor × D.Mor), inferInstance]
    (fun p : D.Mor × D.Mor => D.toPermCat.tensorMor p.1 p.2) := by
  refine continuous_kgen_two (A := fun i => KSpace (D.V i × D.M i))
    (B := fun i => KSpace (D.V i × D.M i)) (fun p => p.1) (fun p => p.2)
    continuous_fst continuous_snd _ ?_
  intro i j S _ _ _ φ a b hφ ha hb h₁ h₂
  have key : ∀ s, (fun p : D.Mor × D.Mor => D.mkA (p.1.1 + p.2.1) (D.tV p.1.1 p.2.1 (mx p.1) (mx p.2))
      (D.tM p.1.1 p.2.1 (mg p.1) (mg p.2))) (φ s) =
      D.mkA (i + j) (D.tV i j (show D.V i × D.M i from a s).1 (show D.V j × D.M j from b s).1)
        (D.tM i j (show D.V i × D.M i from a s).2 (show D.V j × D.M j from b s).2) := by
    intro s
    have e : φ s = (⟨i, a s⟩, ⟨j, b s⟩) := Prod.ext (h₁ s) (h₂ s)
    rw [e]; rfl
  refine (continuous_sigmaMk.comp (continuous_toKSpace
    (((D.continuous_tV i j).comp (continuous_toKSpace (((D.continuous_mx_i i).comp ha).prodMk
      ((D.continuous_mx_i j).comp hb)))).prodMk
    ((D.continuous_tM i j).comp (continuous_toKSpace (((D.continuous_mg_i i).comp ha).prodMk
      ((D.continuous_mg_i j).comp hb))))))).congr ?_
  intro s
  exact (key s).symm

theorem ksym_cont : Continuous[compactlyGenerated.{u} (D.Ob × D.Ob), inferInstance]
    (fun p : D.Ob × D.Ob => D.toPermCat.sym p.1 p.2) := by
  refine continuous_kgen_two (A := D.V) (B := D.V) (fun p => p.1) (fun p => p.2)
    continuous_fst continuous_snd _ ?_
  intro i j S _ _ _ φ a b hφ ha hb h₁ h₂
  have key : ∀ s, (fun p : D.Ob × D.Ob => D.mkA (p.1.1 + p.2.1) (D.tV p.1.1 p.2.1 p.1.2 p.2.2)
      (D.s p.1.1 p.2.1).val) (φ s) = D.mkA (i + j) (D.tV i j (a s) (b s)) (D.s i j).val := by
    intro s
    have e : φ s = (⟨i, a s⟩, ⟨j, b s⟩) := Prod.ext (h₁ s) (h₂ s)
    rw [e]
  refine (continuous_sigmaMk.comp (continuous_toKSpace
    (((D.continuous_tV i j).comp (continuous_toKSpace (ha.prodMk hb))).prodMk
      (continuous_const (y := (D.s i j).val))))).congr ?_
  intro s
  exact (key s).symm

/-- **Continuous fixed-smash action data of graded data**: objects `∐ Vᵢ`, arrows `∐ Vᵢ ×ₖ Mᵢ`
literally, with identity coordinate homeomorphisms. -/
def toFixedSmash : FixedSmashData.{u} where
  toPermCat := D.toPermCat
  topOb := (inferInstance : TopologicalSpace D.Ob)
  topMor := (inferInstance : TopologicalSpace D.Mor)
  cgOb := inferInstanceAs (UCompactlyGeneratedSpace.{u} D.Ob)
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{u} D.Mor)
  continuous_src := D.ksrc_cont
  continuous_tgt := D.ktgt_cont
  continuous_ident := D.kident_cont
  continuous_comp := D.kcomp_cont
  continuous_tensorOb := D.ktensorOb_cont
  continuous_tensorMor := D.ktensorMor_cont
  continuous_sym := D.ksym_cont
  V := D.V
  M := D.M
  pt := D.pt
  cgV := D.cgV
  subsingleton_V_zero := D.subsingleton_V_zero
  subsingleton_M_zero := D.subsingleton_M_zero
  continuous_mul := D.continuous_mul
  act := D.act
  act_one := D.act_one
  act_mul := D.act_mul
  act_pt := D.act_pt
  continuous_act := D.continuous_act
  obEquiv := Homeomorph.refl _
  morEquiv := Homeomorph.refl _
  src_eq _ := rfl
  tgt_eq _ := rfl
  ident_eq _ := rfl
  comp_eq f g h e := rfl
  tV := D.tV
  tM := D.tM
  tM_one := D.tM_one
  tM_mul := D.tM_mul
  continuous_tV := D.continuous_tV
  continuous_tM := D.continuous_tM
  collapse_left := D.collapse_left
  collapse_right := D.collapse_right
  unit_eq := rfl
  tensorOb_eq _ _ := rfl
  tensorMor_eq _ _ := rfl
  s := D.s
  sym_eq _ _ := rfl

@[simp] lemma toFixedSmash_V : D.toFixedSmash.V = D.V := rfl
@[simp] lemma toFixedSmash_M : D.toFixedSmash.M = D.M := rfl

lemma toFixedSmash_Ob : D.toFixedSmash.Ob = D.Ob := rfl
lemma toFixedSmash_Mor : D.toFixedSmash.Mor = D.Mor := rfl

/-- The symmetry label is the fixed `s_{|a|,|b|}`. -/
lemma sym_toFixedSmash (a b : D.Ob) :
    D.toFixedSmash.sym a b = D.mkA (a.1 + b.1) (D.tV a.1 b.1 a.2 b.2) (D.s a.1 b.1).val := rfl

end GradedData

end StableAdams.ConnectiveComplexKTheory.ContData
