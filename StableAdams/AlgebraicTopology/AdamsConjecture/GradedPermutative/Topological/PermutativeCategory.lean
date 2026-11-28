module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.Basic
public import StableAdams.CategoryTheory.Monoidal.Permutative.GradedTopological
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.Sigma
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# The graded topological permutative category of graded topological data

From pointwise graded topological permutative data `D : GradedTopData` we build
the permutative category with objects `∐ Xⁱ` and arrows `∐ Xⁱ ×_k G_i`
(`GradedTopData.toPermCat`), its continuous structure (`toContPermCat`) and the graded topological
permutative category (`toGradedTPC`) with identity coordinate homeomorphisms.
-/

open StableAdams.SectionedFibrationClassification TopologicalSpace

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedTopData

variable (D : GradedTopData)

/-- Objects `∐ Xⁱ`. -/
abbrev Ob : Type := Σ i, D.X i

/-- Arrows `∐ Xⁱ ×_k G_i`. -/
abbrev Mor : Type := Σ i, KSpace (D.X i × D.G i)

/-- The arrow with coordinates `(i, x, g)`. -/
def mkM (i : ℕ) (x : D.X i) (g : D.G i) : D.Mor := ⟨i, show KSpace (D.X i × D.G i) from (x, g)⟩

variable {D}

/-- The source point of an arrow. -/
def mx (m : D.Mor) : D.X m.1 := (show D.X m.1 × D.G m.1 from m.2).1

/-- The label of an arrow. -/
def mg (m : D.Mor) : D.G m.1 := (show D.X m.1 × D.G m.1 from m.2).2

lemma mor_eta (m : D.Mor) : D.mkM m.1 (mx m) (mg m) = m := rfl

lemma exists_mkM (m : D.Mor) : ∃ i x g, m = D.mkM i x g := ⟨m.1, mx m, mg m, rfl⟩

@[simp] lemma mkM_fst (i : ℕ) (x : D.X i) (g : D.G i) : (D.mkM i x g).1 = i := rfl
@[simp] lemma mx_mkM (i : ℕ) (x : D.X i) (g : D.G i) : mx (D.mkM i x g) = x := rfl
@[simp] lemma mg_mkM (i : ℕ) (x : D.X i) (g : D.G i) : mg (D.mkM i x g) = g := rfl

lemma ob_eq_of_cast {i j : ℕ} (h : i = j) {x : D.X i} {y : D.X j} (hx : (h ▸ x : D.X j) = y) :
    (⟨i, x⟩ : D.Ob) = ⟨j, y⟩ := by
  subst h; subst hx; rfl

lemma mkM_eq_of_cast {i j : ℕ} (h : i = j) {x : D.X i} {y : D.X j} {g : D.G i} {g' : D.G j}
    (hx : (h ▸ x : D.X j) = y) (hg : (h ▸ g : D.G j) = g') : D.mkM i x g = D.mkM j y g' := by
  subst h; subst hx; subst hg; rfl

lemma castX_symm' {i j : ℕ} (h : j = i) (x : D.X i) : (h ▸ (h.symm ▸ x : D.X j) : D.X i) = x := by
  subst h; rfl

lemma castG_symm' {i j : ℕ} (h : j = i) (x : D.G i) : (h ▸ (h.symm ▸ x : D.G j) : D.G i) = x := by
  subst h; rfl

lemma castG_one {i j : ℕ} (h : i = j) : (h ▸ (1 : D.G i) : D.G j) = 1 := by subst h; rfl

variable (D)

/-! ### Structure maps -/

/-- Source. -/
def src (m : D.Mor) : D.Ob := ⟨m.1, mx m⟩

/-- Target (right action). -/
def tgt (m : D.Mor) : D.Ob := ⟨m.1, D.act m.1 (mx m) (mg m)⟩

/-- Identity arrows. -/
def ident (a : D.Ob) : D.Mor := D.mkM a.1 a.2 1

lemma fst_eq_of_tgt_eq_src {f g : D.Mor} (h : D.tgt f = D.src g) : g.1 = f.1 :=
  (congrArg Sigma.fst h).symm

/-- Composition (labels multiply). -/
def comp (f g : D.Mor) (h : D.tgt f = D.src g) : D.Mor :=
  D.mkM f.1 (mx f) (mg f * ((D.fst_eq_of_tgt_eq_src h) ▸ mg g : D.G f.1))

/-- The unit object `∗ ∈ X⁰`. -/
def unit : D.Ob := ⟨0, D.pt 0⟩

/-- Tensor of objects. -/
def tensorOb (a b : D.Ob) : D.Ob := ⟨a.1 + b.1, D.tX a.1 b.1 a.2 b.2⟩

/-- Tensor of arrows. -/
def tensorMor (f g : D.Mor) : D.Mor :=
  D.mkM (f.1 + g.1) (D.tX f.1 g.1 (mx f) (mx g)) (D.tG f.1 g.1 (mg f) (mg g))

/-- Symmetry. -/
def sym (a b : D.Ob) : D.Mor := D.mkM (a.1 + b.1) (D.tX a.1 b.1 a.2 b.2) (D.sig a.1 b.1 a.2 b.2)

@[simp] lemma src_mkM (i : ℕ) (x : D.X i) (g : D.G i) : D.src (D.mkM i x g) = ⟨i, x⟩ := rfl
@[simp] lemma tgt_mkM (i : ℕ) (x : D.X i) (g : D.G i) :
    D.tgt (D.mkM i x g) = ⟨i, D.act i x g⟩ := rfl
@[simp] lemma ident_mk (i : ℕ) (x : D.X i) : D.ident ⟨i, x⟩ = D.mkM i x 1 := rfl
@[simp] lemma tensorOb_mk (i j : ℕ) (x : D.X i) (y : D.X j) :
    D.tensorOb ⟨i, x⟩ ⟨j, y⟩ = ⟨i + j, D.tX i j x y⟩ := rfl
@[simp] lemma tensorMor_mkM (i j : ℕ) (x : D.X i) (g : D.G i) (y : D.X j) (h : D.G j) :
    D.tensorMor (D.mkM i x g) (D.mkM j y h) = D.mkM (i + j) (D.tX i j x y) (D.tG i j g h) := rfl
@[simp] lemma sym_mk (i j : ℕ) (x : D.X i) (y : D.X j) :
    D.sym ⟨i, x⟩ ⟨j, y⟩ = D.mkM (i + j) (D.tX i j x y) (D.sig i j x y) := rfl

lemma comp_mkM (i : ℕ) (x y : D.X i) (g h : D.G i)
    (e : D.tgt (D.mkM i x g) = D.src (D.mkM i y h)) :
    D.comp (D.mkM i x g) (D.mkM i y h) e = D.mkM i x (g * h) := rfl

/-- Composable pairs live in one grade, with `y = x · g`. -/
lemma eq_of_tgt_eq_src {i j : ℕ} {x : D.X i} {y : D.X j} {g : D.G i} {h : D.G j}
    (e : D.tgt (D.mkM i x g) = D.src (D.mkM j y h)) :
    ∃ hij : i = j, (hij ▸ D.act i x g : D.X j) = y := by
  have hij : i = j := congrArg Sigma.fst e
  subst hij
  refine ⟨rfl, ?_⟩
  have := (Sigma.mk.inj_iff.1 e).2
  exact eq_of_heq this

/-! ### Axioms -/

lemma src_ident (a : D.Ob) : D.src (D.ident a) = a := rfl

lemma tgt_ident (a : D.Ob) : D.tgt (D.ident a) = a := by
  obtain ⟨i, x⟩ := a
  show (⟨i, D.act i x 1⟩ : D.Ob) = ⟨i, x⟩
  rw [D.act_one]

lemma src_comp (f g : D.Mor) (h : D.tgt f = D.src g) : D.src (D.comp f g h) = D.src f := rfl

lemma tgt_comp (f g : D.Mor) (h : D.tgt f = D.src g) : D.tgt (D.comp f g h) = D.tgt g := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  obtain ⟨j, y, b, rfl⟩ := exists_mkM g
  obtain ⟨hij, hy⟩ := D.eq_of_tgt_eq_src h
  subst hij; subst hy
  rw [comp_mkM]
  show (⟨i, D.act i x (a * b)⟩ : D.Ob) = ⟨i, D.act i (D.act i x a) b⟩
  rw [D.act_mul]

lemma ident_comp (f : D.Mor) : D.comp (D.ident (D.src f)) f (D.tgt_ident _) = f := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  show D.mkM i x (1 * a) = D.mkM i x a
  rw [one_mul]

lemma comp_ident (f : D.Mor) : D.comp f (D.ident (D.tgt f)) (D.src_ident _).symm = f := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  show D.mkM i x (a * 1) = D.mkM i x a
  rw [mul_one]

lemma assoc (f g k : D.Mor) (h₁ : D.tgt f = D.src g) (h₂ : D.tgt g = D.src k) :
    D.comp (D.comp f g h₁) k ((D.tgt_comp f g h₁).trans h₂) =
      D.comp f (D.comp g k h₂) (h₁.trans (D.src_comp g k h₂).symm) := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  obtain ⟨j, y, b, rfl⟩ := exists_mkM g
  obtain ⟨l, z, c, rfl⟩ := exists_mkM k
  obtain ⟨hij, -⟩ := D.eq_of_tgt_eq_src h₁
  subst hij
  obtain ⟨hil, -⟩ := D.eq_of_tgt_eq_src h₂
  subst hil
  show D.mkM i x (a * b * c) = D.mkM i x (a * (b * c))
  rw [mul_assoc]

lemma src_tensor (f g : D.Mor) : D.src (D.tensorMor f g) = D.tensorOb (D.src f) (D.src g) := rfl

lemma tgt_tensor (f g : D.Mor) : D.tgt (D.tensorMor f g) = D.tensorOb (D.tgt f) (D.tgt g) := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  obtain ⟨j, y, b, rfl⟩ := exists_mkM g
  show (⟨i + j, D.act (i + j) (D.tX i j x y) (D.tG i j a b)⟩ : D.Ob) =
    ⟨i + j, D.tX i j (D.act i x a) (D.act j y b)⟩
  rw [D.tX_act]

lemma tensor_ident (a b : D.Ob) : D.tensorMor (D.ident a) (D.ident b) = D.ident (D.tensorOb a b) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  show D.mkM (i + j) (D.tX i j x y) (D.tG i j 1 1) = D.mkM (i + j) (D.tX i j x y) 1
  rw [D.tG_one]

lemma tensor_comp (f f' g g' : D.Mor) (h : D.tgt f = D.src f') (h' : D.tgt g = D.src g') :
    D.tensorMor (D.comp f f' h) (D.comp g g' h') =
      D.comp (D.tensorMor f g) (D.tensorMor f' g') (by rw [tgt_tensor, src_tensor, h, h']) := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  obtain ⟨i', x', a', rfl⟩ := exists_mkM f'
  obtain ⟨j, y, b, rfl⟩ := exists_mkM g
  obtain ⟨j', y', b', rfl⟩ := exists_mkM g'
  obtain ⟨hi, -⟩ := D.eq_of_tgt_eq_src h
  subst hi
  obtain ⟨hj, -⟩ := D.eq_of_tgt_eq_src h'
  subst hj
  show D.mkM (i + j) (D.tX i j x y) (D.tG i j (a * a') (b * b')) =
    D.mkM (i + j) (D.tX i j x y) (D.tG i j a b * D.tG i j a' b')
  rw [D.tG_mul]

lemma tensorOb_assoc (a b c : D.Ob) :
    D.tensorOb (D.tensorOb a b) c = D.tensorOb a (D.tensorOb b c) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  obtain ⟨k, z⟩ := c
  exact D.ob_eq_of_cast (Nat.add_assoc i j k) (D.tX_assoc i j k x y z)

lemma tensorMor_assoc (f g k : D.Mor) :
    D.tensorMor (D.tensorMor f g) k = D.tensorMor f (D.tensorMor g k) := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  obtain ⟨j, y, b, rfl⟩ := exists_mkM g
  obtain ⟨l, z, c, rfl⟩ := exists_mkM k
  exact D.mkM_eq_of_cast (Nat.add_assoc i j l) (D.tX_assoc i j l x y z) (D.tG_assoc i j l a b c)

lemma unit_tensorOb (a : D.Ob) : D.tensorOb D.unit a = a := by
  obtain ⟨j, y⟩ := a
  refine D.ob_eq_of_cast (Nat.zero_add j) ?_
  show (Nat.zero_add j ▸ D.tX 0 j (D.pt 0) y : D.X j) = y
  rw [D.tX_unit_left]
  exact D.castX_symm' (Nat.zero_add j) y

lemma tensorOb_unit (a : D.Ob) : D.tensorOb a D.unit = a := by
  obtain ⟨i, x⟩ := a
  show (⟨i + 0, D.tX i 0 x (D.pt 0)⟩ : D.Ob) = ⟨i, x⟩
  rw [D.tX_unit_right]; rfl

lemma unit_tensorMor (f : D.Mor) : D.tensorMor (D.ident D.unit) f = f := by
  obtain ⟨j, y, b, rfl⟩ := exists_mkM f
  refine D.mkM_eq_of_cast (Nat.zero_add j) ?_ ?_
  · show (Nat.zero_add j ▸ D.tX 0 j (D.pt 0) y : D.X j) = y
    rw [D.tX_unit_left]
    exact D.castX_symm' (Nat.zero_add j) y
  · show (Nat.zero_add j ▸ D.tG 0 j 1 b : D.G j) = b
    rw [D.tG_unit_left]
    exact D.castG_symm' (Nat.zero_add j) b

lemma tensorMor_unit (f : D.Mor) : D.tensorMor f (D.ident D.unit) = f := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  show D.mkM (i + 0) (D.tX i 0 x (D.pt 0)) (D.tG i 0 a 1) = D.mkM i x a
  rw [D.tX_unit_right, D.tG_unit_right]; rfl

lemma src_sym (a b : D.Ob) : D.src (D.sym a b) = D.tensorOb a b := rfl

lemma tgt_sym (a b : D.Ob) : D.tgt (D.sym a b) = D.tensorOb b a := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  show (⟨i + j, D.act (i + j) (D.tX i j x y) (D.sig i j x y)⟩ : D.Ob) = ⟨j + i, D.tX j i y x⟩
  rw [D.sig_tgt]
  exact (D.ob_eq_of_cast (Nat.add_comm j i) rfl).symm

lemma sym_natural (f g : D.Mor) :
    D.comp (D.tensorMor f g) (D.sym (D.tgt f) (D.tgt g)) (by rw [tgt_tensor, src_sym]) =
      D.comp (D.sym (D.src f) (D.src g)) (D.tensorMor g f) (by rw [tgt_sym, src_tensor]) := by
  obtain ⟨i, x, a, rfl⟩ := exists_mkM f
  obtain ⟨j, y, b, rfl⟩ := exists_mkM g
  show D.mkM (i + j) (D.tX i j x y) (D.tG i j a b * D.sig i j (D.act i x a) (D.act j y b)) =
    D.mkM (i + j) (D.tX i j x y) (D.sig i j x y * (Nat.add_comm j i ▸ D.tG j i b a : D.G (i + j)))
  rw [D.sig_natural]

lemma sym_unit_left (a : D.Ob) : D.sym D.unit a = D.ident a := by
  obtain ⟨j, y⟩ := a
  refine D.mkM_eq_of_cast (Nat.zero_add j) ?_ ?_
  · show (Nat.zero_add j ▸ D.tX 0 j (D.pt 0) y : D.X j) = y
    rw [D.tX_unit_left]
    exact D.castX_symm' (Nat.zero_add j) y
  · show (Nat.zero_add j ▸ D.sig 0 j (D.pt 0) y : D.G j) = 1
    rw [D.sig_unit_left]
    exact D.castG_one _

lemma sym_unit_right (a : D.Ob) : D.sym a D.unit = D.ident a := by
  obtain ⟨i, x⟩ := a
  show D.mkM (i + 0) (D.tX i 0 x (D.pt 0)) (D.sig i 0 x (D.pt 0)) = D.mkM i x 1
  rw [D.tX_unit_right, D.sig_unit_right]; rfl

lemma sym_sym (a b : D.Ob) :
    D.comp (D.sym a b) (D.sym b a) (by rw [tgt_sym, src_sym]) = D.ident (D.tensorOb a b) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  show D.mkM (i + j) (D.tX i j x y)
      (D.sig i j x y * (Nat.add_comm j i ▸ D.sig j i y x : D.G (i + j))) =
    D.mkM (i + j) (D.tX i j x y) 1
  rw [D.sig_sig]

lemma hexagon' (a b c : D.Ob) : D.sym (D.tensorOb a b) c =
    D.comp (D.tensorMor (D.ident a) (D.sym b c)) (D.tensorMor (D.sym a c) (D.ident b))
      (by rw [tgt_tensor, src_tensor, tgt_ident, tgt_sym, src_sym, src_ident, tensorOb_assoc]) := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  obtain ⟨k, z⟩ := c
  show D.mkM (i + j + k) (D.tX (i + j) k (D.tX i j x y) z) (D.sig (i + j) k (D.tX i j x y) z) =
    D.mkM (i + (j + k)) (D.tX i (j + k) x (D.tX j k y z))
      (D.tG i (j + k) 1 (D.sig j k y z) *
        (rankHex i j k ▸ D.tG (i + k) j (D.sig i k x z) 1 : D.G (i + (j + k))))
  exact D.mkM_eq_of_cast (Nat.add_assoc i j k) (D.tX_assoc i j k x y z) (D.hexagon i j k x y z)

/-- The permutative category with objects `∐ Xⁱ` and arrows `∐ Xⁱ ×_k G_i`. -/
def toPermCat : StableAdams.SectionedFibrationClassification.PermCat.{0} where
  Ob := D.Ob
  Mor := D.Mor
  src := D.src
  tgt := D.tgt
  ident := D.ident
  comp := D.comp
  src_ident := D.src_ident
  tgt_ident := D.tgt_ident
  src_comp := D.src_comp
  tgt_comp := D.tgt_comp
  ident_comp := D.ident_comp
  comp_ident := D.comp_ident
  assoc := D.assoc
  unit := D.unit
  tensorOb := D.tensorOb
  tensorMor := D.tensorMor
  src_tensor := D.src_tensor
  tgt_tensor := D.tgt_tensor
  tensor_ident := D.tensor_ident
  tensor_comp := D.tensor_comp
  tensorOb_assoc := D.tensorOb_assoc
  tensorMor_assoc := D.tensorMor_assoc
  unit_tensorOb := D.unit_tensorOb
  tensorOb_unit := D.tensorOb_unit
  unit_tensorMor := D.unit_tensorMor
  tensorMor_unit := D.tensorMor_unit
  sym := D.sym
  src_sym := D.src_sym
  tgt_sym := D.tgt_sym
  sym_natural := D.sym_natural
  sym_unit_left := D.sym_unit_left
  sym_unit_right := D.sym_unit_right
  sym_sym := D.sym_sym
  hexagon := D.hexagon'

/-! ### Continuity -/

section continuity

open KTest

lemma continuous_src : Continuous D.src :=
  continuous_sigma fun _ => continuous_sigmaMk.comp (continuous_fst.comp continuous_kspace_val')

lemma continuous_tgt : Continuous D.tgt :=
  continuous_sigma fun i => continuous_sigmaMk.comp (D.continuous_act i)

lemma continuous_ident : Continuous D.ident := by
  refine continuous_sigma fun i => ?_
  have := D.cgX i
  exact continuous_sigmaMk.comp ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (D.X i)
    (D.X i × D.G i) fun x => (x, 1)).1 (continuous_id.prodMk continuous_const))

lemma comp_eq_of_eq (f g : D.Mor) (h : D.tgt f = D.src g) {i : ℕ} (u v : KSpace (D.X i × D.G i))
    (hf : f = ⟨i, u⟩) (hg : g = ⟨i, v⟩) :
    D.comp f g h = D.mkM i (show D.X i × D.G i from u).1
      ((show D.X i × D.G i from u).2 * (show D.X i × D.G i from v).2) := by
  subst hf hg; rfl

lemma continuous_comp : @Continuous {p : D.Mor × D.Mor // D.tgt p.1 = D.src p.2} D.Mor
    (compactlyGenerated.{0} {p : D.Mor × D.Mor // D.tgt p.1 = D.src p.2}) _
    (fun p => D.comp p.1.1 p.1.2 p.2) := by
  refine continuous_cg_of_tests _ fun K _ _ _ p hp => ?_
  have hP : Continuous fun k => (p k).1 := continuous_subtype_val.comp hp
  refine continuous_of_local _ fun k => ?_
  obtain ⟨i, hi⟩ : ∃ i, (p k).1.1.1 = i := ⟨_, rfl⟩
  have hc1 := isClopen_fst (continuous_fst.comp hP) i
  have hc2 := isClopen_fst (continuous_snd.comp hP) i
  let U : Set K := {k' | (p k').1.1.1 = i} ∩ {k' | (p k').1.2.1 = i}
  have : CompactSpace U := compactSpace_of_isClosed (hc1.1.inter hc2.1)
  obtain ⟨y, hy, hy'⟩ := sigma_piece (continuous_fst.comp hP) U i (fun _ h => h.1)
  obtain ⟨z, hz, hz'⟩ := sigma_piece (continuous_snd.comp hP) U i (fun _ h => h.2)
  have hki : k ∈ U := ⟨hi, (D.fst_eq_of_tgt_eq_src (p k).2).trans hi⟩
  refine ⟨U, hc1.2.inter hc2.2, hki, ?_⟩
  have hy2 : Continuous fun k' => (show D.X i × D.G i from y k') := continuous_kspace_val'.comp hy
  have hz2 : Continuous fun k' => (show D.X i × D.G i from z k') := continuous_kspace_val'.comp hz
  have hmul : Continuous fun k' : U =>
      (show D.X i × D.G i from y k').2 * (show D.X i × D.G i from z k').2 := by
    have := (D.continuous_mul i).comp
      (continuous_kspace_of_compact ((continuous_snd.comp hy2).prodMk (continuous_snd.comp hz2)))
    exact this
  have hres : Continuous fun k' : U => D.mkM i (show D.X i × D.G i from y k').1
      ((show D.X i × D.G i from y k').2 * (show D.X i × D.G i from z k').2) :=
    continuous_sigmaMk.comp (continuous_kspace_of_compact ((continuous_fst.comp hy2).prodMk hmul))
  refine hres.congr fun k' => ?_
  exact (D.comp_eq_of_eq _ _ (p k').2 _ _ (hy' k') (hz' k')).symm

lemma continuous_tensorOb : @Continuous (D.Ob × D.Ob) D.Ob (compactlyGenerated.{0} (D.Ob × D.Ob)) _
    (fun p => D.tensorOb p.1 p.2) :=
  continuous_sigma_prod_cg _ fun i j => continuous_sigmaMk.comp (D.continuous_tX i j)

lemma continuous_sym : @Continuous (D.Ob × D.Ob) D.Mor (compactlyGenerated.{0} (D.Ob × D.Ob)) _
    (fun p => D.sym p.1 p.2) := by
  refine continuous_sigma_prod_cg _ fun i j => ?_
  have h : Continuous fun q : KSpace (D.X i × D.X j) => (show KSpace (D.X (i + j) × D.G (i + j)) from
      (D.tX i j (show D.X i × D.X j from q).1 (show D.X i × D.X j from q).2,
        D.sig i j (show D.X i × D.X j from q).1 (show D.X i × D.X j from q).2)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (D.X (i + j) × D.G (i + j)) _).1
      ((D.continuous_tX i j).prodMk (D.continuous_sig i j))
  exact (@continuous_sigmaMk ℕ (fun n => KSpace (D.X n × D.G n)) _ (i + j)).comp h

lemma continuous_tensorMor : @Continuous (D.Mor × D.Mor) D.Mor (compactlyGenerated.{0} (D.Mor × D.Mor)) _
    (fun p => D.tensorMor p.1 p.2) := by
  refine continuous_sigma_prod_cg _ fun i j => ?_
  have hq : Continuous fun q : KSpace (KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j)) =>
      (show KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j) from q) := continuous_kspace_val'
  have h1 : Continuous fun q : KSpace (KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j)) =>
      (show D.X i × D.G i from (show KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j) from q).1) :=
    continuous_kspace_val'.comp (continuous_fst.comp hq)
  have h2 : Continuous fun q : KSpace (KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j)) =>
      (show D.X j × D.G j from (show KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j) from q).2) :=
    continuous_kspace_val'.comp (continuous_snd.comp hq)
  have hx := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (D.X i × D.X j) _).1
    ((continuous_fst.comp h1).prodMk (continuous_fst.comp h2))
  have hg := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (D.G i × D.G j) _).1
    ((continuous_snd.comp h1).prodMk (continuous_snd.comp h2))
  have h : Continuous fun q : KSpace (KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j)) =>
      (show KSpace (D.X (i + j) × D.G (i + j)) from
        (D.tX i j (show D.X i × D.G i from (show KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j) from q).1).1
          (show D.X j × D.G j from (show KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j) from q).2).1,
        D.tG i j (show D.X i × D.G i from (show KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j) from q).1).2
          (show D.X j × D.G j from (show KSpace (D.X i × D.G i) × KSpace (D.X j × D.G j) from q).2).2)) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (D.X (i + j) × D.G (i + j)) _).1
      (((D.continuous_tX i j).comp hx).prodMk ((D.continuous_tG i j).comp hg))
  exact (@continuous_sigmaMk ℕ (fun n => KSpace (D.X n × D.G n)) _ (i + j)).comp h

lemma cgOb : UCompactlyGeneratedSpace.{0} D.Ob := by
  have := D.cgX; infer_instance

lemma cgMor : UCompactlyGeneratedSpace.{0} D.Mor := inferInstance

lemma whOb : IsWeakHausdorff D.Ob := by
  have := D.t2X; exact isWeakHausdorff_of_t2 _

lemma whMor : IsWeakHausdorff D.Mor := by
  have : ∀ i, T2Space (KSpace (D.X i × D.G i)) := fun i => by
    have := D.t2X i; have := D.t2G i; exact t2Space_kspace _
  exact isWeakHausdorff_of_t2 _

end continuity

/-- The continuous permutative category of graded topological data. -/
def toContPermCat : StableAdams.SectionedFibrationClassification.ContPermCat.{0} where
  toPermCat := D.toPermCat
  topOb := (inferInstance : TopologicalSpace D.Ob)
  topMor := (inferInstance : TopologicalSpace D.Mor)
  cgOb := D.cgOb
  cgMor := D.cgMor
  whOb := D.whOb
  whMor := D.whMor
  continuous_src := D.continuous_src
  continuous_tgt := D.continuous_tgt
  continuous_ident := D.continuous_ident
  continuous_comp := D.continuous_comp
  continuous_tensorOb := D.continuous_tensorOb
  continuous_tensorMor := D.continuous_tensorMor
  continuous_sym := D.continuous_sym

/-- The graded topological permutative category of graded topological data: object space
`∐ Xⁱ`, arrow space `∐ Xⁱ ×_k G_i`, identity coordinates. -/
def toGradedTPC : StableAdams.SectionedFibrationClassification.GradedTPC.{0} where
  toContPermCat := D.toContPermCat
  X := D.X
  G := D.G
  monG := fun _ => inferInstance
  topX := D.topX
  topG := D.topG
  pt := D.pt
  hep_pt := D.hep_pt
  hep_one := D.hep_one
  subsingleton_X_zero := D.subsingleton_X_zero
  subsingleton_G_zero := D.subsingleton_G_zero
  continuous_mul := D.continuous_mul
  act := D.act
  act_one := D.act_one
  act_mul := D.act_mul
  continuous_act := D.continuous_act
  obEquiv := Homeomorph.refl _
  morEquiv := Homeomorph.refl _
  src_eq _ := rfl
  tgt_eq _ := rfl
  ident_eq _ := rfl
  comp_eq _ _ _ _ := rfl
  tX := D.tX
  tG := D.tG
  tG_one := D.tG_one
  tG_mul := D.tG_mul
  continuous_tX := D.continuous_tX
  continuous_tG := D.continuous_tG
  collapse_left := D.collapse_left
  collapse_right := D.collapse_right
  unit_eq := rfl
  tensorOb_eq _ _ := rfl
  tensorMor_eq _ _ := rfl
  sig := D.sig
  continuous_sig := D.continuous_sig
  sym_eq _ _ := rfl

/-! ### Structure maps -/

@[simp] lemma toGradedTPC_X : D.toGradedTPC.X = D.X := rfl
@[simp] lemma toGradedTPC_G : D.toGradedTPC.G = D.G := rfl
@[simp] lemma toGradedTPC_toContPermCat : D.toGradedTPC.toContPermCat = D.toContPermCat := rfl
lemma toContPermCat_Ob : D.toContPermCat.Ob = (Σ i, D.X i) := rfl
lemma toContPermCat_Mor : D.toContPermCat.Mor = (Σ i, KSpace (D.X i × D.G i)) := rfl
@[simp] lemma toContPermCat_unit : D.toContPermCat.unit = (⟨0, D.pt 0⟩ : D.Ob) := rfl
@[simp] lemma toContPermCat_src (m : D.Mor) : D.toContPermCat.src m = ⟨m.1, mx m⟩ := rfl
@[simp] lemma toContPermCat_tgt (m : D.Mor) :
    D.toContPermCat.tgt m = ⟨m.1, D.act m.1 (mx m) (mg m)⟩ := rfl
@[simp] lemma toContPermCat_ident (i : ℕ) (x : D.X i) :
    D.toContPermCat.ident ⟨i, x⟩ = D.mkM i x 1 := rfl
lemma toContPermCat_comp (f g : D.toContPermCat.Mor) (h : D.toContPermCat.tgt f = D.toContPermCat.src g) :
    D.toContPermCat.comp f g h = D.comp f g h := rfl
@[simp] lemma toContPermCat_comp_mkM (i : ℕ) (x y : D.X i) (g h : D.G i)
    (e : D.toContPermCat.tgt (D.mkM i x g) = D.toContPermCat.src (D.mkM i y h)) :
    D.toContPermCat.comp (D.mkM i x g) (D.mkM i y h) e = D.mkM i x (g * h) := rfl
@[simp] lemma toContPermCat_tensorOb (i j : ℕ) (x : D.X i) (y : D.X j) :
    D.toContPermCat.tensorOb ⟨i, x⟩ ⟨j, y⟩ = (⟨i + j, D.tX i j x y⟩ : D.Ob) := rfl
@[simp] lemma toContPermCat_tensorMor (i j : ℕ) (x : D.X i) (g : D.G i) (y : D.X j) (h : D.G j) :
    D.toContPermCat.tensorMor (D.mkM i x g) (D.mkM j y h) =
      D.mkM (i + j) (D.tX i j x y) (D.tG i j g h) := rfl
@[simp] lemma toContPermCat_sym (i j : ℕ) (x : D.X i) (y : D.X j) :
    D.toContPermCat.sym ⟨i, x⟩ ⟨j, y⟩ = D.mkM (i + j) (D.tX i j x y) (D.sig i j x y) := rfl
lemma toGradedTPC_obEquiv (a : D.toGradedTPC.Ob) : D.toGradedTPC.obEquiv a = a := rfl
lemma toGradedTPC_morEquiv (m : D.toGradedTPC.Mor) : D.toGradedTPC.morEquiv m = m := rfl
@[simp] lemma toGradedTPC_pt : D.toGradedTPC.pt = D.pt := rfl
@[simp] lemma toGradedTPC_act : D.toGradedTPC.act = D.act := rfl
@[simp] lemma toGradedTPC_tX : D.toGradedTPC.tX = D.tX := rfl
@[simp] lemma toGradedTPC_tG : D.toGradedTPC.tG = D.tG := rfl
@[simp] lemma toGradedTPC_sig : D.toGradedTPC.sig = D.sig := rfl

end GradedTopData

end StableAdams.AlgebraicPermutativeCategories
