module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.GradedObjects
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general-linear permutative category

Objects `∐_i 𝕊^i`, arrows `∐_i 𝕊^i ×_k GL_i` from `x` to `x · a = a⁻¹ x`, composed by multiplying
labels; the tensor is the block smash on objects and the block sum on labels; the symmetry
`σ(x, y) = (x ⊗ y, s_{i,j})` has the constant block-transposition label.  Every permutative axiom
is checked on the injective value maps `valX`, `valG`.
-/

noncomputable section

open StableAdams.PolarDeformationRetraction OnePoint Matrix StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-- The objects `∐_i 𝕊^i`. -/
abbrev GOb : Type := Σ i, SphX i

/-- The arrows `∐_i 𝕊^i × GL_i` (the factors are metrizable, so the product is already
compactly generated; `morEquivG` identifies it with `∐_i 𝕊^i ×_k GL_i`). -/
abbrev GMor : Type := Σ i, SphX i × MatrixUnits i

/-- The source point of an arrow. -/
def mx (f : GMor) : SphX f.1 := f.2.1

/-- The label of an arrow. -/
def mg (f : GMor) : MatrixUnits f.1 := f.2.2

/-- The arrow with coordinates `(i, x, a)`. -/
def mkM (i : ℕ) (x : SphX i) (a : MatrixUnits i) : GMor := ⟨i, (x, a)⟩

theorem obExt {a b : GOb} (h1 : a.1 = b.1) (h2 : valX a.2 = valX b.2) : a = b := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  simp only at h1
  subst h1
  simp only at h2
  rw [valX_injective i h2]

theorem morExt {f g : GMor} (h1 : f.1 = g.1) (h2 : valX (mx f) = valX (mx g))
    (h3 : valG (mg f) = valG (mg g)) : f = g := by
  obtain ⟨i, p⟩ := f
  obtain ⟨j, q⟩ := g
  simp only at h1
  subst h1
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  change valX x = valX y at h2
  change valG a = valG b at h3
  rw [valX_injective i h2, valG_injective i h3]

/-! ### Value identities for concatenation -/

theorem valX_supp {i : ℕ} (x : SphX i) {u : ℕ → ℂ} (h : valX x = Option.some u) : VSupp i u := by
  obtain ⟨x, hx⟩ := x
  simp only [valX] at h
  induction x using OnePoint.rec with
  | infty => exact absurd h (by simp [valO_infty])
  | coe v =>
    rw [valO_coe, Option.some.injEq] at h
    rw [← h]; exact vext_supp v

theorem catO_assoc (i j : ℕ) (o₁ o₂ o₃ : Option (ℕ → ℂ)) :
    catO (i + j) (catO i o₁ o₂) o₃ = catO i o₁ (catO j o₂ o₃) := by
  rcases o₁ with _ | u <;> rcases o₂ with _ | v <;> rcases o₃ with _ | w <;>
    simp [catO, cat_assoc]

theorem catO_zero_left (v : ℕ → ℂ) (o : Option (ℕ → ℂ)) : catO 0 (Option.some v) o = o := by
  rcases o with _ | w <;> simp [catO, cat_zero_left]

theorem catO_zero_right {i : ℕ} (x : SphX i) :
    catO i (valX x) (Option.some (fun _ => 0)) = valX x := by
  rcases h : valX x with _ | u
  · rfl
  · simp only [catO, Option.bind_some, Option.map_some]
    rw [cat_zero_right (valX_supp x h) _ (fun _ => rfl)]

/-! ### The structure maps -/

/-- Source. -/
def srcG (f : GMor) : GOb := ⟨f.1, mx f⟩

/-- Target `x · a`. -/
def tgtG (f : GMor) : GOb := ⟨f.1, actX (mx f) (mg f)⟩

/-- Identities. -/
def identG (a : GOb) : GMor := mkM a.1 a.2 1

theorem gradeEq {f g : GMor} (h : tgtG f = srcG g) : g.1 = f.1 := (congrArg Sigma.fst h).symm

/-- Composition multiplies labels. -/
def compG (f g : GMor) (h : tgtG f = srcG g) : GMor :=
  mkM f.1 (mx f) (mg f * (gradeEq h ▸ mg g))

/-- The unit object. -/
def unitG : GOb := ⟨0, ptX 0⟩

/-- Tensor of objects: the block smash. -/
def tensorObG (a b : GOb) : GOb := ⟨a.1 + b.1, tXs a.2 b.2⟩

/-- Tensor of arrows: block smash and block sum. -/
def tensorMorG (f g : GMor) : GMor :=
  mkM (f.1 + g.1) (tXs (mx f) (mx g)) (blockUnits f.1 g.1 (mg f, mg g))

/-- The symmetry, with the constant block-transposition label. -/
def symG (a b : GOb) : GMor := mkM (a.1 + b.1) (tXs a.2 b.2) (sigU a.1 b.1)

@[simp] theorem mx_mkM (i : ℕ) (x : SphX i) (a : MatrixUnits i) : mx (mkM i x a) = x := rfl
@[simp] theorem mg_mkM (i : ℕ) (x : SphX i) (a : MatrixUnits i) : mg (mkM i x a) = a := rfl

theorem tgt_comp_aux (f g : GMor) (h : tgtG f = srcG g) :
    tgtG (compG f g h) = tgtG g := by
  obtain ⟨i, x, a⟩ := f
  obtain ⟨j, y, b⟩ := g
  have e : j = i := gradeEq h
  subst e
  have hy : actX x a = y := by
    have := h
    simp only [tgtG, srcG, Sigma.mk.injEq, heq_eq_eq, true_and] at this
    exact this
  subst hy
  change (⟨j, actX x (a * b)⟩ : GOb) = ⟨j, actX (actX x a) b⟩
  rw [actX_mul]

theorem valX_tensorOb (a b : GOb) : valX (tensorObG a b).2 = catO a.1 (valX a.2) (valX b.2) :=
  valX_tXs _ _

theorem valX_mx_tensorMor (f g : GMor) :
    valX (mx (tensorMorG f g)) = catO f.1 (valX (mx f)) (valX (mx g)) := valX_tXs _ _

theorem valG_mg_tensorMor (f g : GMor) :
    valG (mg (tensorMorG f g)) = blk f.1 (valG (mg f)) (valG (mg g)) := valG_blockUnits _ _

theorem valG_mg_comp (f g : GMor) (h : tgtG f = srcG g) :
    valG (mg (compG f g h)) = mmV f.1 (valG (mg f)) (valG (mg g)) := by
  change valG (mg f * (gradeEq h ▸ mg g)) = _
  rw [valG_mul, valG_cast]

theorem valG_zero_eq (g : MatrixUnits 0) : ∀ k l, valG g k l = 0 := fun k l =>
  valG_supp g k l (Or.inl (Nat.zero_le k))

theorem sym_natural_aux (f g : GMor)
    (h₁ : tgtG (tensorMorG f g) = srcG (symG (tgtG f) (tgtG g)))
    (h₂ : tgtG (symG (srcG f) (srcG g)) = srcG (tensorMorG g f)) :
    compG (tensorMorG f g) (symG (tgtG f) (tgtG g)) h₁ =
      compG (symG (srcG f) (srcG g)) (tensorMorG g f) h₂ := by
  refine morExt rfl (rfl : valX (tXs (mx f) (mx g)) = valX (tXs (mx f) (mx g))) ?_
  rw [valG_mg_comp, valG_mg_comp]
  change mmV _ (valG (blockUnits f.1 g.1 (mg f, mg g))) (valG (sigU f.1 g.1)) =
    mmV _ (valG (sigU f.1 g.1)) (valG (blockUnits g.1 f.1 (mg g, mg f)))
  rw [valG_blockUnits, valG_blockUnits, valG_sigU]
  exact blk_mul_sigV (valG_supp _) (valG_supp _)

/-- **The general-linear permutative category.** -/
abbrev glPermCat : PermCat.{0} where
  Ob := GOb
  Mor := GMor
  src := srcG
  tgt := tgtG
  ident := identG
  comp := compG
  src_ident _ := rfl
  tgt_ident a := by
    obtain ⟨i, x⟩ := a
    change (⟨i, actX x 1⟩ : GOb) = ⟨i, x⟩
    rw [actX_one]
  src_comp _ _ _ := rfl
  tgt_comp := tgt_comp_aux
  ident_comp f := by
    obtain ⟨i, x, a⟩ := f
    change mkM i x (1 * a) = mkM i x a
    rw [one_mul]
  comp_ident f := by
    obtain ⟨i, x, a⟩ := f
    change mkM i x (a * 1) = mkM i x a
    rw [mul_one]
  assoc f g k h₁ h₂ := by
    obtain ⟨i, x, a⟩ := f
    obtain ⟨j, y, b⟩ := g
    obtain ⟨l, z, c⟩ := k
    have e₁ : j = i := gradeEq h₁
    have e₂ : l = j := gradeEq h₂
    subst e₁ e₂
    change mkM l x (a * b * c) = mkM l x (a * (b * c))
    rw [mul_assoc]
  unit := unitG
  tensorOb := tensorObG
  tensorMor := tensorMorG
  src_tensor _ _ := rfl
  tgt_tensor f g := by
    obtain ⟨i, x, a⟩ := f
    obtain ⟨j, y, b⟩ := g
    change (⟨i + j, actX (tXs x y) (blockUnits i j (a, b))⟩ : GOb) = ⟨i + j, tXs (actX x a) (actX y b)⟩
    rw [tXs_act]
  tensor_ident a b := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    change mkM (i + j) (tXs x y) (blockUnits i j (1, 1)) = mkM (i + j) (tXs x y) 1
    rw [show ((1 : MatrixUnits i), (1 : MatrixUnits j)) = 1 from rfl, map_one]
  tensor_comp f f' g g' h h' := by
    obtain ⟨i, x, a⟩ := f
    obtain ⟨i', x', a'⟩ := f'
    obtain ⟨k, z, b⟩ := g
    obtain ⟨k', z', b'⟩ := g'
    have e : i' = i := gradeEq h
    have e' : k' = k := gradeEq h'
    subst e e'
    change mkM (i' + k') (tXs x z) (blockUnits i' k' (a * a', b * b')) =
      mkM (i' + k') (tXs x z) (blockUnits i' k' (a, b) * blockUnits i' k' (a', b'))
    rw [← map_mul]
    rfl
  tensorOb_assoc a b c := obExt (Nat.add_assoc _ _ _) (by
    rw [valX_tensorOb, valX_tensorOb, valX_tensorOb, valX_tensorOb]; exact catO_assoc _ _ _ _ _)
  tensorMor_assoc f g k := morExt (Nat.add_assoc _ _ _)
    (by rw [valX_mx_tensorMor, valX_mx_tensorMor, valX_mx_tensorMor, valX_mx_tensorMor]; exact catO_assoc _ _ _ _ _)
    (by rw [valG_mg_tensorMor, valG_mg_tensorMor, valG_mg_tensorMor, valG_mg_tensorMor]; exact blk_assoc _ _ _ _ _)
  unit_tensorOb a := obExt (Nat.zero_add _) (by
    rw [valX_tensorOb]; change catO 0 (valX (ptX 0)) _ = _
    rw [valX_ptX_zero, catO_zero_left])
  tensorOb_unit a := obExt (Nat.add_zero _) (by
    rw [valX_tensorOb]; change catO _ _ (valX (ptX 0)) = _
    rw [valX_ptX_zero, catO_zero_right])
  unit_tensorMor f := morExt (Nat.zero_add _)
    (by rw [valX_mx_tensorMor]; change catO 0 (valX (ptX 0)) _ = _
        rw [valX_ptX_zero, catO_zero_left])
    (by rw [valG_mg_tensorMor]; exact blk_zero_left _ _)
  tensorMor_unit f := morExt (Nat.add_zero _)
    (by rw [valX_mx_tensorMor]; change catO _ _ (valX (ptX 0)) = _
        rw [valX_ptX_zero, catO_zero_right])
    (by rw [valG_mg_tensorMor]; exact blk_zero_right (valG_supp (mg f)) _ (valG_zero_eq (1 : MatrixUnits 0)))
  sym := symG
  src_sym _ _ := rfl
  tgt_sym a b := obExt (Nat.add_comm _ _) (by
    change valX (actX (tXs a.2 b.2) (sigU a.1 b.1)) = valX (tXs b.2 a.2)
    rw [valX_actX_sigU, valX_tXs])
  sym_natural f g := sym_natural_aux f g _ _
  sym_unit_left a := morExt (Nat.zero_add _)
    (by change valX (tXs (ptX 0) a.2) = valX a.2
        rw [valX_tXs, valX_ptX_zero, catO_zero_left])
    (by change valG (sigU 0 a.1) = valG (1 : MatrixUnits a.1)
        rw [valG_sigU, valG_one, sigV_zero_left])
  sym_unit_right a := morExt (Nat.add_zero _)
    (by change valX (tXs a.2 (ptX 0)) = valX a.2
        rw [valX_tXs, valX_ptX_zero, catO_zero_right])
    (by change valG (sigU a.1 0) = valG (1 : MatrixUnits a.1)
        rw [valG_sigU, valG_one, sigV_zero_right])
  sym_sym a b := morExt rfl rfl (by
    rw [valG_mg_comp]
    change mmV _ (valG (sigU a.1 b.1)) (valG (sigU b.1 a.1)) = valG (1 : MatrixUnits (a.1 + b.1))
    rw [valG_sigU, valG_sigU, valG_one]; exact sigV_mul_sigV _ _)
  hexagon a b c := morExt (Nat.add_assoc _ _ _)
    (by change valX (tXs (tXs a.2 b.2) c.2) = valX (tXs a.2 (tXs b.2 c.2))
        rw [valX_tXs, valX_tXs, valX_tXs, valX_tXs, catO_assoc])
    (by rw [valG_mg_comp]
        change valG (sigU (a.1 + b.1) c.1) = mmV _ (valG (blockUnits a.1 (b.1 + c.1) (1, sigU b.1 c.1)))
          (valG (blockUnits (a.1 + c.1) b.1 (sigU a.1 c.1, 1)))
        rw [valG_blockUnits, valG_blockUnits, valG_sigU, valG_sigU, valG_sigU, valG_one, valG_one]
        exact sigV_hexagon _ _ _)

end StableAdams.ConnectiveComplexKTheory.Graded
