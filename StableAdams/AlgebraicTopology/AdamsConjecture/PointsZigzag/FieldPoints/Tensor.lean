module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.SmashProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.BlockSum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# All-rank tensor structure of the actual `(S, N)` system on field points

* `castR`, `castN` (`XPts_castR`, `Gpts_castN`): rank transport matches the `eqToHom` transports;
* `mTX`, `mTG`: the all-rank model tensors of sphere points and normalizers, with the strict rank-zero units of the
  graded construction (rank zero is the point / trivial group, never the two-point empty smash);
* **`XPts_tX_all`, `Gpts_tG_all`**: `tX = gtX` and `tG = gtG` of the `(S, N)` system on `F`-points in
  every rank (rank-zero cases from the unit conventions, positive ranks from `XPts_tX`, `Gpts_tG`);
* `mIota_mTX`, `normalizerMap_mTG`: Teichmüller compatibility in every rank.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (F : Type) [Field F]

/-- Transport of a model sphere point along an equality of ranks. -/
def castR {i i' : ℕ} (e : i = i') {s : SimplexCategoryᵒᵖ} (v : MX F i s) : MX F i' s := e ▸ v

theorem XPts_castR {i i' : ℕ} (e : i = i') (s : SimplexCategoryᵒᵖ) (v : MX F i s) :
    XPts F i' s (castR F e v) = XPts F i s v ≫ eqToHom (congrArg (fun r => (PZ.X r).obj s) e) := by
  subst e; simp [castR]

/-- Transport of a normalizer element along an equality of ranks. -/
def castN {i i' : ℕ} (e : i = i') (x : Normalizer i Fˣ) : Normalizer i' Fˣ := e ▸ x

theorem Gpts_castN {i i' : ℕ} (e : i = i') (x : Normalizer i Fˣ) :
    Gpts F i' (castN F e x) = Gpts F i x ≫ eqToHom (congrArg PZ.G e) := by
  subst e; simp [castN]

/-- **The all-rank model tensor of sphere points** (strict units in rank zero). -/
def mTX : (i j : ℕ) → (s : SimplexCategoryᵒᵖ) → MX F i s → MX F j s → MX F (i + j) s
  | 0, j, _, _, w => castR F (Nat.zero_add j).symm w
  | _ + 1, 0, _, v, _ => v
  | m + 1, k + 1, s, v, w => mConcat (v : Pow Fˣ (m + 1) s.unop) (w : Pow Fˣ (k + 1) s.unop)

/-- **The all-rank model tensor of normalizers** (strict units in rank zero). -/
def mTG : (i j : ℕ) → Normalizer i Fˣ → Normalizer j Fˣ → Normalizer (i + j) Fˣ
  | 0, j, _, y => castN F (Nat.zero_add j).symm y
  | _ + 1, 0, x, _ => x
  | _ + 1, _ + 1, x, y => blockN x y

/-- **The `tX` of the `(S, N)` system on `F`-points in every rank.** -/
theorem XPts_tX_all (i j : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX F i s) (w : MX F j s) :
    lift (XPts F i s v) (XPts F j s w) ≫ PZ.tX i j s = XPts F (i + j) s (mTX F i j s v w) := by
  match i, j with
  | 0, j =>
    change lift _ _ ≫ snd _ _ ≫ eqToHom _ = _
    rw [lift_snd_assoc, mTX, XPts_castR]
  | m + 1, 0 => exact lift_fst _ _
  | m + 1, k + 1 => exact XPts_tX F m k s v w

/-- **The `tG` of the `(S, N)` system on `F`-points in every rank.** -/
theorem Gpts_tG_all (i j : ℕ) (x : Normalizer i Fˣ) (y : Normalizer j Fˣ) :
    lift (Gpts F i x) (Gpts F j y) ≫ PZ.tG i j = Gpts F (i + j) (mTG F i j x y) := by
  match i, j with
  | 0, j =>
    change lift _ _ ≫ snd _ _ ≫ eqToHom _ = _
    rw [lift_snd_assoc, mTG, Gpts_castN]
  | m + 1, 0 => exact lift_fst _ _
  | m + 1, k + 1 => exact Gpts_tG F m k x y

/-! ### Teichmüller and ring-map compatibility -/

theorem normalizerMap_castN_gen {F' : Type} [Field F'] (f : Fˣ →* F'ˣ) {i i' : ℕ} (e : i = i')
    (x : Normalizer i Fˣ) : normalizerMap f (castN F e x) = castN F' e (normalizerMap f x) := by
  subst e; rfl

section teich

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

theorem mIota_castR {i i' : ℕ} (e : i = i') (s : SimplexCategoryᵒᵖ) (v : MX (Fqbar q) i s) :
    mIota E i' s (castR (Fqbar q) e v) = castR ℂ e (mIota E i s v) := by
  subst e; rfl

theorem mIota_mTX (i j : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX (Fqbar q) i s) (w : MX (Fqbar q) j s) :
    mIota E (i + j) s (mTX (Fqbar q) i j s v w) = mTX ℂ i j s (mIota E i s v) (mIota E j s w) := by
  match i, j with
  | 0, j => exact mIota_castR E _ s w
  | m + 1, 0 => rfl
  | m + 1, k + 1 => exact mIota_mConcat E m k s v w

theorem normalizerMap_mTG (i j : ℕ) (x : Normalizer i (Fqbar q)ˣ) (y : Normalizer j (Fqbar q)ˣ) :
    normalizerMap E.teich (mTG (Fqbar q) i j x y) = mTG ℂ i j (normalizerMap E.teich x) (normalizerMap E.teich y) := by
  match i, j with
  | 0, j => exact normalizerMap_castN_gen (Fqbar q) E.teich _ y
  | m + 1, 0 => rfl
  | m + 1, k + 1 => exact normalizerMap_blockN E.teich x y

end teich

end StableAdams.ArithmeticFractureSquare.PointNerve
