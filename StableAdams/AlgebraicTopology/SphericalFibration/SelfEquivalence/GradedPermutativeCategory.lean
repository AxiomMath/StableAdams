module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedData
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashTensor
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The self-equivalence families satisfy continuous fixed-smash action data

For an arbitrary pointed simplicial set `X`: `Vᵢ = |F_X(i)|` (realized basepoint), and
`Mᵢ = hAut_*(Vᵢ)` with its retained compact-test topology (the k-ified based-homotopy-equivalence
subspace of the compact-test mapping space; for Hausdorff `Vᵢ` this is the k-ified compact-open
subspace), acting on the right by evaluation `x · g = g(x)`.

* the object tensor is the realized original structure map (`tV`);
* the label tensor `tMs i j : Mᵢ × Mⱼ → M_{i+j}` is the induced map: conjugation of the second
  factor by `e0` for a zero rank on the left, the first factor for a zero rank on the right (the
  cartesian-unit identifications), and `e⁻¹ (f ∧ g) e` through the positive-power realization–smash
  binding `eP` for positive ranks; `tMs_tV` is its defining property
  `(f ⊗ g)(x ⊗ y) = f x ⊗ g y`, and it is continuous out of the k-product;
* the symmetry label is the realized fixed block exchange (`sS`), independent of all points.

`selfEqData X` is the resulting `GradedData`, and `selfEqFixedSmash X = (selfEqData X).toFixedSmash` the
continuous fixed-smash action data; `selfEqDiscrete X` is the discrete-object version (`Vᵢ = ∗`, the
same `Mᵢ`, tensors and labels). No HEP or cofibration property is used or asserted.
-/

open CategoryTheory Simplicial Opposite Topology

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ContData

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SmashPow StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

variable (X : SmashPow.PtSSet.{u})

/-- `Mᵢ = hAut_*(|F_X(i)|)`. -/
abbrev SM (i : ℕ) : Type u := SEq (rpt X i)

lemma e0_symm_rpt (j : ℕ) : (e0 X j).symm (rpt X j) = rpt X (0 + j) := by
  rw [← e0_rpt (X := X) j, Homeomorph.symm_apply_apply]

/-- **The label tensor** `Mᵢ × Mⱼ → M_{i+j}`. -/
def tMs (i j : ℕ) : SM X i → SM X j → SM X (i + j) :=
  match i, j with
  | 0, j => fun _ g => conjH (e0 X j).symm (e0_symm_rpt X j) g
  | _ + 1, 0 => fun f _ => f
  | i + 1, j + 1 => fun f g => smashT (eP X i j) (eP_rpt i j) f g

variable {X}

lemma eP_base (i j : ℕ) : eP X i j (rpt X (i + 1 + (j + 1))) = smBase (rpt X (i + 1)) (rpt X (j + 1)) :=
  eP_rpt i j

lemma tMs_tV_zero (j : ℕ) (f : SM X 0) (g : SM X j) (x : RV X 0) (y : RV X j) :
    sv (tMs X 0 j f g) (tV X x y) = tV X (sv f x) (sv g y) := by
  change (e0 X j).symm (sv g ((e0 X j).symm.symm (tV X x y))) = _
  rw [Homeomorph.symm_symm, e0_tV, Homeomorph.symm_apply_eq, e0_tV]

lemma tMs_tV_succ_zero (i : ℕ) (f : SM X (i + 1)) (g : SM X 0) (x : RV X (i + 1)) (y : RV X 0) :
    sv (tMs X (i + 1) 0 f g) (tV X x y) = tV X (sv f x) (sv g y) := by
  have h1 := eq_of_heq (Sigma.mk.inj_iff.1 (tV_unit_right (i + 1) x y)).2
  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 (tV_unit_right (i + 1) (sv f x) (sv g y))).2
  change sv f (tV X (i := i + 1) (j := 0) x y) = _
  rw [h1, h2]

lemma tMs_tV_pos (i j : ℕ) (f : SM X (i + 1)) (g : SM X (j + 1)) (x : RV X (i + 1)) (y : RV X (j + 1)) :
    sv (tMs X (i + 1) (j + 1) f g) (tV X x y) = tV X (sv f x) (sv g y) := by
  change sv (smashT (eP X i j) (eP_base i j) f g) (tV X x y) = _
  rw [sv_smashT, eP_tV, smMap_mk, Homeomorph.symm_apply_eq, eP_tV]

/-- **The defining property of the label tensor**: `(f ⊗ g)(x ⊗ y) = f(x) ⊗ g(y)`. -/
theorem tMs_tV (i j : ℕ) (f : SM X i) (g : SM X j) (x : RV X i) (y : RV X j) :
    sv (tMs X i j f g) (tV X x y) = tV X (sv f x) (sv g y) := by
  cases i with
  | zero => exact tMs_tV_zero j f g x y
  | succ i =>
    cases j with
    | zero => exact tMs_tV_succ_zero i f g x y
    | succ j => exact tMs_tV_pos i j f g x y

/-- **The label tensor is continuous out of the k-product.** -/
theorem continuous_tMs (i j : ℕ) : Continuous fun p : KSpace (SM X i × SM X j) =>
    tMs X i j (show SM X i × SM X j from p).1 (show SM X i × SM X j from p).2 := by
  match i, j with
  | 0, j => exact (continuous_conjH _ _).comp (continuous_snd.comp continuous_kspace_val)
  | _ + 1, 0 => exact continuous_fst.comp continuous_kspace_val
  | i + 1, j + 1 => exact continuous_smashT (eP X i j) (eP_rpt i j)

variable (X) in
/-- **The fixed symmetry label**: the realized block exchange, a unit of `M_{i+j}`. -/
def sS (i j : ℕ) : (SM X (i + j))ˣ := homeoUnit (rswap X i j) (rswap_rpt i j)

/-! ### Graded transport -/

lemma sv_castN {n m : ℕ} (e : n = m) (g : SM X n) (z : RV X m) :
    (⟨m, sv (castN (F := SM X) e g) z⟩ : GV X) = ⟨n, sv g (castN (F := RV X) e.symm z)⟩ := by
  subst e; rfl

/-- **Graded extensionality of self-equivalences.** -/
lemma sigM_ext {n m : ℕ} (f : SM X n) (g : SM X m) (e : n = m)
    (h : ∀ z : RV X n, (⟨n, sv f z⟩ : GV X) = ⟨m, sv g (castN (F := RV X) e z)⟩) :
    (⟨n, f⟩ : Σ k, SM X k) = ⟨m, g⟩ := by
  subst e
  rw [seq_ext fun z => eq_of_sig (h z)]

lemma tV_congr_left {n n' k : ℕ} {a : RV X n} {a' : RV X n'} (h : (⟨n, a⟩ : GV X) = ⟨n', a'⟩) (c : RV X k) :
    (⟨n + k, tV X a c⟩ : GV X) = ⟨n' + k, tV X a' c⟩ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h']

lemma tV_congr_right {n n' k : ℕ} (a : RV X k) {c : RV X n} {c' : RV X n'} (h : (⟨n, c⟩ : GV X) = ⟨n', c'⟩) :
    (⟨k + n, tV X a c⟩ : GV X) = ⟨k + n', tV X a c'⟩ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h']

lemma sv_sS (i j : ℕ) (z : RV X (i + j)) : sv ((sS X i j : (SM X (i + j))ˣ) : SM X (i + j)) z = rswap X i j z := rfl

/-! ### The label laws -/

theorem tMs_one (i j : ℕ) : tMs X i j 1 1 = 1 := seq_ext fun z => by
  obtain ⟨x, y, rfl⟩ := tV_surjective i j z
  rw [tMs_tV]; rfl

theorem tMs_mul (i j : ℕ) (g g' : SM X i) (h h' : SM X j) :
    tMs X i j (g * g') (h * h') = tMs X i j g h * tMs X i j g' h' := seq_ext fun z => by
  obtain ⟨x, y, rfl⟩ := tV_surjective i j z
  rw [tMs_tV]; simp only [sv_mul, tMs_tV]

theorem tMs_assoc (i j k : ℕ) (f : SM X i) (g : SM X j) (h : SM X k) :
    (⟨i + j + k, tMs X _ _ (tMs X i j f g) h⟩ : Σ n, SM X n) = ⟨i + (j + k), tMs X _ _ f (tMs X j k g h)⟩ :=
  sigM_ext _ _ (Nat.add_assoc i j k) fun z => by
    obtain ⟨w, c, rfl⟩ := tV_surjective (i + j) k z
    obtain ⟨a, b, rfl⟩ := tV_surjective i j w
    rw [castN_of_sig (tV_assoc i j k a b c) (Nat.add_assoc i j k), tMs_tV, tMs_tV, tMs_tV, tMs_tV]
    exact tV_assoc i j k _ _ _

theorem tMs_unit_left (j : ℕ) (h : SM X j) : (⟨0 + j, tMs X 0 j 1 h⟩ : Σ n, SM X n) = ⟨j, h⟩ :=
  sigM_ext _ _ (Nat.zero_add j) fun z => by
    obtain ⟨a, b, rfl⟩ := tV_surjective 0 j z
    rw [castN_of_sig (tV_unit_left j a b) (Nat.zero_add j), tMs_tV]
    exact tV_unit_left j _ _

theorem tMs_unit_right (i : ℕ) (g : SM X i) : (⟨i + 0, tMs X i 0 g 1⟩ : Σ n, SM X n) = ⟨i, g⟩ :=
  sigM_ext _ _ (Nat.add_zero i) fun z => by
    obtain ⟨a, b, rfl⟩ := tV_surjective i 0 z
    rw [castN_of_sig (tV_unit_right i a b) (Nat.add_zero i), tMs_tV]
    exact tV_unit_right i _ _

theorem sS_act (i j : ℕ) (x : RV X i) (y : RV X j) :
    (⟨i + j, sv ((sS X i j : (SM X (i + j))ˣ) : SM X (i + j)) (tV X x y)⟩ : GV X) = ⟨j + i, tV X y x⟩ :=
  rswap_tV i j x y

theorem sS_natural (i j : ℕ) (g : SM X i) (h : SM X j) :
    tMs X i j g h * (sS X i j : SM X (i + j)) =
      (sS X i j : SM X (i + j)) * castN (F := SM X) (Nat.add_comm j i) (tMs X j i h g) := seq_ext fun z => by
  obtain ⟨x, y, rfl⟩ := tV_surjective i j z
  rw [sv_mul, sv_mul, tMs_tV, sv_sS, sv_sS]
  refine eq_of_sig ((rswap_tV i j _ _).trans ?_)
  refine (Eq.trans ?_ (sv_castN (Nat.add_comm j i) (tMs X j i h g) (rswap X i j (tV X x y))).symm)
  rw [castN_of_sig (rswap_tV i j x y) (Nat.add_comm j i).symm, tMs_tV]

theorem sS_unit_left (j : ℕ) : (⟨0 + j, ((sS X 0 j : (SM X (0 + j))ˣ) : SM X (0 + j))⟩ : Σ n, SM X n) = ⟨j, 1⟩ :=
  sigM_ext _ _ (Nat.zero_add j) fun z => by
    obtain ⟨a, b, rfl⟩ := tV_surjective 0 j z
    rw [sv_sS, sv_one]
    exact (rswap_tV 0 j a b).trans ((tV_unit_right j b a).trans
      ((tV_unit_left j a b).symm.trans (sig_castN (Nat.zero_add j) _).symm))

theorem sS_unit_right (i : ℕ) : (⟨i + 0, ((sS X i 0 : (SM X (i + 0))ˣ) : SM X (i + 0))⟩ : Σ n, SM X n) = ⟨i, 1⟩ :=
  sigM_ext _ _ (Nat.add_zero i) fun z => by
    obtain ⟨a, b, rfl⟩ := tV_surjective i 0 z
    rw [sv_sS, sv_one]
    exact (rswap_tV i 0 a b).trans ((tV_unit_left i b a).trans
      ((tV_unit_right i a b).symm.trans (sig_castN (Nat.add_zero i) _).symm))

theorem sS_sym (i j : ℕ) :
    ((sS X i j : (SM X (i + j))ˣ) : SM X (i + j)) *
      castN (F := SM X) (Nat.add_comm j i) ((sS X j i : (SM X (j + i))ˣ) : SM X (j + i)) = 1 :=
  seq_ext fun z => by
    obtain ⟨x, y, rfl⟩ := tV_surjective i j z
    rw [sv_mul, sv_sS, sv_one]
    refine eq_of_sig ((sv_castN (Nat.add_comm j i) _ _).trans ?_)
    rw [castN_of_sig (rswap_tV i j x y) (Nat.add_comm j i).symm, sv_sS]
    exact rswap_tV j i y x

theorem sS_hexagon (i j k : ℕ) :
    (⟨i + j + k, ((sS X (i + j) k : (SM X (i + j + k))ˣ) : SM X (i + j + k))⟩ : Σ n, SM X n) =
      ⟨i + (j + k), tMs X i (j + k) 1 ((sS X j k : (SM X (j + k))ˣ) : SM X (j + k)) *
        castN (F := SM X) (a := i + k + j) (b := i + (j + k)) (by omega)
          (tMs X (i + k) j ((sS X i k : (SM X (i + k))ˣ) : SM X (i + k)) 1)⟩ := by
  have e2 : i + k + j = i + (j + k) := by omega
  refine sigM_ext _ _ (Nat.add_assoc i j k) fun z => ?_
  obtain ⟨w, c, rfl⟩ := tV_surjective (i + j) k z
  obtain ⟨a, b, rfl⟩ := tV_surjective i j w
  rw [castN_of_sig (tV_assoc i j k a b c) (Nat.add_assoc i j k), sv_mul, tMs_tV, sv_one, sv_sS]
  -- the left side
  refine (rswap_tV (i + j) k (tV X a b) c).trans ?_
  -- the right side
  set u := rswap X j k (tV X b c) with hu
  have hu' : (⟨j + k, u⟩ : GV X) = ⟨k + j, tV X c b⟩ := rswap_tV j k b c
  refine Eq.trans ?_ (sv_castN e2 _ (tV X a u)).symm
  have h3 : (⟨i + (j + k), tV X a u⟩ : GV X) = ⟨i + k + j, tV X (tV X a c) b⟩ :=
    (tV_congr_right a hu').trans (tV_assoc i k j a c b).symm
  rw [castN_of_sig h3 e2.symm, tMs_tV, sv_one, sv_sS]
  have h4 := tV_congr_left (rswap_tV i k a c) b
  refine Eq.trans ?_ h4.symm
  exact (tV_assoc k i j c a b).symm

/-! ### The self-equivalence data -/

lemma subsingleton_RV_zero : Subsingleton (RV X 0) := by
  constructor
  intro x y
  obtain ⟨n, c, t, rfl⟩ := exists_simplex x
  obtain ⟨m, d, s, rfl⟩ := exists_simplex y
  rw [show c = ptSimplex (FX X 0) n from rfl, show d = ptSimplex (FX X 0) m from rfl,
    simplex_point, simplex_point]

lemma subsingleton_SM_zero : Subsingleton (SM X 0) :=
  ⟨fun f g => seq_ext fun z => (subsingleton_RV_zero (X := X)).elim _ _⟩

variable (X) in
/-- **The self-equivalence family as graded data.** -/
def selfEqData : GradedData.{u} where
  V := RV X
  M := SM X
  pt := rpt X
  cgV _ := inferInstance
  subsingleton_V_zero := subsingleton_RV_zero
  subsingleton_M_zero := subsingleton_SM_zero
  continuous_mul _ := kcont_mul_seq
  act _ x g := sv g x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_pt _ g := sv_base g
  continuous_act _ := continuous_act_seq
  tV _ _ x y := tV X x y
  tM := tMs X
  tM_one := tMs_one
  tM_mul := tMs_mul
  continuous_tV := continuous_tV X
  continuous_tM := continuous_tMs
  collapse_left _ _ y hi hj := tV_pt_left hi hj y
  collapse_right _ _ x hi hj := tV_pt_right hi hj x
  act_tV i j x y g h := tMs_tV i j g h x y
  tV_assoc := tV_assoc
  tV_unit_left j y := tV_unit_left j (rpt X 0) y
  tV_unit_right i x := tV_unit_right i x (rpt X 0)
  tM_assoc := tMs_assoc
  tM_unit_left := tMs_unit_left
  tM_unit_right := tMs_unit_right
  s := sS X
  s_act := sS_act
  s_natural := sS_natural
  s_unit_left := sS_unit_left
  s_unit_right := sS_unit_right
  s_sym := sS_sym
  hexagon := sS_hexagon

variable (X) in
/-- **The self-equivalence family `G_X(X)` as continuous fixed-smash action data.** -/
def selfEqFixedSmash : FixedSmashData.{u} := (selfEqData X).toFixedSmash

/-! ### The discrete-object version -/

variable (X) in
/-- **The discrete-object version `G_X`**: the same monoids, label tensor and labels over one-point
object spaces. -/
def selfEqDiscrete : GradedData.{u} where
  V _ := PUnit.{u + 1}
  M := SM X
  pt _ := PUnit.unit
  cgV _ := inferInstance
  subsingleton_V_zero := inferInstance
  subsingleton_M_zero := subsingleton_SM_zero
  continuous_mul _ := kcont_mul_seq
  act _ x _ := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_pt _ _ := rfl
  continuous_act _ := continuous_fst.comp continuous_kspace_val
  tV _ _ _ _ := PUnit.unit
  tM := tMs X
  tM_one := tMs_one
  tM_mul := tMs_mul
  continuous_tV _ _ := continuous_const
  continuous_tM := continuous_tMs
  collapse_left _ _ _ _ _ := rfl
  collapse_right _ _ _ _ _ := rfl
  act_tV _ _ _ _ _ _ := rfl
  tV_assoc i j k _ _ _ := by rw [Nat.add_assoc]
  tV_unit_left j _ := by rw [Nat.zero_add]
  tV_unit_right i _ := by rw [Nat.add_zero]
  tM_assoc := tMs_assoc
  tM_unit_left := tMs_unit_left
  tM_unit_right := tMs_unit_right
  s := sS X
  s_act i j _ _ := by rw [Nat.add_comm]
  s_natural := sS_natural
  s_unit_left := sS_unit_left
  s_unit_right := sS_unit_right
  s_sym := sS_sym
  hexagon := sS_hexagon

variable (X) in
/-- **The discrete-object self-equivalence family as continuous fixed-smash action data.** -/
def selfEqDiscreteFixedSmash : FixedSmashData.{u} := (selfEqDiscrete X).toFixedSmash

end StableAdams.ConnectiveComplexKTheory.ContData
