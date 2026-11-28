module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.LegsRigidSections
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.Hypotheses
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.PointedLabels
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.PointedLabels
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Functoriality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Compactness.CompactlyGenerated.Sigma
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.DiskLegHom
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.SphereLeg
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.LabelTensorBlockSum
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.RigidSections
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.BasepointCofibration
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.NoZeroSectionRetraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Hausdorff face-fusion object as graded topological permutative data, and its two legs

The pointed Hausdorff object `ZT M` has basepoint HEP (`hasHEPk_ptT`), so no whisker is needed.

* `XY`, `topXY`, `ptY`, `hep_ptY`, `actY`, `tXY`, `sigY` and their laws (`actT`, `tensT`, `tensT_act`,
  `tensT_swap`, `tensT_assoc`, `glPtMulEquiv_tGAn`, `realizedDGL_constSym`);
* **`dY : GradedTopData`**, every field proved;
* `fXY`, **`aHomY : dY.Hom dDGL`** (the leg `a`, `aT_tens`, `aT_actT`);
* `yConstSym`, `yPointed`, **`rigSY`**, `aGFY`, `aFCY`, **`aRigY : rigSY ⟶ GL(D)`**;
* `bT_actT`, `bXY`, `bGY` (`glTI ∘ glPtMulEquiv`), `bFunY`, `bGFY`, `bFCY`, **`bRigY : rigSY ⟶ GL(ℂ, 𝕊)`**.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay
  StableAdams.ConnectiveComplexKTheory.Graded CategoryTheory unitInterval MulOpposite Set GradedPermCat
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates Matrix StableAdams.PolarDeformationRetraction

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

/-! ### The graded family -/

/-- The graded family: a point in grade `0`, the Hausdorff object `ZT M` in grade `M + 1`. -/
def XY : ℕ → Type
  | 0 => PUnit
  | M + 1 => ZT M

instance topXY : ∀ i, TopologicalSpace (XY i)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | M + 1 => inferInstanceAs (TopologicalSpace (ZT M))

theorem cgXY : ∀ i, UCompactlyGeneratedSpace.{0} (XY i)
  | 0 => inferInstanceAs (UCompactlyGeneratedSpace.{0} PUnit)
  | M + 1 => inferInstanceAs (UCompactlyGeneratedSpace.{0} (ZT M))

theorem t2XY : ∀ i, T2Space (XY i)
  | 0 => inferInstanceAs (T2Space PUnit)
  | M + 1 => inferInstanceAs (T2Space (ZT M))

/-- The basepoints. -/
def ptY : ∀ i, XY i
  | 0 => PUnit.unit
  | M + 1 => ptT M

theorem hep_ptY : ∀ i, HasHEPk ({ptY i} : Set (XY i))
  | 0 => hasHEPk_of_pointHEP (pointHEP_of_subsingleton (X := PUnit) _)
  | M + 1 => hasHEPk_ptT M

instance subsingleton_XY_zero : Subsingleton (XY 0) := inferInstanceAs (Subsingleton PUnit)

theorem continuous_actT_phiZ (M : ℕ) :
    Continuous fun p : ZT M × dDGL.G (M + 1) => actT (M := M) p.1 (phiZ M p.2) := by
  have hE : Continuous fun p : ZT M × dDGL.G (M + 1) => (p.1, phiZ M p.2) :=
    continuous_fst.prodMk ((continuous_phiZ M).comp continuous_snd)
  have h := (continuous_actT (M := M)).comp hE
  exact h.congr fun p => rfl

/-- The right action of the realized labels. -/
def actY : ∀ i, XY i → dDGL.G i → XY i
  | 0, x, _ => x
  | M + 1, w, g => actT (M := M) w (phiZ M g)

theorem actY_one : ∀ i (x : XY i), actY i x 1 = x
  | 0, _ => rfl
  | M + 1, w => (congrArg (actT (M := M) w) (map_one (phiZ M))).trans (actT_one (M := M) w)

theorem actY_mul : ∀ i (x : XY i) (g h : dDGL.G i), actY i x (g * h) = actY i (actY i x g) h
  | 0, _, _, _ => rfl
  | M + 1, w, g, h =>
    (congrArg (actT (M := M) w) (map_mul (phiZ M) g h)).trans (actT_mul (M := M) w _ _)

theorem continuous_actY : ∀ i, Continuous fun p : KSpace (XY i × dDGL.G i) =>
    actY i (show XY i × dDGL.G i from p).1 (show XY i × dDGL.G i from p).2
  | 0 => continuous_fst.comp continuous_kspace_val
  | M + 1 => by
    have h := (continuous_actT_phiZ M).comp (continuous_kspace_val (Y := ZT M × dDGL.G (M + 1)))
    exact h.congr fun p => rfl

/-- The tensor of the graded family. -/
def tXY : ∀ i j, XY i → XY j → XY (i + j)
  | 0, j, _, y => (Nat.zero_add j).symm ▸ y
  | _ + 1, 0, x, _ => x
  | M + 1, M' + 1, x, y => tensT (M := M) (M' := M') x y

theorem tXY_unit_left (j : ℕ) (u : XY 0) (y : XY j) : tXY 0 j u y = (Nat.zero_add j).symm ▸ y := rfl

theorem tXY_unit_right : ∀ i (x : XY i) (u : XY 0), tXY i 0 x u = x
  | 0, _, _ => Subsingleton.elim (α := XY 0) _ _
  | _ + 1, _, _ => rfl

theorem continuous_cast_XY {a b : ℕ} (h : a = b) : Continuous fun x : XY a => (h ▸ x : XY b) := by
  subst h
  exact continuous_id

theorem continuous_tXY : ∀ i j, Continuous fun p : KSpace (XY i × XY j) =>
    tXY i j (show XY i × XY j from p).1 (show XY i × XY j from p).2
  | 0, j => (continuous_cast_XY (Nat.zero_add j).symm).comp (continuous_snd.comp continuous_kspace_val)
  | _ + 1, 0 => continuous_fst.comp continuous_kspace_val
  | M + 1, M' + 1 => continuous_tensT (M := M) (M' := M')

theorem tXY_collapse_left : ∀ i j (y : XY j), 0 < i → 0 < j → tXY i j (ptY i) y = ptY (i + j)
  | 0, _, _, h, _ => absurd h (lt_irrefl 0)
  | _ + 1, 0, _, _, h => absurd h (lt_irrefl 0)
  | M + 1, M' + 1, y, _, _ => tensT_collapse_left (M := M) (M' := M') y

theorem tXY_collapse_right : ∀ i j (x : XY i), 0 < i → 0 < j → tXY i j x (ptY j) = ptY (i + j)
  | 0, _, _, h, _ => absurd h (lt_irrefl 0)
  | _ + 1, 0, _, _, h => absurd h (lt_irrefl 0)
  | M + 1, M' + 1, x, _, _ => tensT_collapse_right (M := M) (M' := M') x

theorem heq_cast_XY {a b : ℕ} (h : a = b) (x : XY a) : HEq (h ▸ x : XY b) x := by
  subst h
  rfl

theorem tXY_heq_left {a a' k : ℕ} (h : a = a') {x : XY a} {x' : XY a'} (hx : HEq x x') (z : XY k) :
    HEq (tXY a k x z) (tXY a' k x' z) := by
  subst h
  cases hx
  rfl

theorem tXY_heq_right {k a a' : ℕ} (h : a = a') (z : XY k) {x : XY a} {x' : XY a'} (hx : HEq x x') :
    HEq (tXY k a z x) (tXY k a' z x') := by
  subst h
  cases hx
  rfl

theorem tXY_act : ∀ i j (x : XY i) (y : XY j) (g : dDGL.G i) (h : dDGL.G j),
    tXY i j (actY i x g) (actY j y h) = actY (i + j) (tXY i j x y) (dDGL.tG i j g h)
  | 0, j, x, y, g, h => by
    have hg : g = 1 := dDGL.subsingleton_G_zero.elim _ _
    subst hg
    rw [show dDGL.tG 0 j 1 h = (Nat.zero_add j).symm ▸ h from dDGL.tG_unit_left j 1 h]
    show ((Nat.zero_add j).symm ▸ actY j y h : XY (0 + j)) = actY (0 + j) ((Nat.zero_add j).symm ▸ y)
      ((Nat.zero_add j).symm ▸ h)
    generalize (Nat.zero_add j).symm = e
    generalize 0 + j = k at e ⊢
    subst e
    rfl
  | M + 1, 0, x, y, g, h => by
    have hh : h = 1 := dDGL.subsingleton_G_zero.elim _ _
    subst hh
    rw [show dDGL.tG (M + 1) 0 g 1 = g from dDGL.tG_unit_right (M + 1) g 1]
    rfl
  | M + 1, M' + 1, x, y, g, h =>
    (tensT_act (M := M) (M' := M') x y (phiZ M g) (phiZ M' h)).trans
      (congrArg (actT (M := M + 1 + M') (tensT (M := M) (M' := M') x y)) (glPtMulEquiv_tGAn M M' g h).symm)

/-! ### The symmetry and the graded data -/

/-- The symmetry label: the realized label at the basepoints. -/
def sigY (i j : ℕ) (_ : XY i) (_ : XY j) : dDGL.G (i + j) := dDGL.sig i j (dDGL.pt i) (dDGL.pt j)

theorem phiZ_sigY (M M' : ℕ) (x : XY (M + 1)) (y : XY (M' + 1)) :
    phiZ (M + 1 + M') (sigY (M + 1) (M' + 1) x y) = sigT M M' := by
  rw [sigT_eq_monoGL]
  exact glPt_sigR M M' _ _

theorem sigY_natural (i j : ℕ) (x : XY i) (y : XY j) (g : dDGL.G i) (h : dDGL.G j) :
    dDGL.tG i j g h * sigY i j (actY i x g) (actY j y h) =
      sigY i j x y * (Nat.add_comm j i ▸ dDGL.tG j i h g : dDGL.G (i + j)) := by
  have hn := dDGL.sig_natural i j (dDGL.pt i) (dDGL.pt j) g h
  rw [dsig_const i j (dDGL.act i _ g) (dDGL.act j _ h)] at hn
  exact hn

theorem sigY_unit_left (j : ℕ) (u : XY 0) (y : XY j) : sigY 0 j u y = 1 := dDGL.sig_unit_left j _ _

theorem sigY_unit_right (i : ℕ) (x : XY i) (u : XY 0) : sigY i 0 x u = 1 := dDGL.sig_unit_right i _ _

theorem sigY_sig (i j : ℕ) (x : XY i) (y : XY j) :
    sigY i j x y * (Nat.add_comm j i ▸ sigY j i y x : dDGL.G (i + j)) = 1 := dDGL.sig_sig i j _ _

theorem hexagonY (i j k : ℕ) (x : XY i) (y : XY j) (z : XY k) :
    (Nat.add_assoc i j k ▸ sigY (i + j) k (tXY i j x y) z : dDGL.G (i + (j + k))) =
      dDGL.tG i (j + k) 1 (sigY j k y z) *
        (rankHex i j k ▸ dDGL.tG (i + k) j (sigY i k x z) 1 : dDGL.G (i + (j + k))) := by
  have hx := dDGL.hexagon i j k (dDGL.pt i) (dDGL.pt j) (dDGL.pt k)
  rw [dsig_const (i + j) k (dDGL.tX i j _ _) _] at hx
  exact hx

theorem castT_heq {A B : ℕ} (h : A = B) (w : ZT A) : HEq (castT h w) w := by
  subst h
  rfl

theorem sigY_tgt : ∀ i j (x : XY i) (y : XY j),
    actY (i + j) (tXY i j x y) (sigY i j x y) = (Nat.add_comm j i ▸ tXY j i y x : XY (i + j))
  | 0, j, x, y => by
    rw [sigY_unit_left, actY_one]
    refine eq_of_heq ((heq_cast_XY _ _).trans ?_)
    refine HEq.trans ?_ (heq_cast_XY _ _).symm
    exact HEq.symm (by rw [tXY_unit_right])
  | M + 1, 0, x, y => by
    rw [sigY_unit_right, actY_one]
    refine eq_of_heq (HEq.trans ?_ (heq_cast_XY _ _).symm)
    exact (heq_cast_XY _ _).symm
  | M + 1, M' + 1, x, y => by
    show actT (M := M + 1 + M') (tensT (M := M) (M' := M') x y) (phiZ (M + 1 + M') (sigY (M + 1) (M' + 1) x y)) = _
    rw [phiZ_sigY]
    exact eq_of_heq ((heq_of_eq (tensT_swap (M := M) (M' := M') x y)).trans
      ((castT_heq _ _).trans (heq_cast_XY (Nat.add_comm (M' + 1) (M + 1)) (tXY (M' + 1) (M + 1) y x)).symm))

theorem tXY_assoc : ∀ i j k (x : XY i) (y : XY j) (z : XY k),
    (Nat.add_assoc i j k ▸ tXY (i + j) k (tXY i j x y) z : XY (i + (j + k))) = tXY i (j + k) x (tXY j k y z)
  | 0, j, k, x, y, z => by
    refine eq_of_heq ((heq_cast_XY _ _).trans (HEq.trans ?_ (heq_cast_XY _ _).symm))
    exact tXY_heq_left (Nat.zero_add j) (heq_cast_XY _ _) z
  | M + 1, 0, k, x, y, z => by
    refine eq_of_heq ((heq_cast_XY _ _).trans ?_)
    exact (tXY_heq_right (Nat.zero_add k) (x : XY (M + 1)) (heq_cast_XY _ _)).symm
  | M + 1, M' + 1, 0, x, y, z =>
    eq_of_heq ((heq_cast_XY (Nat.add_assoc (M + 1) (M' + 1) 0)
      (tXY (M + 1 + (M' + 1)) 0 (tXY (M + 1) (M' + 1) x y) z)).trans HEq.rfl)
  | M + 1, M' + 1, M'' + 1, x, y, z => by
    refine eq_of_heq ((heq_cast_XY _ _).trans ?_)
    have h := tensT_assoc (M := M) (M' := M') (M'' := M'') x y z
    exact (castT_heq _ _).symm.trans (heq_of_eq h)

theorem continuous_sigY (i j : ℕ) : Continuous fun p : KSpace (XY i × XY j) =>
    sigY i j (show XY i × XY j from p).1 (show XY i × XY j from p).2 := continuous_const

/-- **The Hausdorff face-fusion object as graded topological permutative data.** -/
def dY : GradedTopData where
  X := XY
  G := dDGL.G
  grpG := dDGL.grpG
  topX := topXY
  topG := dDGL.topG
  cgX := cgXY
  cgG := dDGL.cgG
  t2X := t2XY
  t2G := dDGL.t2G
  pt := ptY
  hep_pt := hep_ptY
  hep_one := dDGL.hep_one
  subsingleton_X_zero := subsingleton_XY_zero
  subsingleton_G_zero := dDGL.subsingleton_G_zero
  continuous_mul := dDGL.continuous_mul
  continuous_inv := dDGL.continuous_inv
  act := actY
  act_one := actY_one
  act_mul := actY_mul
  continuous_act := continuous_actY
  tX := tXY
  tG := dDGL.tG
  sig := sigY
  continuous_tX := continuous_tXY
  continuous_tG := dDGL.continuous_tG
  continuous_sig := continuous_sigY
  tG_one := dDGL.tG_one
  tG_mul := dDGL.tG_mul
  tX_act := tXY_act
  collapse_left := tXY_collapse_left
  collapse_right := tXY_collapse_right
  tX_unit_left := tXY_unit_left
  tX_unit_right := tXY_unit_right
  tG_unit_left := dDGL.tG_unit_left
  tG_unit_right := dDGL.tG_unit_right
  tX_assoc := tXY_assoc
  tG_assoc := dDGL.tG_assoc
  sig_tgt := sigY_tgt
  sig_natural := sigY_natural
  sig_unit_left := sigY_unit_left
  sig_unit_right := sigY_unit_right
  sig_sig := sigY_sig
  hexagon := hexagonY

/-! ### The leg `a` -/

/-- The leg `a` on the graded family. -/
def fXY : ∀ i, XY i → dDGL.X i
  | 0, _ => dDGL.pt 0
  | M + 1, w => aT (M := M) w

theorem fXY_cast {a b : ℕ} (h : a = b) (x : XY a) : fXY b (h ▸ x) = (h ▸ fXY a x : dDGL.X b) := by
  subst h
  rfl

theorem continuous_fXY : ∀ i, Continuous (fXY i)
  | 0 => continuous_const
  | M + 1 => continuous_aT (M := M)

theorem fXY_tX : ∀ i j (x : XY i) (y : XY j), fXY (i + j) (tXY i j x y) = dDGL.tX i j (fXY i x) (fXY j y)
  | 0, j, x, y => by
    rw [dDGL.tX_unit_left]
    exact fXY_cast (Nat.zero_add j).symm y
  | M + 1, 0, x, y => (dDGL.tX_unit_right (M + 1) (fXY (M + 1) x) (fXY 0 y)).symm
  | M + 1, M' + 1, x, y => aT_tens (M := M) (M' := M') x y

theorem fXY_act : ∀ i (x : XY i) (g : dDGL.G i), fXY i (actY i x g) = dDGL.act i (fXY i x) g
  | 0, _, _ => dDGL.subsingleton_X_zero.elim _ _
  | M + 1, w, g =>
    (aT_actT (M := M) w (phiZ M g)).trans
      (congrArg (dglBlock.actR (M + 1) (aT (M := M) w)) ((glPtMulEquiv (M + 1)).symm_apply_apply g))

/-- **The leg `a` as a morphism of graded topological permutative data.** -/
def aHomY : dY.Hom dDGL where
  fX := fXY
  fG _ := MonoidHom.id _
  continuous_fX := continuous_fXY
  continuous_fG _ := continuous_id
  fX_pt
    | 0 => rfl
    | M + 1 => aT_ptT M
  fX_act := fXY_act
  fX_tX := fXY_tX
  fG_tG _ _ _ _ := rfl
  fG_sig i j x y := (dsig_const i j (fXY i x) (fXY j y)).symm

/-! ### `RigSObj` packaging and the leg `a` -/

theorem yConstSym : dY.toGradedTPC.ConstantSymmetry := by
  obtain ⟨s, hs⟩ := realizedDGL_constSym
  exact ⟨s, fun i j _ _ => hs i j _ _⟩

theorem yPointed : PointedLabels dY.toGradedTPC
  | 0, _ => rfl
  | M + 1, g => actT_ptT (M := M) (phiZ M g)

/-- **The Hausdorff face-fusion object as a Γ-space with rigid sections.** -/
abbrev rigSY : RigSObj.{0} := mayRigSObj yConstSym yPointed

def aGFY : GradedContPermFunctor dY.toGradedTPC realizedDGL where
  F := aHomY.toContPermFunctor
  fX := fXY
  fG _ := MonoidHom.id _
  obEquiv_obMap _ := rfl
  morEquiv_morMap _ := rfl

theorem aFCY : FixedCompat yConstSym realizedDGL_constSym aGFY where
  continuous_fX := continuous_fXY
  continuous_fG _ := continuous_id
  fX_pt := aHomY.fX_pt
  fX_act := fXY_act
  fX_tX := fXY_tX
  fG_tG _ _ _ _ := rfl
  fG_s i j := by
    rw [constSym_eq_sig yConstSym, constSym_eq_sig realizedDGL_constSym]
    rfl

/-- **The leg `a` as a strict morphism of Γ-spaces with rigid sections.** -/
def aRigY : rigSY ⟶ mayRigSObj realizedDGL_constSym
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels :=
  rigSObjPush (hptP := yPointed) (hptQ := StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels) aFCY

/-! ### The leg `b` -/

theorem bT_actT {M : ℕ} (w : ZT M) (g : GL (Fin (M + 1)) ℂ) :
    bT (actT w g) = compactAct (trInvN g)⁻¹ (bT w) := by
  induction w using T2Quotient.inductionOn with
  | h x =>
    show bB (gZB g⁻¹ (show ZQB M from x)) = compactAct (trInvN g)⁻¹ (bB (show ZQB M from x))
    rw [bB_frame, trInvN_inv]

/-- The leg `b` on the graded family. -/
def bXY : ∀ i, XY i → SphX i
  | 0, _ => ptX 0
  | M + 1, w => ⟨bT (M := M) w, fun h => absurd h (Nat.succ_ne_zero M)⟩

theorem continuous_bXY : ∀ i, Continuous (bXY i)
  | 0 => continuous_const
  | M + 1 => (continuous_bT (M := M)).subtype_mk _

theorem bXY_pt : ∀ i, bXY i (ptY i) = ptX i
  | 0 => rfl
  | M + 1 => Subtype.ext (bT_ptT M)

theorem bXY_act : ∀ i (x : XY i) (g : dDGL.G i), bXY i (actY i x g) = actX (bXY i x) (bGZ i g)
  | 0, _, _ => Subsingleton.elim _ _
  | M + 1, w, g => Subtype.ext (by
    show bT (M := M) (actT (M := M) w (phiZ M g)) = compactAct (glTI (M + 1) (phiZ M g))⁻¹ (bT (M := M) w)
    exact (bT_actT (M := M) w (phiZ M g)).trans
      (congrArg (fun a => compactAct a⁻¹ (bT (M := M) w)) (glTI_eq_trInvN (phiZ M g)).symm))

lemma valX_bXY_cast {a b : ℕ} (h : a = b) (x : XY a) : valX (bXY b (h ▸ x)) = valX (bXY a x) := by
  subst h; rfl

theorem bXY_tX : ∀ i j (x : XY i) (y : XY j), bXY (i + j) (tXY i j x y) = tXs (bXY i x) (bXY j y)
  | 0, j, x, y => by
    apply valX_injective
    rw [valX_tXs]
    calc valX (bXY (0 + j) (tXY 0 j x y)) = valX (bXY j y) := valX_bXY_cast (Nat.zero_add j).symm y
      _ = catO 0 (valX (bXY 0 x)) (valX (bXY j y)) := by
        show _ = catO 0 (valX (ptX 0)) _
        rw [valX_ptX_zero, StableAdams.ConnectiveComplexKTheory.Graded.catO_zero_left]
  | M + 1, 0, x, y => by
    apply valX_injective
    rw [valX_tXs]
    show valX (bXY (M + 1) x) = catO (M + 1) _ (valX (ptX 0))
    rw [valX_ptX_zero, StableAdams.ConnectiveComplexKTheory.Graded.catO_zero_right]
  | M + 1, M' + 1, x, y => Subtype.ext (by
    show bT (M := M + 1 + M') (tensT (M := M) (M' := M') x y) = csSmash (M + 1) (M' + 1) (bT (M := M) x, bT (M := M') y)
    exact bT_tens x y)

theorem bGZ_sigY (i j : ℕ) (x : XY i) (y : XY j) : bGZ (i + j) (sigY i j x y) = sigU i j :=
  bGZ_sig i j (ptZ i) (ptZ j)

/-- **The leg `b` as a continuous strict permutative functor into `GL(ℂ, 𝕊)`.** -/
def bFunY : ContPermFunctor dY.toContPermCat glContPermCat where
  obMap a := ⟨a.1, bXY a.1 a.2⟩
  morMap m := mkM m.1 (bXY m.1 (GradedTopData.mx m)) (bGZ m.1 (GradedTopData.mg m))
  continuous_obMap := continuous_sigma fun i => continuous_sigmaMk.comp (continuous_bXY i)
  continuous_morMap := by
    refine continuous_sigma fun i => ?_
    have hq : Continuous fun q : KSpace (dY.X i × dY.G i) => (show dY.X i × dY.G i from q) :=
      KTest.continuous_kspace_val'
    exact (@continuous_sigmaMk ℕ (fun n => SphX n × MatrixUnits n) _ i).comp
      (((continuous_bXY i).comp (continuous_fst.comp hq)).prodMk ((continuous_bGZ i).comp (continuous_snd.comp hq)))
  src_morMap _ := rfl
  tgt_morMap f := by
    obtain ⟨i, x, g, rfl⟩ := dY.exists_mkM f
    exact congrArg (Sigma.mk i) (bXY_act i x g).symm
  morMap_ident a := by
    obtain ⟨i, x⟩ := a
    show mkM i (bXY i x) (bGZ i 1) = mkM i (bXY i x) 1
    rw [map_one]
  morMap_comp f g h := by
    obtain ⟨i, x, a, rfl⟩ := dY.exists_mkM f
    obtain ⟨j, y, b, rfl⟩ := dY.exists_mkM g
    obtain ⟨hij, -⟩ := dY.eq_of_tgt_eq_src h
    subst hij
    exact congrArg (mkM i (bXY i x)) (map_mul (bGZ i) a b)
  obMap_unit := by
    show (⟨0, bXY 0 (dY.pt 0)⟩ : GOb) = ⟨0, ptX 0⟩
    rfl
  obMap_tensor a b := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    show (⟨i + j, bXY (i + j) (dY.tX i j x y)⟩ : GOb) = ⟨i + j, tXs (bXY i x) (bXY j y)⟩
    exact congrArg (Sigma.mk (i + j)) (bXY_tX i j x y)
  morMap_tensor f g := by
    obtain ⟨i, x, a, rfl⟩ := dY.exists_mkM f
    obtain ⟨j, y, b, rfl⟩ := dY.exists_mkM g
    show mkM (i + j) (bXY (i + j) (dY.tX i j x y)) (bGZ (i + j) (dY.tG i j a b)) =
      mkM (i + j) (tXs (bXY i x) (bXY j y)) (blockUnits i j (bGZ i a, bGZ j b))
    exact congrArg₂ (mkM (i + j)) (bXY_tX i j x y) (bGZ_tG i j a b)
  morMap_sym a b := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    show mkM (i + j) (bXY (i + j) (dY.tX i j x y)) (bGZ (i + j) (dY.sig i j x y)) =
      mkM (i + j) (tXs (bXY i x) (bXY j y)) (sigU i j)
    exact congrArg₂ (mkM (i + j)) (bXY_tX i j x y) (bGZ_sigY i j x y)

def bGFY : GradedContPermFunctor dY.toGradedTPC glTPC where
  F := bFunY
  fX := bXY
  fG := bGZ
  obEquiv_obMap _ := rfl
  morEquiv_morMap _ := rfl

theorem bFCY : FixedCompat yConstSym glTPC_constantSymmetry bGFY where
  continuous_fX := continuous_bXY
  continuous_fG := continuous_bGZ
  fX_pt := bXY_pt
  fX_act := bXY_act
  fX_tX := bXY_tX
  fG_tG := bGZ_tG
  fG_s i j :=
    (congrArg (bGZ (i + j)) (choose_constantSymmetry yConstSym i j)).trans
      ((bGZ_sigY i j (ptY i) (ptY j)).trans (choose_constantSymmetry glTPC_constantSymmetry i j).symm)

/-- **The leg `b` as a strict morphism of Γ-spaces with rigid sections.** -/
def bRigY : rigSY ⟶ mayRigSObj glTPC_constantSymmetry pointedLabels_GL :=
  rigSObjPush (hptP := yPointed) (hptQ := pointedLabels_GL) bFCY

end StableAdams.ArithmeticFractureSquare.Coherent
