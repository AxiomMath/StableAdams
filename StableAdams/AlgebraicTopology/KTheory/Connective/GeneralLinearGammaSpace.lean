module

public import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryRankGrading
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.Functoriality
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.GradedPermutative
import StableAdams.Analysis.Matrix.PolarDecomposition.CGWHTopology
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.NoZeroSectionRetraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general-linear Γ-space `BGL^top(ℂ)` and the unitary inclusion

`BGL^top(ℂ)`: objects `ℕ` (discrete), arrows `∐ GL_i`, the block sum
`blockUnits` and block-transposition symmetry `sigU`. The construction mirrors the unitary category `𝒰` with the
general-linear value identities.

* `glNatPermCat`, `glNatContPermCat`, `glNatTPC : GradedTPC.{0}` (nondegenerate units: `hasHEPk_one_GL`);
* `BGLnatGraded := GammaSpaceRigidSections.mayGraded glNatTPC`, `BGLnat := BGLnatGraded.E`, with its **dimension map** `dimHom`;
* **`inclTPC : GradedContPermFunctor uTPC glNatTPC`**: the strict inclusion `U(i) ⊂ GL_i` (identity on objects,
  `Unitary.toUnits` on labels; block sums by `toUnits_comp_blockUnitary`, symmetries since
  `toUnits (σᵤ(i,j)) = sigU i j`);
* `inclGraded := GammaSpaceRigidSections.gradedPush inclTPC : GradedHom KGeomGraded BGLnatGraded`, and **`incl_rank`**: the rank square
  `inclΓ ≫ dimHom = rankHom` of Γ-spaces over `𝒩`.
-/

noncomputable section

open CategoryTheory StableAdams.PolarDeformationRetraction Matrix StableAdams.SectionedFibrationClassification Topology StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The arrows `∐ GL_i`. -/
abbrev GLMor : Type := Σ i, MatrixUnits i

/-- The arrow with label `a ∈ GL_i`. -/
def mkGL (i : ℕ) (a : MatrixUnits i) : GLMor := ⟨i, a⟩

theorem morExtGL {f g : GLMor} (h1 : f.1 = g.1) (h2 : valG f.2 = valG g.2) : f = g := by
  obtain ⟨i, u⟩ := f
  obtain ⟨j, v⟩ := g
  simp only at h1
  subst h1
  rw [show u = v from valG_injective i h2]

/-- Composition multiplies labels. -/
def compGL (f g : GLMor) (h : f.1 = g.1) : GLMor := mkGL f.1 (f.2 * (h.symm ▸ g.2))

/-- Tensor of arrows: the block sum. -/
def tensorMorGL (f g : GLMor) : GLMor := mkGL (f.1 + g.1) (blockUnits f.1 g.1 (f.2, g.2))

/-- The symmetry. -/
def symGL (a b : ℕ) : GLMor := mkGL (a + b) (sigU a b)

theorem valG_compGL (f g : GLMor) (h : f.1 = g.1) : valG (compGL f g h).2 = mmV f.1 (valG f.2) (valG g.2) := by
  change valG (f.2 * (h.symm ▸ g.2)) = _
  rw [valG_mul, valG_cast]

theorem valG_tensorMorGL (f g : GLMor) : valG (tensorMorGL f g).2 = blk f.1 (valG f.2) (valG g.2) :=
  valG_blockUnits _ _

/-- **The general-linear permutative category `GL^top(ℂ)`.** -/
abbrev glNatPermCat : PermCat.{0} where
  Ob := ℕ
  Mor := GLMor
  src f := f.1
  tgt f := f.1
  ident i := mkGL i 1
  comp := compGL
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ h := h
  ident_comp f := by
    obtain ⟨i, a⟩ := f
    change mkGL i (1 * a) = mkGL i a
    rw [one_mul]
  comp_ident f := by
    obtain ⟨i, a⟩ := f
    change mkGL i (a * 1) = mkGL i a
    rw [mul_one]
  assoc f g k h₁ h₂ := by
    obtain ⟨i, a⟩ := f
    obtain ⟨j, b⟩ := g
    obtain ⟨l, c⟩ := k
    simp only at h₁ h₂
    subst h₁ h₂
    change mkGL _ (a * b * c) = mkGL _ (a * (b * c))
    rw [mul_assoc]
  unit := 0
  tensorOb a b := a + b
  tensorMor := tensorMorGL
  src_tensor _ _ := rfl
  tgt_tensor _ _ := rfl
  tensor_ident a b := by
    change mkGL (a + b) (blockUnits a b (1, 1)) = mkGL (a + b) 1
    rw [show ((1 : MatrixUnits a), (1 : MatrixUnits b)) = 1 from rfl, map_one]
  tensor_comp f f' g g' h h' := by
    obtain ⟨i, a⟩ := f
    obtain ⟨i', a'⟩ := f'
    obtain ⟨k, b⟩ := g
    obtain ⟨k', b'⟩ := g'
    simp only at h h'
    subst h h'
    change mkGL _ (blockUnits _ _ (a * a', b * b')) = mkGL _ (blockUnits _ _ (a, b) * blockUnits _ _ (a', b'))
    rw [← map_mul]
    rfl
  tensorOb_assoc a b c := Nat.add_assoc _ _ _
  tensorMor_assoc f g k := morExtGL (Nat.add_assoc _ _ _)
    (by rw [valG_tensorMorGL, valG_tensorMorGL, valG_tensorMorGL, valG_tensorMorGL]; exact blk_assoc _ _ _ _ _)
  unit_tensorOb a := Nat.zero_add _
  tensorOb_unit a := Nat.add_zero _
  unit_tensorMor f := morExtGL (Nat.zero_add _) (by rw [valG_tensorMorGL]; exact blk_zero_left _ _)
  tensorMor_unit f := morExtGL (Nat.add_zero _)
    (by rw [valG_tensorMorGL]; exact blk_zero_right (valG_supp f.2) _ (valG_zero_eq (1 : MatrixUnits 0)))
  sym := symGL
  src_sym _ _ := rfl
  tgt_sym a b := Nat.add_comm _ _
  sym_natural f g := morExtGL rfl ((valG_compGL _ _ _).trans (Eq.trans (by
    change mmV _ (valG (blockUnits f.1 g.1 (f.2, g.2))) (valG (sigU f.1 g.1)) =
      mmV _ (valG (sigU f.1 g.1)) (valG (blockUnits g.1 f.1 (g.2, f.2)))
    rw [valG_blockUnits, valG_blockUnits, valG_sigU]
    exact blk_mul_sigV (valG_supp _) (valG_supp _)) (valG_compGL _ _ _).symm))
  sym_unit_left a := morExtGL (Nat.zero_add _) (by
    change valG (sigU 0 a) = valG (1 : MatrixUnits a)
    rw [valG_sigU, valG_one, sigV_zero_left])
  sym_unit_right a := morExtGL (Nat.add_zero _) (by
    change valG (sigU a 0) = valG (1 : MatrixUnits a)
    rw [valG_sigU, valG_one, sigV_zero_right])
  sym_sym a b := morExtGL rfl ((valG_compGL _ _ _).trans (by
    change mmV _ (valG (sigU a b)) (valG (sigU b a)) = valG (1 : MatrixUnits (a + b))
    rw [valG_sigU, valG_sigU, valG_one]; exact sigV_mul_sigV _ _))
  hexagon a b c := morExtGL (Nat.add_assoc _ _ _) (Eq.trans (by
    change valG (sigU (a + b) c) = mmV _ (valG (blockUnits a (b + c) (1, sigU b c)))
      (valG (blockUnits (a + c) b (sigU a c, 1)))
    rw [valG_blockUnits, valG_blockUnits, valG_sigU, valG_sigU, valG_sigU, valG_one, valG_one]
    exact sigV_hexagon _ _ _) (valG_compGL _ _ _).symm)

theorem continuous_compGL :
    Continuous fun p : {p : GLMor × GLMor // p.1.1 = p.2.1} => compGL p.1.1 p.1.2 p.2 := by
  refine continuous_of_openEmbedding_cover _ fun p => ?_
  obtain ⟨⟨⟨i, f⟩, ⟨j, g⟩⟩, h⟩ := p
  have e : j = i := h.symm
  subst e
  refine ⟨_, inferInstance, {p : GLMor × GLMor | p.1.1 = p.2.1}.restrictPreimage (Prod.map (Sigma.mk j) (Sigma.mk j)),
    (IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk).restrictPreimage _,
    ⟨⟨(f, g), h⟩, rfl⟩, ?_⟩
  exact (continuous_sigmaMk (σ := fun i => MatrixUnits i)).comp ((continuous_fst.comp continuous_subtype_val).mul
    (continuous_snd.comp continuous_subtype_val))

theorem continuous_tensorMorGL : Continuous fun p : GLMor × GLMor => tensorMorGL p.1 p.2 := by
  refine continuous_of_openEmbedding_cover _ fun p => ⟨_, inferInstance, _,
    IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk, prod_cover p, ?_⟩
  show Continuous fun q : MatrixUnits p.1.1 × MatrixUnits p.2.1 =>
    (⟨p.1.1 + p.2.1, blockUnits p.1.1 p.2.1 q⟩ : GLMor)
  exact continuous_sigmaMk.comp (continuous_blockUnits p.1.1 p.2.1)

/-- **`GL^top(ℂ)` as a continuous permutative category.** -/
def glNatContPermCat : ContPermCat.{0} where
  toPermCat := glNatPermCat
  topOb := inferInstanceAs (TopologicalSpace ℕ)
  topMor := inferInstanceAs (TopologicalSpace GLMor)
  cgOb := inferInstanceAs (UCompactlyGeneratedSpace.{0} ℕ)
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{0} GLMor)
  whOb := isWeakHausdorff_of_t2 _
  whMor := isWeakHausdorff_of_t2 _
  continuous_src := continuous_sigma fun _ => continuous_const
  continuous_tgt := continuous_sigma fun _ => continuous_const
  continuous_ident := continuous_of_discreteTopology
  continuous_comp := continuous_le_dom (cg_le _) continuous_compGL
  continuous_tensorOb := continuous_le_dom (cg_le _) continuous_of_discreteTopology
  continuous_tensorMor := continuous_le_dom (cg_le _) continuous_tensorMorGL
  continuous_sym := continuous_le_dom (cg_le _) continuous_of_discreteTopology

/-- `Mor GL^top(ℂ) = ∐ᵢ GL_i ≃ₜ ∐ᵢ * ×_k GL_i`. -/
def glMorEquiv : GLMor ≃ₜ Σ i, KSpace (PUnit.{1} × MatrixUnits i) where
  toFun m := ⟨m.1, show KSpace (PUnit.{1} × MatrixUnits m.1) from (PUnit.unit, m.2)⟩
  invFun p := ⟨p.1, (show PUnit.{1} × MatrixUnits p.1 from p.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma_iff.2 fun i =>
    continuous_sigmaMk.comp ((kspaceHomeomorph (PUnit.{1} × MatrixUnits i)).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_sigma_iff.2 fun i =>
    continuous_sigmaMk.comp (continuous_snd.comp (kspaceHomeomorph (PUnit.{1} × MatrixUnits i)).continuous)

/-- **`GL^top(ℂ)` as a graded topological permutative category.** -/
def glNatTPC : GradedTPC.{0} where
  toContPermCat := glNatContPermCat
  X _ := PUnit.{1}
  G := MatrixUnits
  pt _ := PUnit.unit
  hep_pt _ := hasHEPk_pt_unit
  hep_one := hasHEPk_one_GL
  subsingleton_X_zero := inferInstance
  subsingleton_G_zero := inferInstance
  continuous_mul i := (continuous_mul (M := MatrixUnits i)).comp continuous_kspace_val
  act _ x _ := x
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  continuous_act i := continuous_fst.comp continuous_kspace_val
  obEquiv := uObEquiv
  morEquiv := glMorEquiv
  src_eq _ := rfl
  tgt_eq _ := rfl
  ident_eq _ := rfl
  comp_eq _ _ _ _ := rfl
  tX _ _ _ _ := PUnit.unit
  tG i j a b := blockUnits i j (a, b)
  tG_one i j := map_one (blockUnits i j)
  tG_mul i j a a' b b' := map_mul (blockUnits i j) (a, b) (a', b')
  continuous_tX _ _ := continuous_const
  continuous_tG i j := (continuous_blockUnits i j).comp continuous_kspace_val
  collapse_left _ _ _ _ _ := rfl
  collapse_right _ _ _ _ _ := rfl
  unit_eq := rfl
  tensorOb_eq _ _ := rfl
  tensorMor_eq _ _ := rfl
  sig i j _ _ := sigU i j
  continuous_sig _ _ := continuous_const
  sym_eq _ _ := rfl

/-- `BGL^top(ℂ)` graded over `𝒩` by dimensions. -/
abbrev BGLnatGraded : GammaSpaceRigidSections.GradedGamma.{0} := GammaSpaceRigidSections.mayGraded glNatTPC

/-- **The Γ-space `BGL^top(ℂ)`.** -/
abbrev BGLnat : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{0} := BGLnatGraded.E

/-- **The dimension map** `BGL^top(ℂ) ⟶ 𝒩`. -/
abbrev dimHom : BGLnat ⟶ StableAdams.GammaSpaceHomotopyTheory.natGammaSpace := BGLnatGraded.gradeHom

/-! ### The unitary inclusion -/

/-- The strict permutative inclusion `𝒰 → GL^top(ℂ)`. -/
def inclFunctor : ContPermFunctor uContPermCat glNatContPermCat where
  obMap := id
  morMap m := mkGL m.1 (Unitary.toUnits m.2)
  continuous_obMap := continuous_id
  continuous_morMap := continuous_sigma fun i => continuous_sigmaMk.comp (continuous_toUnitsU i)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := by
    change mkGL _ (Unitary.toUnits 1) = mkGL _ 1
    rw [map_one]
    rfl
  morMap_comp f g h := by
    obtain ⟨i, a⟩ := f
    obtain ⟨j, b⟩ := g
    obtain rfl : i = j := h
    change mkGL _ (Unitary.toUnits (a * b)) = mkGL _ (Unitary.toUnits a * Unitary.toUnits b)
    rw [map_mul]
  obMap_unit := rfl
  obMap_tensor _ _ := rfl
  morMap_tensor f g := by
    change mkGL _ (Unitary.toUnits (blockUnitary f.1 g.1 (f.2, g.2))) =
      mkGL _ (blockUnits f.1 g.1 (Unitary.toUnits f.2, Unitary.toUnits g.2))
    exact congrArg (mkGL _) (DFunLike.congr_fun (toUnits_comp_blockUnitary f.1 g.1) (f.2, g.2))
  morMap_sym _ _ := rfl

/-- **The unitary inclusion as a graded functor.** -/
def inclTPC : GradedContPermFunctor uTPC glNatTPC where
  F := inclFunctor
  fX _ x := x
  fG _ := Unitary.toUnits
  obEquiv_obMap _ := rfl
  morEquiv_morMap _ := rfl

/-- **The graded map `KGeom → BGL^top(ℂ)` induced by `U ⊂ GL`.** -/
abbrev inclGraded : GammaSpaceRigidSections.GradedHom KGeomGraded BGLnatGraded := GammaSpaceRigidSections.gradedPush inclTPC

/-- The underlying map of Γ-spaces. -/
abbrev inclΓ : KGeom ⟶ BGLnat := inclGraded.f

/-- **The rank square**: the unitary inclusion followed by the dimension is the rank. -/
theorem incl_rank : inclΓ ≫ dimHom = rankHom := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => ?_)))
  exact inclGraded.grade_f X.n K x

end StableAdams.ConnectiveComplexKTheory.KGeom
