module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.GradedObjects
public import StableAdams.AlgebraicTopology.GammaSpace.May.SingularNerve
public import Mathlib.Tactic.Linter.Style
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.UniformSpace.Uniformizable
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.ContinuousPermutative
public import StableAdams.Topology.Grassmannian.Infinite
public import StableAdams.AlgebraicTopology.GammaSpace.May.Special
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unitary permutative category and the geometric Γ-space `KGeom`

The **unitary permutative category** `𝒰`: objects `ℕ` (discrete), arrows `∐ₙ U(n)` (each `u ∈ U(n)` an
automorphism of `n`), composition by multiplication, tensor the ordered block sum `blockUnitary`, unit `0`,
and symmetry the block-transposition permutation unitary `σᵤ(i,j) = permUnitary (flipFin i j)` (whose image in
`GL` is the constant symmetry label `sigU i j`). Every permutative axiom is checked on the injective
value map `mext` (`morExtU`), with the value identities of the general-linear category.

* `uPermCat`, `uContPermCat : ContPermCat.{0}` (continuity on each grade);
* **`KGeom := maySingGamma uContPermCat`**: the May Γ-space of `𝒰`, special (`KGeom_isSpecial`), built
  without any general-linear or BGL input;
* **`kuGeom := KGeom.nabla`**, in the sequential pointed-simplicial spectrum model.
-/

noncomputable section

open StableAdams.PolarDeformationRetraction Matrix StableAdams.SectionedFibrationClassification Topology StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The arrows `∐ₙ U(n)`. -/
abbrev UMor : Type := Σ i, U i

/-- The arrow with label `u ∈ U(i)`. -/
def mkU (i : ℕ) (u : U i) : UMor := ⟨i, u⟩

/-- The value of a unitary label. -/
def valU {i : ℕ} (u : U i) : ℕ → ℕ → ℂ := mext (u : Mat i)

theorem valU_injective (i : ℕ) : Function.Injective (valU (i := i)) := fun u v h =>
  Subtype.ext (mext_injective i h)

theorem valU_supp {i : ℕ} (u : U i) : MSupp i (valU u) := mext_supp _

theorem valU_mul {i : ℕ} (u v : U i) : valU (u * v) = mmV i (valU u) (valU v) := mext_mul _ _

theorem valU_one (i : ℕ) : valU (1 : U i) = idV i := mext_one i

theorem valU_cast {i j : ℕ} (e : i = j) (u : U i) : valU (e ▸ u) = valU u := by
  subst e; rfl

theorem valU_block {i j : ℕ} (u : U i) (v : U j) : valU (blockUnitary i j (u, v)) = blk i (valU u) (valU v) :=
  mext_blockSum _ _

/-- The symmetry unitary `σᵤ(i,j)`. -/
def sigUU (i j : ℕ) : U (i + j) := permUnitary (flipFin i j)

theorem toUnits_sigUU (i j : ℕ) : Unitary.toUnits (sigUU i j) = sigU i j := rfl

theorem valU_sigUU (i j : ℕ) : valU (sigUU i j) = sigV i j := valG_sigU i j

theorem morExtU {f g : UMor} (h1 : f.1 = g.1) (h2 : valU f.2 = valU g.2) : f = g := by
  obtain ⟨i, u⟩ := f
  obtain ⟨j, v⟩ := g
  simp only at h1
  subst h1
  rw [show u = v from valU_injective i h2]

/-! ### The structure maps -/

/-- Composition multiplies labels. -/
def compU (f g : UMor) (h : f.1 = g.1) : UMor := mkU f.1 (f.2 * (h.symm ▸ g.2))

/-- Tensor of arrows: the ordered block sum. -/
def tensorMorU (f g : UMor) : UMor := mkU (f.1 + g.1) (blockUnitary f.1 g.1 (f.2, g.2))

/-- The symmetry. -/
def symU (a b : ℕ) : UMor := mkU (a + b) (sigUU a b)

theorem valU_comp (f g : UMor) (h : f.1 = g.1) : valU (compU f g h).2 = mmV f.1 (valU f.2) (valU g.2) := by
  change valU (f.2 * (h.symm ▸ g.2)) = _
  rw [valU_mul, valU_cast]

theorem valU_tensorMor (f g : UMor) : valU (tensorMorU f g).2 = blk f.1 (valU f.2) (valU g.2) := valU_block _ _

theorem valU_zero_eq (g : U 0) : ∀ k l, valU g k l = 0 := fun k l => valU_supp g k l (Or.inl (Nat.zero_le k))

/-- **The unitary permutative category.** -/
abbrev uPermCat : PermCat.{0} where
  Ob := ℕ
  Mor := UMor
  src f := f.1
  tgt f := f.1
  ident i := mkU i 1
  comp := compU
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ h := h
  ident_comp f := by
    obtain ⟨i, a⟩ := f
    change mkU i (1 * a) = mkU i a
    rw [one_mul]
  comp_ident f := by
    obtain ⟨i, a⟩ := f
    change mkU i (a * 1) = mkU i a
    rw [mul_one]
  assoc f g k h₁ h₂ := by
    obtain ⟨i, a⟩ := f
    obtain ⟨j, b⟩ := g
    obtain ⟨l, c⟩ := k
    simp only at h₁ h₂
    subst h₁ h₂
    change mkU _ (a * b * c) = mkU _ (a * (b * c))
    rw [mul_assoc]
  unit := 0
  tensorOb a b := a + b
  tensorMor := tensorMorU
  src_tensor _ _ := rfl
  tgt_tensor _ _ := rfl
  tensor_ident a b := by
    change mkU (a + b) (blockUnitary a b (1, 1)) = mkU (a + b) 1
    rw [show ((1 : U a), (1 : U b)) = 1 from rfl, map_one]
  tensor_comp f f' g g' h h' := by
    obtain ⟨i, a⟩ := f
    obtain ⟨i', a'⟩ := f'
    obtain ⟨k, b⟩ := g
    obtain ⟨k', b'⟩ := g'
    simp only at h h'
    subst h h'
    change mkU _ (blockUnitary _ _ (a * a', b * b')) = mkU _ (blockUnitary _ _ (a, b) * blockUnitary _ _ (a', b'))
    rw [← map_mul]
    rfl
  tensorOb_assoc a b c := Nat.add_assoc _ _ _
  tensorMor_assoc f g k := morExtU (Nat.add_assoc _ _ _)
    (by rw [valU_tensorMor, valU_tensorMor, valU_tensorMor, valU_tensorMor]; exact blk_assoc _ _ _ _ _)
  unit_tensorOb a := Nat.zero_add _
  tensorOb_unit a := Nat.add_zero _
  unit_tensorMor f := morExtU (Nat.zero_add _) (by rw [valU_tensorMor]; exact blk_zero_left _ _)
  tensorMor_unit f := morExtU (Nat.add_zero _)
    (by rw [valU_tensorMor]; exact blk_zero_right (valU_supp f.2) _ (valU_zero_eq (1 : U 0)))
  sym := symU
  src_sym _ _ := rfl
  tgt_sym a b := Nat.add_comm _ _
  sym_natural f g := morExtU rfl ((valU_comp _ _ _).trans (Eq.trans (by
    change mmV _ (valU (blockUnitary f.1 g.1 (f.2, g.2))) (valU (sigUU f.1 g.1)) =
      mmV _ (valU (sigUU f.1 g.1)) (valU (blockUnitary g.1 f.1 (g.2, f.2)))
    rw [valU_block, valU_block, valU_sigUU]
    exact blk_mul_sigV (valU_supp _) (valU_supp _)) (valU_comp _ _ _).symm))
  sym_unit_left a := morExtU (Nat.zero_add _) (by
    change valU (sigUU 0 a) = valU (1 : U a)
    rw [valU_sigUU, valU_one, sigV_zero_left])
  sym_unit_right a := morExtU (Nat.add_zero _) (by
    change valU (sigUU a 0) = valU (1 : U a)
    rw [valU_sigUU, valU_one, sigV_zero_right])
  sym_sym a b := morExtU rfl ((valU_comp _ _ _).trans (by
    change mmV _ (valU (sigUU a b)) (valU (sigUU b a)) = valU (1 : U (a + b))
    rw [valU_sigUU, valU_sigUU, valU_one]; exact sigV_mul_sigV _ _))
  hexagon a b c := morExtU (Nat.add_assoc _ _ _) (Eq.trans (by
    change valU (sigUU (a + b) c) = mmV _ (valU (blockUnitary a (b + c) (1, sigUU b c)))
      (valU (blockUnitary (a + c) b (sigUU a c, 1)))
    rw [valU_block, valU_block, valU_sigUU, valU_sigUU, valU_sigUU, valU_one, valU_one]
    exact sigV_hexagon _ _ _) (valU_comp _ _ _).symm)

/-! ### Continuity -/

theorem continuous_compU :
    Continuous fun p : {p : UMor × UMor // p.1.1 = p.2.1} => compU p.1.1 p.1.2 p.2 := by
  refine continuous_of_openEmbedding_cover _ fun p => ?_
  obtain ⟨⟨⟨i, f⟩, ⟨j, g⟩⟩, h⟩ := p
  have e : j = i := h.symm
  subst e
  refine ⟨_, inferInstance, {p : UMor × UMor | p.1.1 = p.2.1}.restrictPreimage (Prod.map (Sigma.mk j) (Sigma.mk j)),
    (IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk).restrictPreimage _,
    ⟨⟨(f, g), h⟩, rfl⟩, ?_⟩
  exact (continuous_sigmaMk (σ := fun i => U i)).comp ((continuous_fst.comp continuous_subtype_val).mul
    (continuous_snd.comp continuous_subtype_val))

theorem continuous_tensorMorU : Continuous fun p : UMor × UMor => tensorMorU p.1 p.2 := by
  refine continuous_of_openEmbedding_cover _ fun p => ⟨_, inferInstance, _,
    IsOpenEmbedding.sigmaMk.prodMap IsOpenEmbedding.sigmaMk, prod_cover p, ?_⟩
  show Continuous fun q : U p.1.1 × U p.2.1 => (⟨p.1.1 + p.2.1, blockUnitary p.1.1 p.2.1 q⟩ : UMor)
  exact continuous_sigmaMk.comp (continuous_blockUnitary p.1.1 p.2.1)

/-- **The unitary category as a continuous permutative category.** -/
def uContPermCat : ContPermCat.{0} where
  toPermCat := uPermCat
  topOb := inferInstanceAs (TopologicalSpace ℕ)
  topMor := inferInstanceAs (TopologicalSpace UMor)
  cgOb := inferInstanceAs (UCompactlyGeneratedSpace.{0} ℕ)
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{0} UMor)
  whOb := isWeakHausdorff_of_t2 _
  whMor := isWeakHausdorff_of_t2 _
  continuous_src := continuous_sigma fun _ => continuous_const
  continuous_tgt := continuous_sigma fun _ => continuous_const
  continuous_ident := continuous_of_discreteTopology
  continuous_comp := continuous_le_dom (cg_le _) continuous_compU
  continuous_tensorOb := continuous_le_dom (cg_le _) continuous_of_discreteTopology
  continuous_tensorMor := continuous_le_dom (cg_le _) continuous_tensorMorU
  continuous_sym := continuous_le_dom (cg_le _) continuous_of_discreteTopology

/-! ### The geometric Γ-space and spectrum -/

set_option linter.dupNamespace false in
/-- **The geometric connective K Γ-space**: the May Γ-space of the unitary permutative category. -/
abbrev KGeom : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{0} := GammaSpaceRigidSections.maySingGamma uContPermCat

/-- `KGeom` is special. -/
theorem KGeom_isSpecial : KGeom.IsSpecial := GammaSpaceRigidSections.maySingGamma_isSpecial uContPermCat

/-- **The geometric connective K-theory spectrum** `kuGeom := KGeom.nabla`. -/
abbrev kuGeom : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0} := KGeom.nabla

end StableAdams.ConnectiveComplexKTheory.KGeom
