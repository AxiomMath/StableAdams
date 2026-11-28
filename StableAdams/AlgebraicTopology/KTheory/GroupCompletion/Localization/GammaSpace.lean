module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryGammaSpace
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.ContinuousPermutative
import StableAdams.AlgebraicTopology.GammaSpace.May.Special
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `S⁻¹𝒰` as a continuous permutative category, its May Γ-space, and the strict unit

* the arrows `SMor` carry the topology induced by `(m, n, M, N, α, β, φ)` (discrete grades, entrywise topology on
  the finitely supported matrices); it is metrizable (`instMetrizableSpaceSMor`), hence compactly generated and
  Hausdorff;
* composition and tensor are continuous (`continuous_sComp`, `continuous_sTen`): on each locus of fixed grades
  they are finite sums of products of entries (`continuous_mmV_fam`, `continuous_blk2_fam`);
* **`sContPermCat : ContPermCat.{0}`**, the localization as a continuous permutative category;
* **`sGamma := GammaSpaceRigidSections.maySingGamma sContPermCat`**, its May Γ-space, special by May specialness
  (`sGamma_isSpecial`);
* **`unitF : ContPermFunctor uContPermCat sContPermCat`**, `n ↦ (n, 0)`, `u ↦ (u*, 0, 0)`: a strict
  continuous permutative functor (identities, composition, block sums and the block-transposition symmetry are
  preserved on the nose);
* **`unitΓ := GammaSpaceRigidSections.maySingGammaMap unitF : KGeom ⟶ sGamma`**, the strict unit, natural in every finite pointed
  map, for every arity including `0`, by May functoriality.
-/

noncomputable section

open Topology TopologicalSpace StableAdams.ConnectiveComplexKTheory.Graded StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

/-- The coordinates of an arrow. -/
abbrev Tup : Type := (ℕ × ℕ × ℕ × ℕ) × ((ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ) × (ℕ → ℕ → ℂ))

/-- The coordinate map. -/
def toTup (f : SMor) : Tup := ((f.m, f.n, f.M, f.N), (f.α, f.β, f.φ))

theorem toTup_injective : Function.Injective toTup := fun f g h => by
  simp only [toTup, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  exact SMor.ext h1 h2 h3 h4 h5 h6 h7

instance : TopologicalSpace SMor := TopologicalSpace.induced toTup inferInstance

theorem isEmbedding_toTup : IsEmbedding toTup := ⟨⟨rfl⟩, toTup_injective⟩

theorem continuous_toTup : Continuous toTup := continuous_induced_dom

instance : MetrizableSpace SMor := isEmbedding_toTup.metrizableSpace

theorem cont_m : Continuous SMor.m := continuous_fst.comp (continuous_fst.comp continuous_toTup)
theorem cont_n : Continuous SMor.n :=
  continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_toTup))
theorem cont_M : Continuous SMor.M :=
  continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_toTup)))
theorem cont_N : Continuous SMor.N :=
  continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_toTup)))
theorem cont_α : Continuous SMor.α := continuous_fst.comp (continuous_snd.comp continuous_toTup)
theorem cont_β : Continuous SMor.β := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_toTup))
theorem cont_φ : Continuous SMor.φ := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_toTup))

/-! ### Continuity of the matrix operations in families -/

section Fam

variable {X : Type} [TopologicalSpace X]

theorem eventually_eq_of_continuous_nat {N : X → ℕ} (hN : Continuous N) (x : X) : ∀ᶠ y in 𝓝 x, N y = N x :=
  hN.continuousAt.preimage_mem_nhds ((isOpen_discrete {N x}).mem_nhds rfl)

theorem continuous_entry {A : X → ℕ → ℕ → ℂ} (hA : Continuous A) (k l : ℕ) : Continuous fun x => A x k l :=
  (continuous_apply l).comp ((continuous_apply k).comp hA)

theorem continuous_mmV_fam {N : X → ℕ} {A B : X → ℕ → ℕ → ℂ} (hN : Continuous N) (hA : Continuous A)
    (hB : Continuous B) : Continuous fun x => mmV (N x) (A x) (B x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hc : Continuous fun y => mmV (N x) (A y) (B y) := by
    refine continuous_pi fun k => continuous_pi fun l => ?_
    simp only [mmV]
    exact continuous_finsetSum _ fun p _ => (continuous_entry hA k p).mul (continuous_entry hB p l)
  exact hc.continuousAt.congr ((eventually_eq_of_continuous_nat hN x).mono fun y hy => by dsimp only; rw [hy])

theorem continuous_blk2_fam {r c : X → ℕ} {A B : X → ℕ → ℕ → ℂ} (hr : Continuous r) (hc : Continuous c)
    (hA : Continuous A) (hB : Continuous B) : Continuous fun x => blk2 (r x) (c x) (A x) (B x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hc' : Continuous fun y => blk2 (r x) (c x) (A y) (B y) := by
    refine continuous_pi fun k => continuous_pi fun l => ?_
    simp only [blk2]
    split_ifs
    · exact continuous_entry hA k l
    · exact continuous_const
    · exact continuous_const
    · exact continuous_entry hB _ _
  exact hc'.continuousAt.congr (((eventually_eq_of_continuous_nat hr x).and
    (eventually_eq_of_continuous_nat hc x)).mono fun y hy => by dsimp only; rw [hy.1, hy.2])

theorem continuous_ctV_fam {A : X → ℕ → ℕ → ℂ} (hA : Continuous A) : Continuous fun x => ctV (A x) :=
  continuous_pi fun k => continuous_pi fun l => continuous_star.comp (continuous_entry hA l k)

/-- A family of arrows is continuous when its coordinates are. -/
theorem continuous_smor_fam {F : X → SMor} (hF : Continuous fun x => toTup (F x)) : Continuous F :=
  continuous_induced_rng.2 hF

end Fam

/-! ### Continuity of composition and tensor -/

theorem continuous_sComp :
    Continuous fun p : {p : SMor × SMor // (p.1.M, p.1.N) = (p.2.m, p.2.n)} => sComp p.1.1 p.1.2 p.2 := by
  have h1 : Continuous fun p : {p : SMor × SMor // (p.1.M, p.1.N) = (p.2.m, p.2.n)} => p.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun p : {p : SMor × SMor // (p.1.M, p.1.N) = (p.2.m, p.2.n)} => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  refine continuous_smor_fam ?_
  refine ((cont_m.comp h1).prodMk ((cont_n.comp h1).prodMk ((cont_M.comp h2).prodMk (cont_N.comp h2)))).prodMk
    ((continuous_mmV_fam (cont_m.comp h2) (cont_α.comp h2) (cont_α.comp h1)).prodMk
      ((continuous_mmV_fam (cont_n.comp h2) (cont_β.comp h2) (cont_β.comp h1)).prodMk ?_))
  exact (continuous_mmV_fam (cont_n.comp h2)
    (continuous_mmV_fam (cont_m.comp h2) (cont_α.comp h2) (cont_φ.comp h1))
    (continuous_ctV_fam (cont_β.comp h2))).add (cont_φ.comp h2)

theorem continuous_sTen : Continuous fun p : SMor × SMor => sTen p.1 p.2 := by
  refine continuous_smor_fam ?_
  refine (((cont_m.comp continuous_fst).add (cont_m.comp continuous_snd)).prodMk
    (((cont_n.comp continuous_fst).add (cont_n.comp continuous_snd)).prodMk
      (((cont_M.comp continuous_fst).add (cont_M.comp continuous_snd)).prodMk
        ((cont_N.comp continuous_fst).add (cont_N.comp continuous_snd))))).prodMk
    ((continuous_blk2_fam (cont_M.comp continuous_fst) (cont_m.comp continuous_fst)
        (cont_α.comp continuous_fst) (cont_α.comp continuous_snd)).prodMk
      ((continuous_blk2_fam (cont_N.comp continuous_fst) (cont_n.comp continuous_fst)
        (cont_β.comp continuous_fst) (cont_β.comp continuous_snd)).prodMk
       (continuous_blk2_fam (cont_M.comp continuous_fst) (cont_N.comp continuous_fst)
        (cont_φ.comp continuous_fst) (cont_φ.comp continuous_snd))))

/-! ### The continuous permutative category and its Γ-space -/

/-- **The localization `S⁻¹𝒰` as a continuous permutative category.** -/
def sContPermCat : ContPermCat.{0} where
  toPermCat := sPermCat
  topOb := inferInstanceAs (TopologicalSpace (ℕ × ℕ))
  topMor := inferInstanceAs (TopologicalSpace SMor)
  cgOb := inferInstanceAs (UCompactlyGeneratedSpace.{0} (ℕ × ℕ))
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{0} SMor)
  whOb := isWeakHausdorff_of_t2 _
  whMor := isWeakHausdorff_of_t2 _
  continuous_src := cont_m.prodMk cont_n
  continuous_tgt := cont_M.prodMk cont_N
  continuous_ident := continuous_of_discreteTopology
  continuous_comp := continuous_le_dom (cg_le _) continuous_sComp
  continuous_tensorOb := continuous_le_dom (cg_le _) continuous_of_discreteTopology
  continuous_tensorMor := continuous_le_dom (cg_le _) continuous_sTen
  continuous_sym := continuous_le_dom (cg_le _) continuous_of_discreteTopology

/-- **The May Γ-space of the localization.** -/
abbrev sGamma : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{0} := GammaSpaceRigidSections.maySingGamma sContPermCat

/-- **The Γ-space of the localization is special.** -/
theorem sGamma_isSpecial : sGamma.IsSpecial := GammaSpaceRigidSections.maySingGamma_isSpecial sContPermCat

/-! ### The unit functor `𝒰 → S⁻¹𝒰` -/

theorem valU_star {i : ℕ} (u : U i) : valU (star u) = ctV (valU u) := by
  funext k l
  simp only [valU, mext, ctV]
  by_cases h : k < i ∧ l < i
  · rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩]
    rfl
  · rw [dite_eq_right h, dite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), star_zero]

theorem idV_zero_eq : idV 0 = 0 := funext fun k => funext fun l => idV_zero k l

theorem mmV_size_zero (A B : ℕ → ℕ → ℂ) : mmV 0 A B = 0 := by
  funext k l; simp [mmV]

/-- The image of a unitary label: `(u*, 0, 0) : (i, 0) → (i, 0)`. -/
def uMorS (u : UMor) : SMor where
  m := u.1
  n := 0
  M := u.1
  N := 0
  α := ctV (valU u.2)
  β := 0
  φ := 0
  hrank := by omega
  sα := RS_ctV (valU_supp u.2)
  sβ := RS_zero _ _
  sφ := RS_zero _ _
  e1 := by
    rw [ctV_ctV, ← valU_star, ← valU_mul, Unitary.mul_star_self, valU_one]
  e2 := by rw [mmV_size_zero, idV_zero_eq]
  e3 := by rw [mmV_size_zero, idV_zero_eq, ctV_zero, mmV_zero_right, add_zero]
  e4 := by rw [mmV_size_zero, zero_add, ctV_ctV, ← valU_star, ← valU_mul, Unitary.star_mul_self, valU_one]
  e5 := mmV_zero_right _ _
  e6 := mmV_zero_left _ _

theorem continuous_uMorS : Continuous uMorS := by
  refine continuous_sigma fun i => continuous_smor_fam ?_
  change Continuous fun u : U i => (((i, 0, i, 0) : ℕ × ℕ × ℕ × ℕ),
    (ctV (valU u), (0 : ℕ → ℕ → ℂ), (0 : ℕ → ℕ → ℂ)))
  refine continuous_const.prodMk ((continuous_ctV_fam ?_).prodMk continuous_const)
  refine continuous_pi fun k => continuous_pi fun l => ?_
  simp only [valU, mext]
  split_ifs with h
  · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  · exact continuous_const

theorem uMorS_ident (a : ℕ) : uMorS (mkU a 1) = sId (a, 0) :=
  SMor.ext rfl rfl rfl rfl (by
      change ctV (valU (1 : U a)) = idV a
      rw [valU_one, ctV_idV]) idV_zero_eq.symm rfl

theorem uMorS_comp (f g : UMor) (h : f.1 = g.1) :
    uMorS (compU f g h) = sComp (uMorS f) (uMorS g) (by rw [Prod.mk.injEq]; exact ⟨h, rfl⟩) :=
  SMor.ext rfl rfl h rfl (by
      change ctV (valU (compU f g h).2) = mmV g.1 (ctV (valU g.2)) (ctV (valU f.2))
      rw [valU_comp, ctV_mmV, mmV_congr_size h])
    (mmV_zero_left _ _).symm (by
      change (0 : ℕ → ℕ → ℂ) = mmV 0 (mmV g.1 (ctV (valU g.2)) 0) (ctV 0) + 0
      rw [mmV_size_zero, add_zero])

theorem uMorS_tensor (f g : UMor) : uMorS (tensorMorU f g) = sTen (uMorS f) (uMorS g) :=
  SMor.ext rfl rfl rfl rfl (by
      change ctV (valU (tensorMorU f g).2) = blk2 f.1 f.1 (ctV (valU f.2)) (ctV (valU g.2))
      rw [valU_tensorMor, blk_eq_blk2, ctV_blk2]) (blk2_zero 0 0).symm (blk2_zero _ _).symm

theorem uMorS_sym (a b : ℕ) : uMorS (symU a b) = sSym (a, 0) (b, 0) :=
  SMor.ext rfl rfl (Nat.add_comm _ _) rfl (by
      change ctV (valU (sigUU a b)) = sigV b a
      rw [valU_sigUU, ctV_sigV]) (by
      change (0 : ℕ → ℕ → ℂ) = sigV 0 0
      rw [sigV_zero_left, idV_zero_eq]) rfl

/-- **The unit functor** `𝒰 → S⁻¹𝒰`, `n ↦ (n, 0)`, a strict continuous permutative functor. -/
def unitF : ContPermFunctor uContPermCat sContPermCat where
  obMap n := (n, 0)
  morMap := uMorS
  continuous_obMap := (continuous_id.prodMk continuous_const : Continuous fun n : ℕ => (n, 0))
  continuous_morMap := continuous_uMorS
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := uMorS_ident a
  morMap_comp f g h := uMorS_comp f g h
  obMap_unit := rfl
  obMap_tensor _ _ := rfl
  morMap_tensor f g := uMorS_tensor f g
  morMap_sym a b := uMorS_sym a b

/-- **The strict unit** `KGeom ⟶ sGamma`, natural in every finite pointed map (every arity, permutation, fold
and substitution), by May functoriality. -/
abbrev unitΓ : KGeom ⟶ sGamma := GammaSpaceRigidSections.maySingGammaMap unitF

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
