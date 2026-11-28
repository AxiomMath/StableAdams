module

public import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.BorelUnitary
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusion
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Topology.Separation.Connected
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomologyInvariance
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.NormalizerComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general-linear Borel comparison

For every `n ≥ 0` the map of Borel (action) bars `B(N_n, CS n) ⟶ B(GL_n, CS n)`, induced by the
inclusion `N_n ⊂ GL_n` and the identity of the compactified `ℂ^n`, is a rational homology
isomorphism in every degree (`isIso_borelMapGL`).

The reduction to the compact case uses the polar deformations only as homotopy equivalences of
spaces: on each nerve level the maps `CS × (N_n^c)ᵖ → CS × N_nᵖ` and `CS × U(n)ᵖ → CS × GL_nᵖ`
are homotopy equivalences (`quasiIso_actMap_of_group_homotopyEquiv`); the polar retraction is never
used as a homomorphism.  In rank `0` all four groups are trivial.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification Matrix OnePoint ContinuousMap StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory

/-! ### Changing the group along a homotopy equivalence -/

section GroupChange

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {X : Type} [TopologicalSpace X] (α : ContRightAction X H) (β : ContRightAction X G)

/-- The level homotopy equivalence `X ×_k Hᵖ ≃ₕ X ×_k Gᵖ` induced by `e : H ≃ₕ G`. -/
def actGroupLevelHomotopyEquiv (e : HomotopyEquiv H G) (p : ℕ)
    [UCompactlyGeneratedSpace.{0} (X × (Fin p → H))]
    [UCompactlyGeneratedSpace.{0} (X × (Fin p → G))] :
    HomotopyEquiv (α.actionCat.internalNerve.obj (op ⦋p⦌)) (β.actionCat.internalNerve.obj (op ⦋p⦌)) :=
  ((α.levelHomeomorph p).trans (kspaceHomeomorph _)).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl X).prodCongr (ContinuousMap.HomotopyEquiv.piCongrRight fun _ => e)).trans
      ((β.levelHomeomorph p).trans (kspaceHomeomorph _)).symm.toHomotopyEquiv)

theorem actGroupLevelHomotopyEquiv_apply (φ : H →* G) (hφ : Continuous φ)
    (hfφ : ∀ x g, id (α.act x g) = β.act (id x) (φ g)) (e : HomotopyEquiv H G)
    (he : ∀ h, e h = φ h) (p : ℕ)
    [UCompactlyGeneratedSpace.{0} (X × (Fin p → H))]
    [UCompactlyGeneratedSpace.{0} (X × (Fin p → G))] :
    ⇑(actGroupLevelHomotopyEquiv α β e p).toFun =
      ⇑((actHomFunctor α β id continuous_id φ hφ hfφ).nerveMap.app (op ⦋p⦌)) := by
  funext F
  apply (β.levelHomeomorph p).injective
  change β.ofLevel (β.toLevel ((α.ofLevel F).1,
      (ContinuousMap.HomotopyEquiv.piCongrRight fun _ => e) (α.ofLevel F).2)) =
    β.ofLevel ((actHomFunctor α β id continuous_id φ hφ hfφ).levelMap p F)
  rw [β.ofLevel_toLevel]
  exact Prod.ext rfl (funext fun i => he _)

/-- **Homotopy invariance of action bars in the group.** If `φ : H →* G` is the forward map of a
homotopy equivalence of spaces and the identity of `X` is equivariant along `φ`, then
`B(H, X) ⟶ B(G, X)` is a rational homology isomorphism.  (`φ⁻¹`, or any homotopy inverse, need not
be a homomorphism.) -/
theorem quasiIso_actMap_of_group_homotopyEquiv (φ : H →* G) (hφ : Continuous φ)
    (hfφ : ∀ x g, id (α.act x g) = β.act (id x) (φ g)) (e : HomotopyEquiv H G)
    (he : ∀ h, e h = φ h)
    [∀ p, UCompactlyGeneratedSpace.{0} (X × (Fin p → H))]
    [∀ p, UCompactlyGeneratedSpace.{0} (X × (Fin p → G))] :
    QuasiIso (SSet.chainComplexMap (actMap α β id continuous_id φ hφ hfφ) ratCoeff) :=
  quasiIso_singNerveMap_of_level_homotopyEquiv' _ (fun p => actGroupLevelHomotopyEquiv α β e p)
    (fun p => actGroupLevelHomotopyEquiv_apply α β φ hφ hfφ e he p)

theorem isIso_homologyMap_actMap_of_group_homotopyEquiv (φ : H →* G) (hφ : Continuous φ)
    (hfφ : ∀ x g, id (α.act x g) = β.act (id x) (φ g)) (e : HomotopyEquiv H G)
    (he : ∀ h, e h = φ h)
    [∀ p, UCompactlyGeneratedSpace.{0} (X × (Fin p → H))]
    [∀ p, UCompactlyGeneratedSpace.{0} (X × (Fin p → G))] (N : ℕ) :
    IsIso (SSet.homologyMap (actMap α β id continuous_id φ hφ hfφ) ratCoeff N) := by
  have := quasiIso_actMap_of_group_homotopyEquiv α β φ hφ hfφ e he
  exact (quasiIsoAt_iff_isIso_homologyMap _ N).mp inferInstance

end GroupChange

/-! ### The general-linear actions -/

variable (n : ℕ)

/-- The action of `GL_n` on `CS n`, `x · a = a⁻¹ x`. -/
abbrev csGL : ContRightAction (CS (Fin n)) (MatrixUnits n) :=
  csAction (MonoidHom.id _) continuous_id

/-- The action of `N_n` on `CS n`. -/
abbrev csNGL : ContRightAction (CS (Fin n)) (monomial (Fin n)) :=
  csAction (monomial (Fin n)).subtype continuous_subtype_val

/-- **The general-linear Borel map** `B(N_n, CS n) ⟶ B(GL_n, CS n)`, induced by the inclusion. -/
abbrev borelMapGL : (csNGL n).actionCat.singNerve ⟶ (csGL n).actionCat.singNerve :=
  actMap (csNGL n) (csGL n) id continuous_id (monomial (Fin n)).subtype continuous_subtype_val
    (fun _ _ => rfl)

/-- `B(U(n), CS n) ⟶ B(GL_n, CS n)`. -/
abbrev borelUGL : (csU (Fin n)).actionCat.singNerve ⟶ (csGL n).actionCat.singNerve :=
  actMap (csU (Fin n)) (csGL n) id continuous_id (uLift (Fin n)).ρ continuous_uLift
    (fun _ _ => rfl)

/-- `B(N_n^c, CS n) ⟶ B(N_n, CS n)`. -/
abbrev borelNNGL : (csN (Fin n)).actionCat.singNerve ⟶ (csNGL n).actionCat.singNerve :=
  actMap (csN (Fin n)) (csNGL n) id continuous_id (monomialInclusionHom n)
    continuous_monomialInclusionHom (fun _ _ => rfl)

/-- The square of inclusion-induced Borel maps commutes strictly. -/
theorem borel_square : borelMapU (Fin n) ≫ borelUGL n = borelNNGL n ≫ borelMapGL n :=
  actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem isIso_borelUGL (N : ℕ) : IsIso (SSet.homologyMap (borelUGL n) ratCoeff N) := by
  obtain ⟨e, he⟩ := unitary_inclusion_homotopyEquiv n
  exact isIso_homologyMap_actMap_of_group_homotopyEquiv _ _ _ _ _ e he N

theorem isIso_borelNNGL (N : ℕ) : IsIso (SSet.homologyMap (borelNNGL n) ratCoeff N) := by
  obtain ⟨e, he⟩ := monomial_inclusion_homotopyEquiv n
  exact isIso_homologyMap_actMap_of_group_homotopyEquiv _ _ _ _ _ e
    (fun x => Subtype.ext (he x)) N

/-- A subgroup equal to `⊤` is homeomorphic to the group by the inclusion. -/
def topSubgroupHomeomorph {G : Type} [Group G] [TopologicalSpace G] (S : Subgroup G)
    (h : S = ⊤) : S ≃ₜ G where
  toFun := Subtype.val
  invFun g := ⟨g, h ▸ Subgroup.mem_top g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- **Rank `0`**: `N_0 = GL_0`, so the Borel map is a rational isomorphism. -/
theorem isIso_borelMapGL_zero (N : ℕ) : IsIso (SSet.homologyMap (borelMapGL 0) ratCoeff N) :=
  isIso_homologyMap_actMap_of_group_homotopyEquiv _ _ _ _ _
    (topSubgroupHomeomorph _ monomial_eq_top_of_subsingleton).toHomotopyEquiv (fun _ => rfl) N

/-- **The general-linear Borel comparison for the compactified standard representation**: for
every `n ≥ 0` and every degree `N`, the inclusion-induced map `B(N_n, CS n) ⟶ B(GL_n, CS n)` is an
isomorphism on rational homology. -/
theorem isIso_borelMapGL (N : ℕ) : IsIso (SSet.homologyMap (borelMapGL n) ratCoeff N) := by
  rcases n with _ | c
  · exact isIso_borelMapGL_zero N
  · have h1 := isIso_borelMapU (0 : Fin (c + 1)) c (Fintype.card_fin _) N
    have h2 := isIso_borelUGL (c + 1) N
    have h3 := isIso_borelNNGL (c + 1) N
    have e := congrArg (fun f => SSet.homologyMap f ratCoeff N) (borel_square (c + 1))
    simp only [SSet.homologyMap_comp] at e
    have : IsIso (SSet.homologyMap (borelNNGL (c + 1)) ratCoeff N ≫
        SSet.homologyMap (borelMapGL (c + 1)) ratCoeff N) := by
      rw [← e]; infer_instance
    exact IsIso.of_isIso_comp_left (SSet.homologyMap (borelNNGL (c + 1)) ratCoeff N) _

end StableAdams.ConnectiveComplexKTheory
