module

public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Locally noetherian schemes are locally connected

* `isOpen_connectedComponent_of_noetherianSpace`: in a noetherian space, connected components
  are open. The complement of a component is the union of the finitely many irreducible
  components disjoint from it.
* `locallyConnectedSpace_of_noetherianSpace`: noetherian spaces are locally connected;
* **`locallyConnectedSpace_of_isLocallyNoetherian`**: locally noetherian schemes are locally
  connected (instance).
-/

universe u

open TopologicalSpace AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

/-- **Connected components of a noetherian space are open.** -/
theorem isOpen_connectedComponent_of_noetherianSpace {β : Type*} [TopologicalSpace β]
    [NoetherianSpace β] (y : β) : IsOpen (connectedComponent y) := by
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := β)
  have hcompl : (connectedComponent y)ᶜ =
      ⋃ Z ∈ {Z ∈ irreducibleComponents β | Disjoint Z (connectedComponent y)}, Z := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hz
      refine ⟨irreducibleComponent z, ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩,
        mem_irreducibleComponent⟩
      have hsub : irreducibleComponent z ⊆ connectedComponent z :=
        (isIrreducible_irreducibleComponent (x := z)).2.isPreconnected.subset_connectedComponent
          mem_irreducibleComponent
      refine Set.disjoint_left.2 fun w hw hwy => hz ?_
      rw [connectedComponent_eq hwy, ← connectedComponent_eq (hsub hw)]
      exact mem_connectedComponent
    · rintro ⟨Z, ⟨-, hZ⟩, hzZ⟩ hzy
      exact Set.disjoint_left.1 hZ hzZ hzy
  rw [← isClosed_compl_iff, hcompl]
  exact Set.Finite.isClosed_biUnion (hfin.subset fun Z hZ => hZ.1) fun Z hZ =>
    isClosed_of_mem_irreducibleComponents Z hZ.1

/-- **Noetherian spaces are locally connected.** -/
theorem locallyConnectedSpace_of_noetherianSpace (β : Type*) [TopologicalSpace β]
    [NoetherianSpace β] : LocallyConnectedSpace β := by
  rw [locallyConnectedSpace_iff_connectedComponentIn_open]
  intro F hF x hx
  rw [connectedComponentIn_eq_image hx]
  exact hF.isOpenMap_subtype_val _ (isOpen_connectedComponent_of_noetherianSpace _)

/-- **Locally noetherian schemes are locally connected.** -/
instance locallyConnectedSpace_of_isLocallyNoetherian (X : Scheme.{u}) [IsLocallyNoetherian X] :
    LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  obtain ⟨W, hW, hxW⟩ : ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
    exact ⟨V, hV, hxV⟩
  have : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : NoetherianSpace W := noetherianSpace_of_isAffineOpen W hW
  have hU' : (Subtype.val ⁻¹' U : Set W) ∈ nhds (⟨x, hxW⟩ : W) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hVU, hVo, hxV, hVc⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      (locallyConnectedSpace_of_noetherianSpace W)) _ _ hU'
  refine ⟨Subtype.val '' V, ?_, W.isOpen.isOpenMap_subtype_val _ hVo, ⟨_, hxV, rfl⟩,
    hVc.image _ continuous_subtype_val.continuousOn⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hVU hv

end SheafCech

end StableAdams.EtaleHomotopyType
