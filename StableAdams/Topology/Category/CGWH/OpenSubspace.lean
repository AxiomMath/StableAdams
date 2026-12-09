module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.SetTheory.ZFC.PSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compact generation of open subspaces, and HEP for clopen inclusions

* `uCG_of_isOpen`: an open subspace of a (`u`-)compactly generated space is compactly generated
  (test maps from compact Hausdorff spaces are localized by compact neighbourhoods);
* `uCG_of_openCover`: a space covered by open compactly generated subspaces is compactly
  generated;
* `hasHEP_incl_of_isClopen`: the inclusion of a clopen subset has the homotopy extension
  property.
-/

noncomputable section

universe u

open Set Topology
open scoped unitInterval

namespace StableAdams.EtaleHomotopyType

namespace CGOpen

variable {X : Type u} [TopologicalSpace X]

/-- **Open subspaces of compactly generated spaces are compactly generated.** -/
theorem uCG_of_isOpen [UCompactlyGeneratedSpace.{u} X] {U : Set X} (hU : IsOpen U) :
    UCompactlyGeneratedSpace.{u} U := by
  refine uCompactlyGeneratedSpace_of_isOpen fun s hs => ?_
  have hX : IsOpen (Subtype.val '' s : Set X) := by
    refine UCompactlyGeneratedSpace.isOpen fun S f => ?_
    refine isOpen_iff_mem_nhds.2 fun k hk => ?_
    obtain ⟨x, hxs, hxk⟩ := hk
    have hkU : k ∈ f ⁻¹' U := by
      change f k ∈ U
      rw [← hxk]
      exact x.2
    obtain ⟨N, hN, hkN, hNU⟩ := exists_compact_subset (hU.preimage f.continuous) hkU
    have : CompactSpace N := isCompact_iff_compactSpace.1 hN
    let fN : C(CompHaus.of N, U) := ⟨fun y => ⟨f y.1, hNU y.2⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have ho := hs (CompHaus.of N) fN
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 ho
    have hk' : k ∈ O := by
      have : (⟨k, interior_subset hkN⟩ : N) ∈ fN ⁻¹' s := by
        change (⟨f k, _⟩ : U) ∈ s
        have : (⟨f k, hNU (interior_subset hkN)⟩ : U) = x := Subtype.ext hxk.symm
        rw [this]
        exact hxs
      rw [← hOe] at this
      exact this
    refine Filter.mem_of_superset ((hO.inter isOpen_interior).mem_nhds ⟨hk', hkN⟩) ?_
    rintro y ⟨hyO, hyN⟩
    have hy : (⟨y, interior_subset hyN⟩ : N) ∈ fN ⁻¹' s := by
      rw [← hOe]
      exact hyO
    exact ⟨_, hy, rfl⟩
  have : s = Subtype.val ⁻¹' (Subtype.val '' s : Set X) := by
    ext x
    simp
  rw [this]
  exact hX.preimage continuous_subtype_val

/-- **Compact generation is local for open covers.** -/
theorem uCG_of_openCover (𝒲 : Set (Set X)) (hopen : ∀ W ∈ 𝒲, IsOpen W) (hcov : ⋃₀ 𝒲 = univ)
    (hW : ∀ W ∈ 𝒲, UCompactlyGeneratedSpace.{u} W) : UCompactlyGeneratedSpace.{u} X := by
  refine uCompactlyGeneratedSpace_of_isOpen fun s hs => ?_
  have hs' : s = ⋃ W ∈ 𝒲, s ∩ W := by
    ext x
    constructor
    · intro hx
      have : x ∈ ⋃₀ 𝒲 := by rw [hcov]; trivial
      obtain ⟨W, hW, hxW⟩ := this
      exact mem_iUnion₂.2 ⟨W, hW, hx, hxW⟩
    · intro hx
      obtain ⟨W, -, hx, -⟩ := mem_iUnion₂.1 hx
      exact hx
  rw [hs']
  refine isOpen_biUnion fun W hW' => ?_
  have := hW W hW'
  have h1 : IsOpen (Subtype.val ⁻¹' s : Set W) := UCompactlyGeneratedSpace.isOpen fun S f =>
    hs S ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).comp f)
  have h2 := (hopen W hW').isOpenMap_subtype_val _ h1
  have e : (Subtype.val '' (Subtype.val ⁻¹' s : Set W) : Set X) = s ∩ W := by
    ext x
    simp [and_comm]
  rw [e] at h2
  exact h2

/-- **The inclusion of a clopen subset has the homotopy extension property.** -/
theorem hasHEP_incl_of_isClopen {D : Set X} (hD : IsClopen D) :
    StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} (StableAdams.ArithmeticFractureSquare.NDR.incl D) := by
  classical
  intro Z _ g H hH
  let G : X × I → Z := fun q => if h : q.1 ∈ D then H (⟨q.1, h⟩, q.2) else g q.1
  have hG : Continuous G := by
    have h1 : ContinuousOn G (Prod.fst ⁻¹' D) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : (Prod.fst ⁻¹' D).domRestrict G = fun q => H (⟨q.1.1, q.2⟩, q.1.2) := by
        funext q
        simp [G, show (q : X × I).1 ∈ D from q.2]
      rw [e]
      exact H.continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val))
    have h2 : ContinuousOn G (Prod.fst ⁻¹' Dᶜ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : (Prod.fst ⁻¹' Dᶜ).domRestrict G = fun q => g q.1.1 := by
        funext q
        simp [G, show q.1.1 ∉ D from q.2]
      rw [e]
      exact g.continuous.comp (continuous_fst.comp continuous_subtype_val)
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.1 ∈ D
    · exact h1.continuousAt ((hD.isOpen.preimage continuous_fst).mem_nhds hq)
    · exact h2.continuousAt ((hD.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hq)
  exact ⟨⟨G, hG⟩, fun b => by
      change (if h : b ∈ D then H (⟨b, h⟩, 0) else g b) = g b
      split_ifs with h
      · exact hH ⟨b, h⟩
      · rfl,
    fun a t => by
      change (if h : (a : X) ∈ D then H (⟨a, h⟩, t) else g a) = H (a, t)
      simp [a.2]⟩

end CGOpen

end StableAdams.EtaleHomotopyType
