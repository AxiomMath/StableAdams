module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Order.CompletePartialOrder
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigidity of separated etale maps and open connected components
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace StableAdams.AlgebraicPermutativeCategories


theorem separated_etale_pointed_rigidity {X U V : Scheme.{u}} (p : V ⟶ X) [IsSeparated p]
    [Etale p] [PreconnectedSpace U] (a b : U ⟶ V) (hab : a ≫ p = b ≫ p)
    (P : Scheme.{u}) [Nonempty P] (s : P ⟶ U) (hs : s ≫ a = s ≫ b) : a = b := by
  let t : U ⟶ pullback p p := pullback.lift a b hab
  let Δ := pullback.diagonal p
  have hst : s ≫ t = s ≫ a ≫ Δ := by
    apply pullback.hom_ext
    · simp only [t, Δ, Category.assoc, pullback.lift_fst, pullback.diagonal_fst, Category.comp_id]
    · simp only [t, Δ, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id,
        hs]
  have hclopen : IsClopen (t ⁻¹' Set.range Δ) :=
    ⟨Δ.isClosedEmbedding.isClosed_range.preimage t.continuous,
      Δ.isOpenEmbedding.isOpen_range.preimage t.continuous⟩
  have hne : (t ⁻¹' Set.range Δ).Nonempty := by
    obtain ⟨q⟩ := ‹Nonempty P›
    refine ⟨s q, a (s q), ?_⟩
    have := congrArg (fun m : P ⟶ pullback p p => m q) hst
    simpa [Scheme.Hom.comp_apply] using this.symm
  have huniv := hclopen.eq_univ hne
  have hrange : Set.range t ⊆ Set.range Δ := by
    rintro _ ⟨y, rfl⟩
    have : y ∈ t ⁻¹' Set.range Δ := huniv ▸ Set.mem_univ y
    exact this
  let g := IsOpenImmersion.lift Δ t hrange
  have hg : g ≫ Δ = t := IsOpenImmersion.lift_fac _ _ _
  have ha : a = g := by
    have := congrArg (· ≫ pullback.fst p p) hg
    simp only [Category.assoc, Δ, pullback.diagonal_fst, Category.comp_id] at this
    rw [this]; exact (pullback.lift_fst _ _ _).symm
  have hb : b = g := by
    have := congrArg (· ≫ pullback.snd p p) hg
    simp only [Category.assoc, Δ, pullback.diagonal_snd, Category.comp_id] at this
    rw [this]; exact (pullback.lift_snd _ _ _).symm
  rw [ha, hb]

/-- Connected components of a Noetherian space are open. -/
theorem isOpen_connectedComponent_of_noetherianSpace {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (x : α) : IsOpen (connectedComponent x) := by
  obtain ⟨S, hSf, hScl, hSirr, hS⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible (α := α) isClosed_univ
  have hcompl : (connectedComponent x)ᶜ = ⋃₀ {t ∈ S | Disjoint t (connectedComponent x)} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
    constructor
    · intro hy
      have : y ∈ ⋃₀ S := hS ▸ Set.mem_univ y
      obtain ⟨t, htS, hyt⟩ := this
      refine ⟨t, ⟨htS, ?_⟩, hyt⟩
      rw [Set.disjoint_left]
      intro z hzt hzC
      apply hy
      have hsub : t ⊆ connectedComponent z :=
        (hSirr t htS).isConnected.isPreconnected.subset_connectedComponent hzt
      rw [connectedComponent_eq hzC]
      exact hsub hyt
    · rintro ⟨t, ⟨-, hdisj⟩, hyt⟩ hyC
      exact Set.disjoint_left.mp hdisj hyt hyC
  rw [← isClosed_compl_iff, hcompl]
  exact (hSf.subset (Set.sep_subset _ _)).isClosed_sUnion fun t ht => hScl t ht.1


theorem locally_noetherian_components_open :
    (∀ (T : Type u) [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T] (x : T),
      IsOpen (connectedComponent x)) ∧
    ∀ (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X),
      ∃ hC : IsOpen (connectedComponent x),
        ConnectedSpace ((⟨connectedComponent x, hC⟩ : X.Opens) : Scheme.{u}) := by
  refine ⟨fun T _ _ x => isOpen_connectedComponent_of_noetherianSpace x, fun X _ x => ?_⟩
  have hopen : IsOpen (connectedComponent x) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨_, ⟨O, hO, rfl⟩, hyO, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    have : IsNoetherianRing Γ(X, O) := IsLocallyNoetherian.component_noetherian ⟨O, hO⟩
    have : TopologicalSpace.NoetherianSpace (O : Set X) := noetherianSpace_of_isAffineOpen O hO
    let y' : (O : Set X) := ⟨y, hyO⟩
    have hD := isOpen_connectedComponent_of_noetherianSpace y'
    refine ⟨Subtype.val '' connectedComponent y', ?_, ?_, ⟨y', mem_connectedComponent, rfl⟩⟩
    · rw [connectedComponent_eq hy]
      exact (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
        ).isPreconnected.subset_connectedComponent ⟨y', mem_connectedComponent, rfl⟩
    · exact O.2.isOpenMap_subtype_val _ hD
  refine ⟨hopen, ?_⟩
  have : ConnectedSpace (connectedComponent x) :=
    Subtype.connectedSpace isConnected_connectedComponent
  exact this

end StableAdams.AlgebraicPermutativeCategories
