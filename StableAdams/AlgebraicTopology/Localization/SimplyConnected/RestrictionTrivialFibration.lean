module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.ExtensionCell
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.ExtensionStage
import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction `Map_*(L_S X, Z) → Map_*(X, Z)` is a trivial Serre fibration

Model: `Map_*(A, Z) = CompactTest.MapStar`
(the `k`-ification of the compact-test pointed mapping space), restriction along `η_X` is
`CompactTest.precompStar (η_X)`, "trivial Serre fibration" is the right lifting property against
every `∂I^m ⊆ I^m` (equivalently, by `Serre.hasRLPSet_cubeBoundary_iff`, a Serre fibration and a
cubical weak homotopy equivalence).

The ambient category of this model is that of `k`-spaces, and the comparison between continuous
families `I^m → Map_*(L_S X, Z)` and continuous maps `L_S X × I^m → Z` (the exponential law
`CompactTest.pointedFamilyEquiv` together with `X × I^m = X ×ₖ I^m`) uses that `X` is a `k`-space
(`IsGeneratedBy tests.{u} X.carrier`); then so is `L_S X` (`isGeneratedBy_LS`). Every Hausdorff
CW complex is one (`isGeneratedBy_of_cwComplex`).

* `hasRLPSet_precompStar_eta`, `isTrivialSerreFibration_precompStar_eta`;
* `ExtensionSpace f`, the fibre of the restriction over `f`, i.e. the space of extensions of `f`.
-/

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegree

noncomputable section

universe u x

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality

variable (S : Submonoid ℤ) {Z : Type x} [TopologicalSpace Z] (z₀ : Z) (X : PtSp.{u})

/-- A Hausdorff CW complex (structured on its whole space) is a `k`-space. -/
theorem isGeneratedBy_of_cwComplex (W : Type u) [TopologicalSpace W] [T2Space W]
    [Topology.CWComplex (Set.univ : Set W)] : IsGeneratedBy tests.{u} W :=
  have := CWHEP.isGeneratedBy_tests_cw (Set.univ : Set W)
  (Homeomorph.Set.univ W).isQuotientMap.isGeneratedBy

section Mapping

variable [IsGeneratedBy tests.{u} X.carrier]

/-- The family `L_S X × ∂I^m → Z` adjoint to `g : ∂I^m → Map_*(L_S X, Z)` (and similarly for any
`k`-space source): `(l, t) ↦ g(t)(l)`. -/
def famOf {A : Type u} [TopologicalSpace A] [IsGeneratedBy tests.{u} A] {a₀ : A}
    (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (g : C(T, MapStar.{u} a₀ z₀)) :
    C(A × T, Z) :=
  have := isGeneratedBy_prod_compact.{u} (B := A) T
  have := isGeneratedBy_tests_of_compact.{u} T
  ((pointedFamilyEquiv.{u} a₀ z₀).symm g).1.comp
    ⟨WithGeneratedByTopology.equiv.symm, continuous_symm_comp continuous_id⟩

theorem famOf_apply {A : Type u} [TopologicalSpace A] [IsGeneratedBy tests.{u} A] {a₀ : A}
    (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (g : C(T, MapStar.{u} a₀ z₀))
    (a : A) (t : T) : famOf.{u} z₀ T g (a, t) = (WithGeneratedByTopology.equiv (g t)).1 a := rfl

/-- **Disk-boundary lifting for restriction along `η_X`.** For `Z` `S`-local in higher degrees
and every `m ≥ 0`, `η_X^* : Map_*(L_S X, Z) → Map_*(X, Z)` has the right lifting property against
`∂I^m ⊆ I^m`. -/
theorem hasRLPSet_precompStar_eta (hZ : IsSLocalHigh S z₀) (m : ℕ) :
    HasRLPSet (cubeBoundary m) (precompStar.{u} (eta.{u} S X) (eta_base.{u} S X) z₀) := by
  have := isGeneratedBy_LS.{u} S X
  intro g h hgh
  let G := famOf.{u} z₀ (cubeBoundary m) g
  let H := famOf.{u} z₀ (Cube m) h
  have hH : ∀ t, H (X.base, t) = z₀ := fun t => (WithGeneratedByTopology.equiv (h t)).2
  have hGH : ∀ (x : X.carrier) (t : cubeBoundary m), H (x, t.1) = G (eta.{u} S X x, t) :=
    fun x t => congrArg (fun φ => (WithGeneratedByTopology.equiv φ).1 x) (hgh t)
  obtain ⟨F, hFη, hFb, hF0⟩ := exists_family_ext.{u} S z₀ hZ X m G H hH hGH
  let ℓ : C(Cube m, MapStar.{u} (lsBase.{u} S X) z₀) := pointedFamilyEquiv.{u} _ z₀
    ⟨F.comp ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩,
      fun t => hF0 t⟩
  refine ⟨ℓ, fun t => mapStar_ext fun l => hFb l t, ?_⟩
  ext t : 1
  exact mapStar_ext fun x => hFη x t

/-- **Restriction along `η_X` is a trivial Serre fibration** (Serre fibration and cubical weak
homotopy equivalence) `Map_*(L_S X, Z) → Map_*(X, Z)`, for `Z` `S`-local in higher degrees. -/
theorem isTrivialSerreFibration_precompStar_eta (hZ : IsSLocalHigh S z₀) :
    IsSerreFibration (precompStar.{u} (eta.{u} S X) (eta_base.{u} S X) z₀) ∧
      IsCubicalWeakEquivalence (precompStar.{u} (eta.{u} S X) (eta_base.{u} S X) z₀) :=
  (hasRLPSet_cubeBoundary_iff _).1 (hasRLPSet_precompStar_eta.{u} S z₀ X hZ)

/-- **The space of extensions** of a pointed map `f : X → Z` (a point of `Map_*(X, Z)`) along
`η_X`: the fibre of restriction over `f`, with the subspace topology of `Map_*(L_S X, Z)`. -/
abbrev ExtensionSpace (f : MapStar.{u} X.base z₀) : Type _ :=
  {g : MapStar.{u} (lsBase.{u} S X) z₀ //
    precompStar.{u} (eta.{u} S X) (eta_base.{u} S X) z₀ g = f}

end Mapping

end StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality
