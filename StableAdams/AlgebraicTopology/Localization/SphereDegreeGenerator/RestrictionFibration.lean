module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.WellPointed

@[expose] public section

/-!
# Restriction along `i_{s,n}` is a Serre fibration

* `restrict_isKHurewicz'`: restriction along a closed pointed HEP inclusion is a Hurewicz
  fibration for `k`-space parameters, with the space `B` in an arbitrary universe `v` independent
  of the test universe `u` (and HEP tested in universe `v`).
* `IsKHurewicz.isSerreFibration`: cube tests are among the `k`-space parameters.
* `isSerreFibration_precompStar_i`: `i_{s,n}^* : Map_*(B_{s,n}, Z) → Map_*(S^n, Z)` is a Serre
  fibration, for every pointed `Z`.
-/

open Topology Set unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w x

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

open StableAdams.ArithmeticFractureSquare.Telescope (HasHEP)

section KSpace

variable {B : Type v} [TopologicalSpace B] {A : Set B} {Z : Type x} [TopologicalSpace Z]

/-- Restriction along a closed pointed HEP inclusion is a Hurewicz fibration in `k`-spaces, with
`B` in an arbitrary universe. -/
theorem restrict_isKHurewicz' (hA : IsClosed A) (hhep : HasHEP.{v} (incl A)) {b₀ : B}
    (hb₀ : b₀ ∈ A) (z₀ : Z) : IsKHurewicz.{u, w} (restrictStar.{u} A hb₀ z₀) := by
  classical
  intro T _ _ g H hH
  obtain ⟨R, hRmem, hR0, hRA⟩ := exists_retraction hhep
  let gf : B → T → Z := fun b t => (WithGeneratedByTopology.equiv (g t)).1 b
  let Hf : A → T → I → Z := fun a t s =>
    (WithGeneratedByTopology.equiv (H (WithGeneratedByTopology.equiv.symm (t, s)))).1 a
  have hH' : ∀ (a : A) t, Hf a t 0 = gf a t := fun a t => by
    have := congrArg (fun f => (WithGeneratedByTopology.equiv f).1 a) (hH t)
    exact this
  let G : C(kProd.{u} B T, Z) :=
    expEquiv.symm ((kifyMap.{u} ⟨Subtype.val, continuous_subtype_val⟩).comp g)
  let H' : C(kProd.{u} A (kProd.{u} T I), Z) :=
    expEquiv.symm ((kifyMap.{u} ⟨Subtype.val, continuous_subtype_val⟩).comp H)
  let Φ : T → B × I → Z := fun t p => if hp : p.1 ∈ A then Hf ⟨p.1, hp⟩ t p.2 else gf p.1 t
  let Lt : kProd.{u} B (kProd.{u} T I) → Z := fun q =>
    Φ (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv q).2).1
      (R ((WithGeneratedByTopology.equiv q).1,
        (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv q).2).2))
  have hLt : Continuous Lt := by
    refine continuous_of_kify fun K φ => ?_
    have hb : Continuous fun k => (φ k).1 := continuous_fst.comp φ.continuous
    have hts : Continuous fun k => WithGeneratedByTopology.equiv (φ k).2 :=
      WithGeneratedByTopology.continuous_equiv.comp (continuous_snd.comp φ.continuous)
    have ht := continuous_fst.comp hts
    have hs := continuous_snd.comp hts
    have hρ : Continuous fun k => R ((φ k).1, (WithGeneratedByTopology.equiv (φ k).2).2) :=
      R.continuous.comp (hb.prodMk hs)
    refine continuous_of_cylBase hA hρ (fun k => hRmem _)
      (G := fun k => gf (R ((φ k).1, (WithGeneratedByTopology.equiv (φ k).2).2)).1
        (WithGeneratedByTopology.equiv (φ k).2).1) ?_ ?_ ?_
    · exact G.continuous.comp (continuous_symm_comp ((continuous_fst.comp hρ).prodMk ht))
    · intro k hk
      change Φ (WithGeneratedByTopology.equiv (φ k).2).1
        (R ((φ k).1, (WithGeneratedByTopology.equiv (φ k).2).2)) = _
      simp only [Φ]
      split_ifs with hp
      · rw [hk]; exact hH' _ _
      · rfl
    · rw [continuousOn_iff_continuous_domRestrict]
      set S := {k | (R ((φ k).1, (WithGeneratedByTopology.equiv (φ k).2).2)).1 ∈ A}
      have hS : IsClosed S := hA.preimage (continuous_fst.comp hρ)
      have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
      have : IsGeneratedBy tests.{u} S := isGeneratedBy_of_locallyCompact S
      have hc : Continuous fun k : S =>
          H' (WithGeneratedByTopology.equiv.symm
            (⟨(R ((φ k).1, (WithGeneratedByTopology.equiv (φ k).2).2)).1, k.2⟩,
              WithGeneratedByTopology.equiv.symm ((WithGeneratedByTopology.equiv (φ k).2).1,
                (R ((φ k).1, (WithGeneratedByTopology.equiv (φ k).2).2)).2))) := by
        refine H'.continuous.comp (continuous_symm_comp (Continuous.prodMk ?_
          (continuous_symm_comp ((ht.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp hρ).comp continuous_subtype_val)))))
        exact ((continuous_fst.comp hρ).comp continuous_subtype_val).subtype_mk _
      refine hc.congr fun k => ?_
      change _ = Φ (WithGeneratedByTopology.equiv (φ k).2).1
        (R ((φ k).1, (WithGeneratedByTopology.equiv (φ k).2).2))
      simp only [Φ]
      split_ifs with hp
      · rfl
      · exact absurd k.2 hp
  have hpt : ∀ q, (⟨Lt, hLt⟩ : C(kProd.{u} B (kProd.{u} T I), Z))
      (WithGeneratedByTopology.equiv.symm (b₀, q)) = z₀ := fun q => by
    change Φ _ (R (b₀, _)) = z₀
    rw [hRA b₀ hb₀]
    simp only [Φ, dite_eq_left hb₀]
    exact (WithGeneratedByTopology.equiv (H _)).2
  refine ⟨pointedFamilyEquiv b₀ z₀ ⟨⟨Lt, hLt⟩, hpt⟩, fun t => ?_, fun q => ?_⟩
  · apply WithGeneratedByTopology.equiv.injective
    apply Subtype.ext
    apply ContinuousMapGeneratedBy.ext
    funext b
    change Φ t (R (b, 0)) = gf b t
    rw [hR0 b]
    simp only [Φ]
    split_ifs with hp
    · exact hH' ⟨b, hp⟩ t
    · rfl
  · apply WithGeneratedByTopology.equiv.injective
    apply Subtype.ext
    apply ContinuousMapGeneratedBy.ext
    funext a
    change Φ _ (R (a.1, _)) = _
    rw [hRA a.1 a.2]
    simp only [Φ, dite_eq_left a.2]
    rfl

end KSpace

/-! ### From `k`-Hurewicz to Serre -/

section Serre

variable {E : Type v} {E' : Type w} [TopologicalSpace E] [TopologicalSpace E']

/-- A `k`-Hurewicz fibration (tested on `k`-spaces in universe `0`) is a Serre fibration. -/
theorem IsKHurewicz.isSerreFibration {p : C(E, E')} (hp : IsKHurewicz.{u, 0} p) :
    IsSerreFibration p := by
  intro m g H hH
  have : IsGeneratedBy tests.{u} (Cube m) := isGeneratedBy_tests_of_compact.{u} (Cube m)
  let H' : C(kProd.{u} (Cube m) I, E') :=
    H.comp ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩
  obtain ⟨L, hL0, hL⟩ := hp (Cube m) g H' hH
  let e : C(Cube m × I, kProd.{u} (Cube m) I) := toKifyMap.{u} (ContinuousMap.id _)
  refine ⟨L.comp e, fun y => hL0 y, ?_⟩
  ext q
  exact hL (e q)

/-- Serre fibrations are stable under postcomposition with a homeomorphism. -/
theorem IsSerreFibration.homeomorph_comp {E'' : Type x} [TopologicalSpace E''] {p : C(E, E')}
    (hp : IsSerreFibration p) (h : E' ≃ₜ E'') : IsSerreFibration ((h : C(E', E'')).comp p) := by
  intro m g H hH
  obtain ⟨L, hL0, hL⟩ := hp m g ((h.symm : C(E'', E')).comp H) fun y => by
    simp [hH y]
  refine ⟨L, hL0, ?_⟩
  ext q
  have := congrArg (fun f : C(Cube m × I, E') => h (f q)) hL
  simpa using this

end Serre

/-! ### Precomposition along homeomorphisms -/

section Precomp

variable {A : Type v} {A' : Type w} [TopologicalSpace A] [TopologicalSpace A'] {Z : Type x}
  [TopologicalSpace Z]

theorem precompStar_comp {A'' : Type*} [TopologicalSpace A''] {a₀ : A} {a₀' : A'} {a₀'' : A''}
    (f : C(A, A')) (hf : f a₀ = a₀') (g : C(A', A'')) (hg : g a₀' = a₀'') (z₀ : Z) :
    (precompStar.{u} f hf z₀).comp (precompStar.{u} g hg z₀) =
      precompStar.{u} (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) z₀ := by
  ext φ : 1
  exact mapStar_ext fun a => rfl

/-- Precomposition with a pointed homeomorphism is a homeomorphism of pointed mapping spaces. -/
def precompStarHomeomorph (e : A ≃ₜ A') (a₀ : A) (z₀ : Z) :
    MapStar.{u} (e a₀) z₀ ≃ₜ MapStar.{u} a₀ z₀ where
  toFun := precompStar.{u} (e : C(A, A')) rfl z₀
  invFun := precompStar.{u} (e.symm : C(A', A)) (e.symm_apply_apply a₀) z₀
  left_inv φ := mapStar_ext fun a => by
    change (WithGeneratedByTopology.equiv φ).1 (e (e.symm a)) = _
    rw [e.apply_symm_apply]
  right_inv φ := mapStar_ext fun a => by
    change (WithGeneratedByTopology.equiv φ).1 (e.symm (e a)) = _
    rw [e.symm_apply_apply]
  continuous_toFun := (precompStar.{u} (e : C(A, A')) rfl z₀).continuous
  continuous_invFun := (precompStar.{u} (e.symm : C(A', A)) (e.symm_apply_apply a₀) z₀).continuous

end Precomp

/-! ### `i_{s,n}^*` is a Serre fibration -/

section Cylinder

variable (s : ℤ) (n : ℕ) [NeZero n] {Z : Type x} [TopologicalSpace Z] (z₀ : Z)

/-- **Restriction along `i_{s,n}` is a Serre fibration**: for every pointed space `Z`,
`i_{s,n}^* : Map_*(B_{s,n}, Z) → Map_*(S^n, Z)` is a Serre fibration. -/
theorem isSerreFibration_precompStar_i :
    IsSerreFibration (precompStar.{u} (SphereDegree.i s n) (SphereDegree.i_base s n) z₀) := by
  set i := SphereDegree.i s n
  have hce := isClosedEmbedding_i s n
  have hR : IsClosed (range i) := hce.isClosed_range
  have hhep : HasHEP.{0} (incl (range i)) :=
    CWHEP.hasHEP_incl_range i (hasHEP_i s n)
  let e : CubeSphere n ≃ₜ range i := hce.toIsEmbedding.toHomeomorph
  have hb : i (sphereBase n) ∈ range i := ⟨_, rfl⟩
  have hk : IsKHurewicz.{u, 0} (restrictStar.{u} (range i) hb z₀) :=
    restrict_isKHurewicz' hR hhep hb z₀
  have hfib := IsKHurewicz.isSerreFibration hk
  have h2 := IsSerreFibration.homeomorph_comp hfib (precompStarHomeomorph.{u} e (sphereBase n) z₀)
  have heq : precompStar.{u} (SphereDegree.i s n) (SphereDegree.i_base s n) z₀ =
      (precompStar.{u} (e : C(CubeSphere n, range i)) (a₀ := sphereBase n) (b₀ := ⟨_, hb⟩) rfl
        z₀).comp (restrictStar.{u} (range i) hb z₀) := by
    ext φ : 1
    exact mapStar_ext fun a => rfl
  rw [heq]
  exact h2

end Cylinder

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
