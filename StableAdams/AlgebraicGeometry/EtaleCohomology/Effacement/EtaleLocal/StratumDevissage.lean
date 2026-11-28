/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.DegreeRecursion
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Devissage
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ExtensionByZero
import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The base dévissage of `EtKill` along `{δ = 0}`

* **`etKill_middle`**: `EtKill` of `S.X₁` and `S.X₃` in degree `n` gives `EtKill S.X₂ n` for a short exact `S` (kill
  the image in `S.X₃`, lift to `S.X₁` by exactness of the pulled-back sequence, kill the lift, compose towers).
* **`frameLocSys_etKill_of_stratum`**: for a `FrameLocSys` `R` on `{δ ≠ 0}`, `EtKill R (n + 1)` follows from
  `EtKill (i_* i^* R) (n + 1)`, through the open–closed sequence `0 ⟶ j_! j^* R ⟶ R ⟶ i_* i^* R ⟶ 0` and
  `jShriek_etKill`.
* `StratKill S G n`: classes with coefficients `G` on the preimages of a closed `S ⊆ ℂ^m` in étale neighbourhoods
  die on the preimage of `S` after a further étale step, with a prime over any given prime.
* **`etKill_push_of_stratKill`**: `StratKill S G n` gives `EtKill (i_* G) n`.
* **`frameLocSys_etKill_of_stratKill`**: hence `EtKill R (n + 1)` follows from `StratKill {δ = 0} (i^* R) (n + 1)`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- The two lifting steps of the middle-term dévissage, over arbitrary spaces. -/
private lemma exists_middle_lift {B X : TopCat.{0}} {S : ShortComplex (OSh B)} (hS : S.ShortExact) (e : X ⟶ B)
    {n : ℕ} (z : Ext.{0} (topFree X) ((oPull e).obj S.X₂) n) :
    ∃ z₃ : Ext.{0} (topFree X) ((oPull e).obj S.X₃) n, ∀ {Y : TopCat.{0}} (h₂ : Y ⟶ X), pullTop h₂ z₃ = 0 →
      ∃ b : Ext.{0} (topFree Y) ((oPull (h₂ ≫ e)).obj S.X₁) n, ∀ {W : TopCat.{0}} (h₃ : W ⟶ Y) (g : W ⟶ X),
        g = h₃ ≫ h₂ → pullTop h₃ b = 0 → pullTop g z = 0 := by
  have : (oPull e).Additive := FiniteAnalytic.additive_oPull _
  have : PreservesFiniteLimits (oPull e) := FiniteAnalytic.preservesFiniteLimits_oPull _
  have : PreservesFiniteColimits (oPull e) := FiniteAnalytic.preservesFiniteColimits_oPull _
  have hSP : (S.map (oPull e)).ShortExact := hS.map_of_exact _
  refine ⟨z.comp (Ext.mk₀ ((oPull e).map S.g)) (add_zero _), fun {Y} h₂ hk1 => ?_⟩
  have : (oPull h₂).Additive := FiniteAnalytic.additive_oPull _
  have : PreservesFiniteLimits (oPull h₂) := FiniteAnalytic.preservesFiniteLimits_oPull _
  have : PreservesFiniteColimits (oPull h₂) := FiniteAnalytic.preservesFiniteColimits_oPull _
  have hSP2 : ((S.map (oPull e)).map (oPull h₂)).ShortExact := hSP.map_of_exact _
  rw [pullTop_comp_mk₀] at hk1
  obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₂ _ hSP2 (pullTop h₂ z) hk1
  let ι₁ := ((pullCompIso h₂ e).app S.X₁).symm
  refine ⟨b.comp (Ext.mk₀ ι₁.hom) (add_zero n), fun {W} h₃ g hg hk2 => ?_⟩
  subst hg
  have hbz : pullTop h₃ b = 0 := by
    rw [pullTop_comp_mk₀] at hk2
    exact eq_zero_of_comp_mk₀_iso' ((oPull h₃).mapIso ι₁) _ hk2
  have hz : pullTop h₃ (pullTop h₂ z) = 0 := by
    rw [← hb, pullTop_comp_mk₀, hbz, Ext.zero_comp]
  exact (pullTop_comp_eq_zero_iff _ _ _).mp hz

/-- The middle-term dévissage along an abstract tower of étale steps: `sp` and `g` are the spaces and maps attached
to the algebras, `h₃` and `h₁` the killing of the outer terms. -/
private lemma exists_etale_kill_middle {B X : TopCat.{0}} {S : ShortComplex (OSh B)} (hS : S.ShortExact)
    (e : X ⟶ B) {n : ℕ} {R' : Type} [CommRing R']
    (sp : ∀ (R'' : Type) [CommRing R''] [Algebra R' R''], TopCat.{0})
    (g : ∀ (R'' : Type) [CommRing R''] [Algebra R' R''], sp R'' ⟶ X)
    (g₂ : ∀ (R'' : Type) [CommRing R''] [Algebra R' R''] (R''' : Type) [CommRing R'''] [Algebra R'' R'''],
      @sp R''' _ ((algebraMap R'' R''').comp (algebraMap R' R'')).toAlgebra ⟶ sp R'')
    (hg : ∀ (R'' : Type) [CommRing R''] [Algebra R' R''] (R''' : Type) [CommRing R'''] [Algebra R'' R'''],
      @g R''' _ ((algebraMap R'' R''').comp (algebraMap R' R'')).toAlgebra = g₂ R'' R''' ≫ g R'')
    (h₃ : ∀ (z₃ : Ext.{0} (topFree X) ((oPull e).obj S.X₃) n) (𝔮 : Ideal R') [𝔮.IsPrime],
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
        (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧ pullTop (g R'') z₃ = 0)
    (h₁ : ∀ (R'' : Type) [CommRing R''] [Algebra R' R''] [Algebra.Etale R' R'']
      (b : Ext.{0} (topFree (sp R'')) ((oPull (g R'' ≫ e)).obj S.X₁) n) (Q : Ideal R'') [Q.IsPrime],
      ∃ (R''' : Type) (_ : CommRing R''') (_ : Algebra R'' R''') (_ : Algebra.Etale R'' R''') (Q' : Ideal R''')
        (_ : Q'.IsPrime), Q'.comap (algebraMap R'' R''') = Q ∧ pullTop (g₂ R'' R''') b = 0)
    (z : Ext.{0} (topFree X) ((oPull e).obj S.X₂) n) (𝔮 : Ideal R') [𝔮.IsPrime] :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
      (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧ pullTop (g R'') z = 0 := by
  obtain ⟨z₃, hz₃⟩ := exists_middle_lift hS e z
  obtain ⟨R'', _, _, _, Q, _, hQc, hk1⟩ := h₃ z₃ 𝔮
  obtain ⟨b, hb⟩ := hz₃ (g R'') hk1
  obtain ⟨R''', _, _, _, Q', hQ', hQ'c, hk2⟩ := h₁ R'' b Q
  let _ : Algebra R' R''' := ((algebraMap R'' R''').comp (algebraMap R' R'')).toAlgebra
  have : IsScalarTower R' R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R''' := Algebra.Etale.comp R' R'' R'''
  refine ⟨R''', inferInstance, inferInstance, inferInstance, Q', hQ', ?_, hb _ _ (hg R'' R''') hk2⟩
  change Q'.comap ((algebraMap R'' R''').comp (algebraMap R' R'')) = 𝔮
  rw [← Ideal.comap_comap, hQ'c, hQc]

/-- **Two out of three for `EtKill`, middle term**: along a short exact sequence, `EtKill` of the outer terms in degree
`n` gives it for the middle term. -/
theorem etKill_middle {m : ℕ} {S : ShortComplex (OSh (TopCat.of (Fin m → ℂ)))} (hS : S.ShortExact) {n : ℕ}
    (h1 : EtKill S.X₁ n) (h3 : EtKill S.X₃ n) : EtKill S.X₂ n := by
  intro R' _ _ _
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine exists_etale_kill_middle hS (etPt (m := m) (R' := R'))
    (fun R'' _ _ =>
      letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      TopCat.of (AffPt R''))
    (fun R'' _ _ =>
      letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      ptHom (IsScalarTower.toAlgHom ℂ R' R''))
    (fun R'' _ _ R''' _ _ =>
      letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      letI : Algebra ℂ R''' := ((algebraMap R'' R''').comp (algebraMap ℂ R'')).toAlgebra
      haveI : IsScalarTower ℂ R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      ptHom (IsScalarTower.toAlgHom ℂ R'' R'''))
    (fun R'' _ _ R''' _ _ => by
      ext χ r
      rfl)
    ?_ ?_
  · apply h3 R'
  · apply etKill_comp h1 R'

/-- **The base dévissage**: for a `FrameLocSys` `R`, `EtKill R (n + 1)` follows from `EtKill (i_* i^* R) (n + 1)`
for the inclusion `i` of `{δ = 0}` (the `j_!` part is `jShriek_etKill`). -/
theorem frameLocSys_etKill_of_stratum {m : ℕ} (p : ℕ) [Fact p.Prime] (δ : MvPolynomial (Fin m) ℂ)
    (hIH : IHk p (m + 1)) (hδ : δ ≠ 0) (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) (n : ℕ)
    (hZ : EtKill ((oPush (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ)).obj
      ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ)).obj R)) (n + 1)) :
    EtKill R (n + 1) :=
  etKill_middle (S := closedOpenSeq (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R)
    (closedOpenSeq_shortExact _ (isFiniteClosed_zIncl_compl δ) Subtype.val_injective R)
    (jShriek_etKill p δ hIH hδ n R hR) hZ

/-- Étale-local killing on the preimages of a closed `S ⊆ ℂ^m` in étale neighbourhoods. -/
def StratKill {m : ℕ} (S : Set (Fin m → ℂ)) (G : OSh (TopCat.of S)) (n : ℕ) : Prop :=
  ∀ (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'],
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (y : Ext.{0} (topFree (TopCat.of ((etPt (m := m) (R' := R')) ⁻¹' S : Set (AffPt R'))))
        ((oPull (preMap S (etPt (m := m) (R' := R')))).obj G) n) (𝔮 : Ideal R') [𝔮.IsPrime],
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
        (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (preMap ((etPt (m := m) (R' := R')) ⁻¹' S) (ptHom (IsScalarTower.toAlgHom ℂ R' R''))) y = 0)

/-- The class on the preimage of `S` attached to a class of `i_* G`, with the transfer of killing. -/
private lemma exists_closedPre_kill {α : Type} [TopologicalSpace α] {Y : TopCat.{0}} {S : Set α} (hS : IsClosed S)
    (G : OSh (TopCat.of S)) (e : Y ⟶ TopCat.of α) {n : ℕ}
    (x : Ext.{0} (topFree Y) ((oPull e).obj ((oPush (zIncl (Bs := TopCat.of α) S)).obj G)) n) :
    ∃ y, ∀ {W : TopCat.{0}} (g : W ⟶ Y),
      pullTop (G := (oPull (preMap S e)).obj G) (n := n) (preMap (e ⁻¹' S) g) y = 0 → pullTop g x = 0 := by
  have hbc := isIso_bc_pre (X := TopCat.of α) e hS G
  let β : (oPull e).obj ((oPush (zIncl (Bs := TopCat.of α) S)).obj G) ≅
      (oPush (ConstructibleEffacement.preIncl S e)).obj ((oPull (preMap S e)).obj G) :=
    @asIso _ _ _ _ ((bc (pre_w (X := TopCat.of α) S e)).app G) hbc
  have hS' : IsClosed (e ⁻¹' S : Set Y) := hS.preimage e.hom.continuous
  refine ⟨anExtEquiv (zIncl (Bs := Y) (e ⁻¹' S))
    (isFiniteClosed_of_isClosedEmbedding hS'.isClosedEmbedding_subtypeVal) _ n
    (x.comp (Ext.mk₀ β.hom) (add_zero n)), fun {W} g hk => ?_⟩
  have hx' := closedPre_pullTop_eq_zero g hS' _ (x.comp (Ext.mk₀ β.hom) (add_zero n)) hk
  rw [pullTop_comp_mk₀] at hx'
  exact eq_zero_of_comp_mk₀_iso' ((oPull g).mapIso β) _ hx'

/-- `etKill_push_of_stratKill` along an abstract family of étale steps: `sp` and `g` are the spaces and maps
attached to the algebras, `h` the killing on the preimage of `S`. -/
private lemma exists_etale_kill_push {α : Type} [TopologicalSpace α] {Y : TopCat.{0}} {S : Set α} (hS : IsClosed S)
    (G : OSh (TopCat.of S)) (e : Y ⟶ TopCat.of α) {n : ℕ} {R' : Type} [CommRing R']
    (sp : ∀ (R'' : Type) [CommRing R''] [Algebra R' R''], TopCat.{0})
    (g : ∀ (R'' : Type) [CommRing R''] [Algebra R' R''], sp R'' ⟶ Y)
    (h : ∀ (y) (𝔮 : Ideal R') [𝔮.IsPrime], ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'')
      (_ : Algebra.Etale R' R'') (Q : Ideal R'') (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        pullTop (G := (oPull (preMap S e)).obj G) (n := n) (preMap (e ⁻¹' S) (g R'')) y = 0)
    (x : Ext.{0} (topFree Y) ((oPull e).obj ((oPush (zIncl (Bs := TopCat.of α) S)).obj G)) n) (𝔮 : Ideal R')
    [𝔮.IsPrime] :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
      (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧ pullTop (g R'') x = 0 := by
  obtain ⟨y, hy⟩ := exists_closedPre_kill hS G e x
  obtain ⟨R'', i1, i2, i3, Q, hQ, hQc, hk⟩ := h y 𝔮
  exact ⟨R'', i1, i2, i3, Q, hQ, hQc, hy _ hk⟩

/-- **`StratKill` gives `EtKill` of the closed pushforward** (base change along the preimage square, `isIso_bc_pre` and `closedPre_pullTop_eq_zero`). -/
theorem etKill_push_of_stratKill {m : ℕ} {S : Set (Fin m → ℂ)} (hS : IsClosed S) (G : OSh (TopCat.of S)) {n : ℕ}
    (h : StratKill S G n) : EtKill ((oPush (zIncl (Bs := TopCat.of (Fin m → ℂ)) S)).obj G) n := by
  intro R' _ _ _
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine exists_etale_kill_push (n := n) hS G (etPt (m := m) (R' := R'))
    (fun R'' _ _ =>
      letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      TopCat.of (AffPt R''))
    (fun R'' _ _ =>
      letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
      haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      ptHom (IsScalarTower.toAlgHom ℂ R' R''))
    ?_
  apply h R'

/-- **BaseKill reduced to the closed stratum**: for a `FrameLocSys` `R`, `EtKill R (n + 1)` follows from `StratKill` of
`i^* R` on `{δ = 0}`. -/
theorem frameLocSys_etKill_of_stratKill {m : ℕ} (p : ℕ) [Fact p.Prime] (δ : MvPolynomial (Fin m) ℂ)
    (hIH : IHk p (m + 1)) (hδ : δ ≠ 0) (R : OSh (TopCat.of (Fin m → ℂ))) (hR : FrameLocSys p δ R) (n : ℕ)
    (hZ : StratKill (complOpen δ : Set (Fin m → ℂ))ᶜ
      ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ)).obj R) (n + 1)) :
    EtKill R (n + 1) :=
  frameLocSys_etKill_of_stratum p δ hIH hδ R hR n
    (etKill_push_of_stratKill (complOpen δ).isOpen.isClosed_compl _ hZ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
