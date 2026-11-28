/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.TensorBaseChange
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.DirectImage.BaseChangeExt
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
import StableAdams.Topology.Sheaves.Cohomology.PullbackComp
import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.IdempotentPiece
import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
import StableAdams.RingTheory.Henselian.StrictHenselization.NeighbourhoodRefinement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale-local killing descends along finite maps

* `EtKillAt A F n`: every degree-`n` class of the pullback of `F` to an étale `A`-algebra `R'` dies along a further
  étale `R' → R''` with a prime over any given prime of `R'`.
* `stage_kill_of_etKillAt`: for `B` finite over `A`, `F` on `AffPt B` with `EtKillAt A (π_* F) n`, and `N` étale over
  `A`, every class on `AffPt(N ⊗_A B)` with coefficients pulled back from `F` dies along `N ⊗_A B → N'' ⊗_N (N ⊗_A B)`
  for an étale `N → N''` with a prime over any given prime of `N`. The class is transported to `AffPt N` by FA-A4
  `anExtEquiv` and the invertible tensor-square base change (`isIso_bc_tensorSq`), killed there, and the kill is
  transported back (`pullTop_anExtEquiv_eq_zero_of_bc`).
* `etale_tensor_idemPiece`: the idempotent pieces `(N ⊗_A B) ⧸ (1 - ε)` are étale over `B`.
* `exists_prime_tensor_left`: a prime of `A' ⊗_R A''` lying over a given prime of `A'`.
* **`etKillAt_of_finite`**: for a finitely generated `ℂ`-algebra `A` and a finite `A`-algebra `B`,
  `EtKillAt A (π_* F) n` implies `EtKillAt B F n` for every abelian sheaf `F` on `AffPt B` and every degree. For an
  étale `B → C` and a prime `𝔮` of `C`, `exists_stage_refinement` gives a pointed étale neighbourhood `N` of
  the geometric point of `𝔮` and a clopen piece `(N ⊗_A B) ⧸ (1 - ε)` receiving `C`. The class is extended from the
  piece (`exists_ext_idemPiece`), killed by the stage transfer, and the étale `C`-algebra is
  `((N ⊗_A B) ⧸ (1 - ε)) ⊗_N N''`.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories AlgebraicGeometry
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

attribute [local irreducible] CategoryTheory.Abelian.Ext.instAddCommGroup

/-- **Étale-local killing on a complex affine base.** Every degree-`n` class of the pullback of `F` to an étale
`A`-algebra `R'` dies along a further étale `R' → R''` with a prime over any given prime of `R'`. -/
def EtKillAt (A : Type) [CommRing A] [Algebra ℂ A] (F : OSh (TopCat.of (AffPt A))) (n : ℕ) : Prop :=
  ∀ (R' : Type) [CommRing R'] [Algebra ℂ R'] [Algebra A R'] [IsScalarTower ℂ A R'] [Algebra.Etale A R']
    (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (ptHom (IsScalarTower.toAlgHom ℂ A R'))).obj F) n)
    (𝔮 : Ideal R') [𝔮.IsPrime],
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra ℂ R'') (_ : Algebra R' R'') (_ : IsScalarTower ℂ R' R'')
      (_ : Algebra.Etale R' R'') (Q : Ideal R'') (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
      pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [Algebra.FiniteType ℂ A] [Module.Finite A B]

/-- Transport of a class through `anExtEquiv` and an invertible comparison map, with the transfer of killing. -/
private lemma exists_transport_kill {X Y : TopCat.{0}} {f : X ⟶ Y} (hf : IsFiniteClosed f) (H : OSh X) {n : ℕ}
    (x : Ext.{0} (topFree X) H n) {K : OSh Y} (β : K ⟶ (oPush f).obj H) [IsIso β] :
    ∃ y : Ext.{0} (topFree Y) K n, ∀ {X' Y' : TopCat.{0}} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X},
      f' ≫ g = g' ≫ f → IsFiniteClosed f' → pullTop g y = 0 → pullTop g' x = 0 := by
  refine ⟨((anExtEquiv f hf H n).symm x).comp (Ext.mk₀ (inv β)) (add_zero n), fun {X' Y' g f' g'} w hf' hk => ?_⟩
  have e : (anExtEquiv f hf H n).symm x =
      (((anExtEquiv f hf H n).symm x).comp (Ext.mk₀ (inv β)) (add_zero n)).comp (Ext.mk₀ β) (add_zero n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.comp_mk₀_id]
  have hk' : pullTop g ((anExtEquiv f hf H n).symm x) = 0 := by
    rw [e, pullTop_comp_mk₀, hk, Ext.zero_comp]
  have h := pullTop_anExtEquiv_eq_zero_of_bc w hf hf' H _ hk'
  rwa [AddEquiv.apply_symm_apply] at h

/-- **Stage transfer through a finite map.** -/
theorem stage_kill_of_etKillAt (F : OSh (TopCat.of (AffPt B))) {n : ℕ}
    (hF : EtKillAt A ((oPush (ptHom (IsScalarTower.toAlgHom ℂ A B))).obj F) n)
    (N : Type) [CommRing N] [Algebra ℂ N] [Algebra A N] [IsScalarTower ℂ A N] [Algebra.Etale A N]
    (x : Ext.{0} (topFree (TopCat.of (AffPt (N ⊗[A] B))))
      ((oPull (ptHom (tensorRight (R := A) (A := B) (B := N)))).obj F) n) (𝔭 : Ideal N) [𝔭.IsPrime] :
    ∃ (N'' : Type) (_ : CommRing N'') (_ : Algebra ℂ N'') (_ : Algebra N N'') (_ : IsScalarTower ℂ N N'')
      (_ : Algebra.Etale N N'') (Q : Ideal N'') (_ : Q.IsPrime), Q.comap (algebraMap N N'') = 𝔭 ∧
      pullTop (ptHom (tensorRight (R := N) (A := N ⊗[A] B) (B := N''))) x = 0 := by
  have : Algebra.FiniteType A N := inferInstance
  have : Algebra.FiniteType ℂ N := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have := isIso_bc_tensorSq (R := A) (A := B) (B := N) F
  obtain ⟨y, hy⟩ := exists_transport_kill (isFiniteClosed_ptHom_tensorLeft (R := A) (A := B) (B := N))
    ((oPull (ptHom (tensorRight (R := A) (A := B) (B := N)))).obj F) x
    ((bc (tensorSq (R := A) (A := B) (B := N))).app F)
  have hF' : ∃ (N'' : Type) (_ : CommRing N'') (_ : Algebra ℂ N'') (_ : Algebra N N'') (_ : IsScalarTower ℂ N N'')
      (_ : Algebra.Etale N N'') (Q : Ideal N'') (_ : Q.IsPrime), Q.comap (algebraMap N N'') = 𝔭 ∧
      pullTop (ptHom (IsScalarTower.toAlgHom ℂ N N'')) y = 0 := hF N y 𝔭
  obtain ⟨N'', _, _, _, _, _, Q, hQ, hQc, hk⟩ := hF'
  have : Algebra.FiniteType N N'' := inferInstance
  have : Algebra.FiniteType ℂ N'' := Algebra.FiniteType.trans (S := N) inferInstance inferInstance
  have w : ptHom (tensorLeft (R := N) (A := N ⊗[A] B) (B := N'')) ≫ ptHom (IsScalarTower.toAlgHom ℂ N N'') =
      ptHom (tensorRight (R := N) (A := N ⊗[A] B) (B := N'')) ≫ ptHom (tensorLeft (R := A) (A := B) (B := N)) :=
    tensorSq (R := N) (A := N ⊗[A] B) (B := N'')
  exact ⟨N'', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Q, hQ, hQc,
    hy w (isFiniteClosed_ptHom_tensorLeft (R := N) (A := N ⊗[A] B) (B := N'')) hk⟩


/-- The idempotent pieces of `N ⊗_A B` are étale over `B` when `N` is étale over `A`. -/
theorem etale_tensor_idemPiece {A B N : Type} [CommRing A] [CommRing B] [CommRing N] [Algebra A B] [Algebra A N]
    [Algebra.Etale A N] {ε : N ⊗[A] B} (hε : IsIdempotentElem ε) :
    letI : Algebra B ((N ⊗[A] B) ⧸ Ideal.span {1 - ε}) :=
      ((Ideal.Quotient.mk _).comp (Algebra.TensorProduct.includeRight (R := A) (A := N) (B := B)).toRingHom).toAlgebra
    Algebra.Etale B ((N ⊗[A] B) ⧸ Ideal.span {1 - ε}) := by
  let _ : Algebra B (N ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  have h1 : Algebra.Etale B (N ⊗[A] B) := by
    let e : B ⊗[A] N ≃ₐ[B] N ⊗[A] B :=
      { Algebra.TensorProduct.comm A B N with
        commutes' := fun b => by
          change Algebra.TensorProduct.comm A B N (b ⊗ₜ 1) = 1 ⊗ₜ b
          rfl }
    exact Algebra.Etale.of_equiv e
  have := IsLocalization.Away.quotient_of_isIdempotentElem hε
  have h2 : Algebra.Etale (N ⊗[A] B) ((N ⊗[A] B) ⧸ Ideal.span {1 - ε}) := Algebra.Etale.of_isLocalizationAway ε
  let _ : Algebra B ((N ⊗[A] B) ⧸ Ideal.span {1 - ε}) :=
    ((Ideal.Quotient.mk _).comp (Algebra.TensorProduct.includeRight (R := A) (A := N) (B := B)).toRingHom).toAlgebra
  have : @IsScalarTower B (N ⊗[A] B) ((N ⊗[A] B) ⧸ Ideal.span {1 - ε}) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.Etale.comp B (N ⊗[A] B) _

/-- A prime of `A' ⊗_R A''` over a prime of `A'` and a prime of `A''` with the same contraction to `R`. -/
lemma exists_prime_tensor_left {R A' A'' : Type} [CommRing R] [CommRing A'] [CommRing A''] [Algebra R A']
    [Algebra R A''] (Q' : Ideal A') [Q'.IsPrime] (Q'' : Ideal A'') [Q''.IsPrime]
    (h : Q'.comap (algebraMap R A') = Q''.comap (algebraMap R A'')) :
    ∃ Q : Ideal (A' ⊗[R] A''), Q.IsPrime ∧ Q.comap (algebraMap A' (A' ⊗[R] A'')) = Q' := by
  let q' : Spec (.of A') := ⟨Q', inferInstance⟩
  let q'' : Spec (.of A'') := ⟨Q'', inferInstance⟩
  have hq : Spec.map (CommRingCat.ofHom (algebraMap R A')) q' = Spec.map (CommRingCat.ofHom (algebraMap R A'')) q'' :=
    PrimeSpectrum.ext h
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback q' q'' hq
  let w' := (pullbackSpecIso R A' A'').hom w
  refine ⟨w'.asIdeal, w'.isPrime, ?_⟩
  have e : (pullbackSpecIso R A' A'').hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A' (A' ⊗[R] A''))) =
      pullback.fst _ _ := pullbackSpecIso_hom_fst' R A' A''
  have hw' : Spec.map (CommRingCat.ofHom (algebraMap A' (A' ⊗[R] A''))) w' = q' := by
    rw [← hw, ← e, Scheme.Hom.comp_apply]
  exact congrArg (fun x : Spec (.of A') => x.asIdeal) hw'

/-- Pullback of a class along a commutative square of spaces, with the transfer of killing. -/
private lemma exists_pullTop_sq {W X Y Z : TopCat.{0}} {p : X ⟶ W} {q : W ⟶ Z} {i : X ⟶ Y} {r : Y ⟶ Z}
    (hsq : p ≫ q = i ≫ r) (F : OSh Z) {n : ℕ} (z : Ext.{0} (topFree W) ((oPull q).obj F) n) :
    ∃ y : Ext.{0} (topFree X) ((oPull i).obj ((oPull r).obj F)) n,
      ∀ {V : TopCat.{0}} (h : V ⟶ X), pullTop h y = 0 → pullTop (h ≫ p) z = 0 := by
  let κ : (oPull p).obj ((oPull q).obj F) ≅ (oPull i).obj ((oPull r).obj F) :=
    ((pullCompIso _ _).app F).symm ≪≫ eqToIso (by rw [hsq]) ≪≫ (pullCompIso i r).app F
  refine ⟨(pullTop p z).comp (Ext.mk₀ κ.hom) (add_zero n), fun {V} h h1 => ?_⟩
  rw [pullTop_comp_mk₀] at h1
  have h2 := eq_zero_of_comp_mk₀_iso' ((oPull h).mapIso κ) _ h1
  rw [← pullTop_comp_eq_zero_iff]
  exact h2

/-- The stage kill on an idempotent piece, for a class pulled back along a square from an arbitrary space. -/
private lemma exists_stage_kill_idemPiece (F : OSh (TopCat.of (AffPt B))) {n : ℕ}
    (hF : EtKillAt A ((oPush (ptHom (IsScalarTower.toAlgHom ℂ A B))).obj F) n)
    (N : Type) [CommRing N] [Algebra ℂ N] [Algebra A N] [IsScalarTower ℂ A N] [Algebra.Etale A N]
    {ε : N ⊗[A] B} (hε : IsIdempotentElem ε) {W : TopCat.{0}}
    {p : TopCat.of (AffPt ((N ⊗[A] B) ⧸ Ideal.span {1 - ε})) ⟶ W} {q : W ⟶ TopCat.of (AffPt B)}
    (hsq : p ≫ q = ptHom (Ideal.Quotient.mkₐ ℂ (Ideal.span {1 - ε})) ≫
      ptHom (tensorRight (R := A) (A := B) (B := N)))
    (z : Ext.{0} (topFree W) ((oPull q).obj F) n) (𝔭 : Ideal N) [𝔭.IsPrime] :
    ∃ (N'' : Type) (_ : CommRing N'') (_ : Algebra ℂ N'') (_ : Algebra N N'') (_ : IsScalarTower ℂ N N'')
      (_ : Algebra.Etale N N'') (Q : Ideal N'') (_ : Q.IsPrime), Q.comap (algebraMap N N'') = 𝔭 ∧
      ∀ {V : TopCat.{0}} (h : V ⟶ TopCat.of (AffPt ((N ⊗[A] B) ⧸ Ideal.span {1 - ε})))
        (m : V ⟶ TopCat.of (AffPt (N'' ⊗[N] (N ⊗[A] B)))),
        m ≫ ptHom (tensorRight (R := N) (A := N ⊗[A] B) (B := N'')) =
          h ≫ ptHom (Ideal.Quotient.mkₐ ℂ (Ideal.span {1 - ε})) → pullTop (h ≫ p) z = 0 := by
  obtain ⟨y, hy⟩ := exists_pullTop_sq hsq F z
  obtain ⟨x, hx⟩ := exists_ext_idemPiece (N ⊗[A] B) hε _ y
  obtain ⟨N'', _, _, _, _, _, Q, hQ, hQc, hk⟩ := stage_kill_of_etKillAt F hF N x 𝔭
  exact ⟨N'', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Q, hQ, hQc,
    fun h m hfac => hy h (hx h (pullTop_eq_zero_of_factor m hfac x hk))⟩

/-- **Étale-local killing descends along finite maps.** -/
theorem etKillAt_of_finite (F : OSh (TopCat.of (AffPt B))) {n : ℕ}
    (hF : EtKillAt A ((oPush (ptHom (IsScalarTower.toAlgHom ℂ A B))).obj F) n) : EtKillAt B F n := by
  intro C _ _ _ _ _ z 𝔮 _
  show ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra ℂ R'') (_ : Algebra C R'') (_ : IsScalarTower ℂ C R'')
      (_ : Algebra.Etale C R'') (Q : Ideal R'') (_ : Q.IsPrime), Q.comap (algebraMap C R'') = 𝔮 ∧
      pullTop (ptHom (IsScalarTower.toAlgHom ℂ C R'')) z = 0
  -- the geometric point of `𝔮`
  let Ω := AlgebraicClosure 𝔮.ResidueField
  let χ : C →+* Ω := (algebraMap 𝔮.ResidueField Ω).comp (algebraMap C 𝔮.ResidueField)
  have hχk : RingHom.ker χ = 𝔮 := by
    rw [RingHom.ker_comp_of_injective _ (algebraMap 𝔮.ResidueField Ω).injective, Ideal.ker_algebraMap_residueField]
  let _ : Algebra A Ω := (χ.comp ((algebraMap B C).comp (algebraMap A B))).toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (χ.comp (algebraMap ℂ C)).injective
  obtain ⟨N, ε, hε, g, P, hP, hg1, hPg, -⟩ := exists_stage_refinement A Ω B C χ (fun _ => rfl)
  let N0 := N.P.Ring
  let _ : Algebra ℂ N0 := ((algebraMap A N0).comp (algebraMap ℂ A)).toAlgebra
  have : IsScalarTower ℂ A N0 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let T := N0 ⊗[A] B
  let I : Ideal T := Ideal.span {1 - ε}
  let L := T ⧸ I
  have hgB : ∀ b, g (algebraMap B C b) = Ideal.Quotient.mk I (1 ⊗ₜ b) := fun b => RingHom.congr_fun hg1 b
  have hC : ∀ c : ℂ, g (algebraMap ℂ C c) = algebraMap ℂ L c := by
    intro c
    rw [IsScalarTower.algebraMap_apply ℂ B C, hgB, IsScalarTower.algebraMap_apply ℂ A B]
    change Ideal.Quotient.mk I (1 ⊗ₜ algebraMap A B (algebraMap ℂ A c)) =
      Ideal.Quotient.mk I (algebraMap A N0 (algebraMap ℂ A c) ⊗ₜ 1)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := N0), TensorProduct.smul_tmul]
  let gℂ : C →ₐ[ℂ] L := { g with commutes' := hC }
  let ι := ptHom (Ideal.Quotient.mkₐ ℂ I)
  let tR := ptHom (tensorRight (R := A) (A := B) (B := N0))
  have hsq : ptHom gℂ ≫ ptHom (IsScalarTower.toAlgHom ℂ B C) = ι ≫ tR := by
    ext χ' b
    change χ' (g (algebraMap B C b)) = χ' (Ideal.Quotient.mk I (1 ⊗ₜ b))
    rw [hgB]
  -- the stage kill over `N0`
  let 𝔭N : Ideal N0 := P.comap (algebraMap N0 L)
  obtain ⟨N'', _, _, _, _, _, Q, hQ, hQc, hk⟩ := exists_stage_kill_idemPiece F hF N0 hε hsq z 𝔭N
  -- the étale neighbourhood `E = L ⊗_{N0} N''`
  let E := L ⊗[N0] N''
  obtain ⟨QE, hQE, hQEc⟩ := exists_prime_tensor_left (R := N0) P Q hQc.symm
  let _ : Algebra C L := g.toAlgebra
  let _ : Algebra B L := ((Ideal.Quotient.mk I).comp
    (Algebra.TensorProduct.includeRight (R := A) (A := N0) (B := B)).toRingHom).toAlgebra
  have hBL : Algebra.Etale B L := etale_tensor_idemPiece hε
  have : @IsScalarTower B C L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun b => (hgB b).symm
  have : Algebra.Etale C L := Algebra.Etale.of_restrictScalars B C L
  have hCE : ∀ c, algebraMap C E c = algebraMap L E (g c) := fun c => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
    rfl
  have : @IsScalarTower C L E Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale C E := Algebra.Etale.comp C L E
  have : @IsScalarTower ℂ C E Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun c => by
      rw [hCE, hC]
      rfl
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, QE, hQE, ?_, ?_⟩
  · change QE.comap ((algebraMap L E).comp g) = 𝔮
    rw [← Ideal.comap_comap, hQEc, hPg, hχk]
  · let pL := ptHom (C := L) (D := E) (IsScalarTower.toAlgHom ℂ L E)
    have hcomp : ptHom (IsScalarTower.toAlgHom ℂ C E) = pL ≫ ptHom gℂ := by
      ext χ' c
      exact congrArg χ' (hCE c)
    -- the factorization through the `N''`-stage
    let f1 := Algebra.TensorProduct.includeRight (R := N0) (A := L) (B := N'')
    let f2 := (Algebra.TensorProduct.includeLeft (R := N0) (S := N0) (A := L) (B := N'')).comp
      (Ideal.Quotient.mkₐ N0 I)
    let m := Algebra.TensorProduct.lift f1 f2 (fun a b => Commute.all (f1 a) (f2 b))
    have hm1 : ∀ t : T, m (1 ⊗ₜ t) = algebraMap L E (Ideal.Quotient.mk I t) := fun t => by
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    have hmC : ∀ c : ℂ, m (algebraMap ℂ (N'' ⊗[N0] T) c) = algebraMap ℂ E c := fun c => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
        IsScalarTower.algebraMap_apply ℂ N0 N'', Algebra.TensorProduct.algebraMap_apply,
        IsScalarTower.algebraMap_apply ℂ N0 L]
      change (1 : L) ⊗ₜ algebraMap N0 N'' (algebraMap ℂ N0 c) = algebraMap N0 L (algebraMap ℂ N0 c) ⊗ₜ (1 : N'')
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one (A := L), TensorProduct.smul_tmul]
    let pm := ptHom (C := N'' ⊗[N0] T) (D := E) { m.toRingHom with commutes' := hmC }
    have hfac : pm ≫ ptHom (tensorRight (R := N0) (A := T) (B := N'')) = pL ≫ ι := by
      ext χ' t
      exact congrArg χ' (hm1 t)
    rw [hcomp]
    exact hk pL pm hfac

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
