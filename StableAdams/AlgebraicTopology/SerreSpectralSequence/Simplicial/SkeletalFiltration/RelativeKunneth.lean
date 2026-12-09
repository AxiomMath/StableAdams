module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Künneth-lite: `Δ[p] ⊗ K` relative to `∂Δ[p] ⊗ K`

For a simplicial set `K`, `p : ℕ` and coefficients `R` in an abelian category `A` with coproducts
(for instance `ModuleCat ℤ` or `ModuleCat ℚ`), we prove that the relative simplicial homology of the
pair `(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)` (given by the monomorphism `∂Δ[p].ι ▷ K`, see `kunnethPair`) is the
homology of `K` shifted by `p`, without any Eilenberg–Zilber theorem:

* `kunnethIso`: `H_{m + p}(Δ[p] ⊗ K, ∂Δ[p] ⊗ K) ≅ H_m(K)`;
* `kunnethIso_naturality`: these isomorphisms are natural in `K`.

## The construction

The isomorphism `kunnethIso` is built by induction on `p`, as an explicit composite of the following
natural isomorphisms.

* `p = 0` (`kunnethBaseIso`): `∂Δ[0] ⊗ K` is empty, so the projection
  `H_m(Δ[0] ⊗ K) → H_m(Δ[0] ⊗ K, ∂Δ[0] ⊗ K)` is an isomorphism, and `snd : Δ[0] ⊗ K → K` is a
  homology isomorphism.
* `p ↦ p + 1` (`kunnethStepIso`): let `Λ = Λ[p+1, 0]` be the horn of `Δ[p+1]` missing the face `0`,
  and `D` the `0`-th face of `Δ[p+1]`, the image of `δ 0 : Δ[p] ⟶ Δ[p+1]`. Then
  `∂Δ[p+1] = Λ ∪ D` and `Λ ∩ D` is the image of `∂Δ[p]`. The isomorphism
  `H_m(Δ[p] ⊗ K, ∂Δ[p] ⊗ K) ≅ H_{m+1}(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K)` is the composite of the
  excision isomorphism
  `H_m(Δ[p] ⊗ K, ∂Δ[p] ⊗ K) ≅ H_m(∂Δ[p+1] ⊗ K, Λ ⊗ K)` induced by the face `δ 0`
  (`kunnethExcisionMap`) with the inverse of the connecting isomorphism of the triple
  `(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K, Λ ⊗ K)`
  `H_{m+1}(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K) → H_m(∂Δ[p+1] ⊗ K) → H_m(∂Δ[p+1] ⊗ K, Λ ⊗ K)`
  (`kunnethTripleδ`: the connecting map of the pair `(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K)` followed by the
  projection onto the relative homology of the pair `(∂Δ[p+1] ⊗ K, Λ ⊗ K)`). The two ingredients
  are:
  * *excision* (`Kunneth.isIso_homologyMap_of_bijOn`): `δ i` induces a bijection between the
    simplices of `Δ[p] ⊗ K` not in `∂Δ[p] ⊗ K` and those of `∂Δ[p+1] ⊗ K` not in `Λ[p+1, i] ⊗ K`,
    hence an isomorphism of the relative chain complexes (this holds for every `i`);
  * *the connecting map of the triple is an isomorphism* (`Kunneth.isIso_homologyδ_homologyπ`): the
    inclusion `Λ ⊗ K → Δ[p+1] ⊗ K` is a homology isomorphism, since both `Λ` and `Δ[p+1]` are
    simplicially contractible onto the vertex `0` (`Kunneth.coneContraction`,
    `Kunneth.hornContraction`, `Kunneth.Contraction.isIso_homologyMap_snd`), and this implies, by a
    chase in the long exact homology sequences of the pairs `(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K)` and
    `(∂Δ[p+1] ⊗ K, Λ ⊗ K)`, that the connecting map of the triple is an isomorphism.

The characterising equation of the step isomorphism is `kunnethStepIso_hom_kunnethTripleδ`, and
`kunnethIso_succ_inv_kunnethTripleδ` describes how `kunnethIso` interacts with the connecting map.

## Reusable general lemmas

The declarations with a `Kunneth.` prefix are general: naturality of the projection `H(Y) → H(X, Y)`
and of the connecting map with respect to morphisms of pairs (`Kunneth.homologyπ_naturality`,
`Kunneth.homologyδ_naturality`), excision at the chain level for a morphism of pairs which is a
bijection on the complements (`Kunneth.isIso_chainComplexMap_of_bijOn`), simplicial contractions
and the homology isomorphism
`Kunneth.isIso_homologyMap_whiskerRight_of_contraction`, and the face/horn/boundary combinatorics
for an arbitrary face `i` (`Kunneth.boundary_ι_whiskerRight_bijOn`).
-/

@[expose] public section

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe w

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

/-- Whiskering a monomorphism of simplicial sets on the right with a simplicial set gives a
monomorphism. -/
instance Kunneth.mono_whiskerRight {X Y : SSet.{w}} (f : X ⟶ Y) [Mono f] (K : SSet.{w}) :
    Mono (f ▷ K) :=
  (tensorRight K).map_mono f

section Abstract

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]

/-- If `a ≫ b` is an isomorphism, then the canonical map from a kernel `k` of `b` to a
cokernel `q` of `a` is an isomorphism. -/
lemma Kunneth.isIso_comp_of_isKernel_of_isCokernel
    {L H M K Q : 𝒜} (a : L ⟶ H) (b : H ⟶ M) [IsIso (a ≫ b)]
    (k : K ⟶ H) (q : H ⟶ Q) (hkb : k ≫ b = 0) (hqa : a ≫ q = 0)
    (hk : IsLimit (KernelFork.ofι k hkb)) (hq : IsColimit (CokernelCofork.ofπ q hqa)) :
    IsIso (k ≫ q) := by
  have hk_mono : Mono k := Fork.IsLimit.mono hk
  have hq_epi : Epi q := Cofork.IsColimit.epi hq
  -- the retraction `r` of `a` determined by the isomorphism `a ≫ b`
  set r : H ⟶ L := b ≫ inv (a ≫ b) with hr
  have har : a ≫ r = 𝟙 L := by
    rw [hr, ← Category.assoc]
    exact IsIso.hom_inv_id _
  have hkr : k ≫ r = 0 := by
    rw [hr, ← Category.assoc, hkb, zero_comp]
  have hrab : r ≫ a ≫ b = b := by
    rw [hr, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  -- `𝟙 H - r ≫ a` kills `a`, hence factors through the cokernel `q`
  have h1 : a ≫ (𝟙 H - r ≫ a) = 0 := by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, har, Category.id_comp, sub_self]
  obtain ⟨t, ht⟩ := CokernelCofork.IsColimit.desc' hq (𝟙 H - r ≫ a) h1
  have ht' : q ≫ t = 𝟙 H - r ≫ a := ht
  -- `t` kills `b`, hence factors through the kernel `k`
  have htb : t ≫ b = 0 := by
    rw [← cancel_epi q, comp_zero, ← Category.assoc, ht', Preadditive.sub_comp, Category.id_comp,
      Category.assoc, hrab, sub_self]
  obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hk t htb
  have hu' : u ≫ k = t := hu
  refine ⟨u, ?_, ?_⟩
  · rw [← cancel_mono k, Category.assoc, hu', Category.id_comp, Category.assoc, ht',
      Preadditive.comp_sub, Category.comp_id, ← Category.assoc k r a, hkr, zero_comp, sub_zero]
  · rw [← cancel_epi q, Category.comp_id, ← Category.assoc u k q, hu', ← Category.assoc q t q, ht',
      Preadditive.sub_comp, Category.id_comp, Category.assoc, hqa, comp_zero, sub_zero]

omit [Abelian 𝒜] in
/-- A commutative square of isomorphisms yields a commutative square of the inverses. -/
lemma Kunneth.inv_comp_naturality {X₁ X₂ Y₁ Y₂ : 𝒜} (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂) (e₁ : X₁ ≅ Y₁)
    (e₂ : X₂ ≅ Y₂) (h : a ≫ e₂.hom = e₁.hom ≫ b) : b ≫ e₂.inv = e₁.inv ≫ a := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Abstract

open Kunneth

section Relative

variable {A : Type*} [Category* A] [Abelian A] [HasCoproducts.{w} A] (R : A)

/-- Naturality of the projection `H(Y) ⟶ H(X, Y)` onto the relative chain complex, at the level of
chain complexes. -/
lemma Kunneth.chainComplexMap_chainComplexπ {P P' : SSetPair.{w}} (φ : P ⟶ P') :
    SSet.chainComplexMap φ.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap φ R :=
  ((SSetPair.chainComplexFunctorπ.{w} A).app R).naturality φ

/-- Naturality of the projection `H_n(P.right) ⟶ H_n(P)` with respect to morphisms of pairs. -/
lemma Kunneth.homologyπ_naturality {P P' : SSetPair.{w}} (φ : P ⟶ P') (n : ℕ) :
    SSet.homologyMap φ.right R n ≫ P'.homologyπ R n =
      P.homologyπ R n ≫ SSetPair.homologyMap φ R n := by
  change HomologicalComplex.homologyMap (SSet.chainComplexMap φ.right R) n ≫
      HomologicalComplex.homologyMap (P'.chainComplexπ R) n =
    HomologicalComplex.homologyMap (P.chainComplexπ R) n ≫
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap φ R) n
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    chainComplexMap_chainComplexπ]

/-- Naturality of the connecting map `H_n(P) ⟶ H_m(P.left)` with respect to morphisms of pairs. -/
lemma Kunneth.homologyδ_naturality {P P' : SSetPair.{w}} (φ : P ⟶ P') (n m : ℕ) (h : m + 1 = n) :
    P.homologyδ R n m h ≫ SSet.homologyMap φ.left R m =
      SSetPair.homologyMap φ R n ≫ P'.homologyδ R n m h := by
  have h₁ : SSet.chainComplexMap φ.left R ≫ SSet.chainComplexMap P'.hom R =
      SSet.chainComplexMap P.hom R ≫ SSet.chainComplexMap φ.right R := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact φ.w
  have h₂ := chainComplexMap_chainComplexπ R φ
  let φS : P.chainComplexShortComplex R ⟶ P'.chainComplexShortComplex R :=
    ShortComplex.homMk (SSet.chainComplexMap φ.left R) (SSet.chainComplexMap φ.right R)
      (SSetPair.chainComplexMap φ R) h₁ h₂
  exact HomologicalComplex.HomologySequence.δ_naturality φS
    (P.shortExact_chainComplexShortComplex R) (P'.shortExact_chainComplexShortComplex R)
    n m h

/-- If `i ≫ j` induces isomorphisms on all simplicial homology groups, then the projection
`H_n(X) ⟶ H_n(X, B)` vanishes, since `H_n(B) ⟶ H_n(X)` is an epimorphism. -/
lemma Kunneth.homologyπ_eq_zero_of_isIso {A' B X : SSet.{w}} (i : A' ⟶ B) (j : B ⟶ X)
    [Mono i] [Mono j] (hij : ∀ n, IsIso (SSet.homologyMap (i ≫ j) R n)) (n : ℕ) :
    (SSetPair.of j).homologyπ R n = 0 := by
  have : IsIso (SSet.homologyMap i R n ≫ SSet.homologyMap j R n) := by
    rw [← SSet.homologyMap_comp]
    exact hij n
  have : Epi (SSet.homologyMap j R n) := epi_of_epi (SSet.homologyMap i R n) _
  exact zero_of_epi_comp (SSet.homologyMap j R n)
    (SSetPair.homologyMap_hom_homologyπ (SSetPair.of j) R n)

/-- The relative homology projection `H_m(B) ⟶ H_m(B, A')` is an epimorphism as soon as
`H_n(A') ⟶ H_n(B)` is a monomorphism in every degree `n`. -/
lemma Kunneth.epi_homologyπ_of_mono_homologyMap {A' B : SSet.{w}} (i : A' ⟶ B) [Mono i]
    (hi : ∀ n, Mono (SSet.homologyMap i R n)) (m : ℕ) :
    Epi ((SSetPair.of i).homologyπ R m) := by
  cases m with
  | zero => infer_instance
  | succ m' =>
    have hex := SSetPair.homology_exact₃ (SSetPair.of i) R (m' + 1) m'
    have hcond := SSetPair.homologyδ_comp (SSetPair.of i) R (m' + 1) m'
    haveI : Mono (SSet.homologyMap (SSetPair.of i).hom R m') := hi m'
    have hδ : (SSetPair.of i).homologyδ R (m' + 1) m' = 0 :=
      zero_of_comp_mono _ hcond
    exact hex.epi_f hδ

/-- Connecting isomorphism of a triple, by a chase in the long exact sequences of two pairs:
for monomorphisms `i : A' ⟶ B`, `j : B ⟶ X` of simplicial sets such that `i ≫ j` induces
isomorphisms on all simplicial homology groups, the composite
`H_{m+1}(X, B) --δ--> H_m(B) --π--> H_m(B, A')`
(connecting map of the pair `(X, B)` followed by the projection to the relative homology of the pair
`(B, A')`) is an isomorphism. -/
theorem Kunneth.isIso_homologyδ_homologyπ {A' B X : SSet.{w}} (i : A' ⟶ B) (j : B ⟶ X)
    [Mono i] [Mono j] (hij : ∀ n, IsIso (SSet.homologyMap (i ≫ j) R n)) (m : ℕ) :
    IsIso ((SSetPair.of j).homologyδ R (m + 1) m ≫ (SSetPair.of i).homologyπ R m) := by
  have hcomp : ∀ n, IsIso (SSet.homologyMap i R n ≫ SSet.homologyMap j R n) := fun n => by
    rw [← SSet.homologyMap_comp]
    exact hij n
  have hmono : ∀ n, Mono (SSet.homologyMap i R n) := fun n =>
    have := hcomp n
    mono_of_mono (SSet.homologyMap i R n) (SSet.homologyMap j R n)
  -- `δ : H_{m+1}(X, B) ⟶ H_m(B)` is mono, since `H_{m+1}(X) ⟶ H_{m+1}(X, B)` vanishes
  have hδmono : Mono ((SSetPair.of j).homologyδ R (m + 1) m) :=
    (SSetPair.homology_exact₃ (SSetPair.of j) R (m + 1) m).mono_g
      (homologyπ_eq_zero_of_isIso R i j hij (m + 1))
  -- hence `δ` is a kernel of `H_m(B) ⟶ H_m(X)`
  have hk := (SSetPair.homology_exact₁ (SSetPair.of j) R (m + 1) m).fIsKernel
  -- and `H_m(B) ⟶ H_m(B, A')` is a cokernel of `H_m(A') ⟶ H_m(B)`
  have := epi_homologyπ_of_mono_homologyMap R i hmono m
  have hq := (SSetPair.homology_exact₂ (SSetPair.of i) R m).gIsCokernel
  have := hcomp m
  exact isIso_comp_of_isKernel_of_isCokernel (SSet.homologyMap i R m) (SSet.homologyMap j R m)
    _ _ (SSetPair.homologyδ_comp (SSetPair.of j) R (m + 1) m)
    (SSetPair.homologyMap_hom_homologyπ (SSetPair.of i) R m) hk hq

/-- Excision at the chain level: a morphism of pairs `φ : P ⟶ P'` of simplicial sets which is, in
each simplicial degree `n`, a bijection from the `n`-simplices of `P.right` not in the image of
`P.hom` onto the `n`-simplices of `P'.right` not in the image of `P'.hom` induces an isomorphism of
relative chain complexes (and hence of relative homology, see `isIso_homologyMap_of_bijOn`). -/
theorem Kunneth.isIso_chainComplexMap_of_bijOn {P P' : SSetPair.{w}} (φ : P ⟶ P')
    (h : ∀ n : ℕ, Set.BijOn (φ.right.app (op ⦋n⦌)) (Set.range (P.hom.app (op ⦋n⦌)))ᶜ
      (Set.range (P'.hom.app (op ⦋n⦌)))ᶜ) :
    IsIso (SSetPair.chainComplexMap φ R) := by
  classical
  -- naturality of the projection onto the relative chain complex
  have nat : SSet.chainComplexMap φ.right R ≫ P'.chainComplexπ R =
      P.chainComplexπ R ≫ SSetPair.chainComplexMap φ R :=
    chainComplexMap_chainComplexπ R φ
  have hnat : ∀ n : ℕ, (SSet.chainComplexMap φ.right R).f n ≫ (P'.chainComplexπ R).f n =
      (P.chainComplexπ R).f n ≫ (SSetPair.chainComplexMap φ R).f n := fun n => by
    simp only [← HomologicalComplex.comp_f, nat]
  -- the generators lying in the image of `Q.hom` die in the relative chain complex
  have hdie : ∀ (Q : SSetPair.{w}) (n : ℕ) (x : Q.right _⦋n⦌),
      x ∈ Set.range (Q.hom.app (op ⦋n⦌)) →
        Q.right.ιChainComplex x ≫ (Q.chainComplexπ R).f n = 0 := by
    rintro Q n _ ⟨z, rfl⟩
    have := SSet.ι_chainComplexMap_f (X := Q.left) (Y := Q.right) (R := R) Q.hom z
    rw [← this, Category.assoc, SSetPair.chainComplex_condition_f, comp_zero]
  suffices ∀ n : ℕ, IsIso ((SSetPair.chainComplexMap φ R).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  intro n
  have nat_n := hnat n
  -- a section `ψ` of `φ.right` over the simplices not in the image of `P'.hom`
  choose ψ hψ₁ hψ₂ using fun (y : P'.right _⦋n⦌)
    (hy : y ∉ Set.range (P'.hom.app (op ⦋n⦌))) => (h n).surjOn hy
  -- the map `∐_{P'.right _⦋n⦌} R ⟶ (P.chainComplex R).X n` sending the generator `y` to the
  -- generator `ψ y` if `y` is not in the image of `P'.hom`, and to `0` otherwise
  let k : (P'.right.chainComplex R).X n ⟶ (P.chainComplex R).X n :=
    Cofan.IsColimit.desc (P'.right.isColimitChainComplexXCofan R n) fun y =>
      if hy : y ∈ Set.range (P'.hom.app (op ⦋n⦌)) then 0 else
        P.right.ιChainComplex (ψ y hy) ≫ (P.chainComplexπ R).f n
  have hk : ∀ y, P'.right.ιChainComplex y ≫ k =
      if hy : y ∈ Set.range (P'.hom.app (op ⦋n⦌)) then 0 else
        P.right.ιChainComplex (ψ y hy) ≫ (P.chainComplexπ R).f n := fun y =>
    Cofan.IsColimit.fac (P'.right.isColimitChainComplexXCofan R n) _ y
  have hk₀ : (SSet.chainComplexMap P'.hom R).f n ≫ k = 0 := by
    apply SSet.chainComplex_hom_ext
    intro z
    rw [← Category.assoc, SSet.ι_chainComplexMap_f]
    refine (hk _).trans ?_
    rw [dite_eq_left ⟨z, rfl⟩, comp_zero]
  -- `k` descends to the cokernel, giving the candidate inverse `k'`
  obtain ⟨k', hk'⟩ : ∃ k' : (P'.chainComplex R).X n ⟶ (P.chainComplex R).X n,
      (P'.chainComplexπ R).f n ≫ k' = k :=
    ⟨_, (CokernelCofork.IsColimit.desc' (P'.isColimitCokernelCoforkChainComplexX R n) k hk₀).2⟩
  -- the square of pairs commutes on `n`-simplices
  have hsq : ∀ z : P.left _⦋n⦌, φ.right.app (op ⦋n⦌) (P.hom.app (op ⦋n⦌) z) =
      P'.hom.app (op ⦋n⦌) (φ.left.app (op ⦋n⦌) z) := fun z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app φ.w (op ⦋n⦌)) z).symm
  have hΨk : (SSet.chainComplexMap φ.right R).f n ≫ k = (P.chainComplexπ R).f n := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [← Category.assoc, SSet.ι_chainComplexMap_f]
    refine (hk _).trans ?_
    by_cases hx : x ∈ Set.range (P.hom.app (op ⦋n⦌))
    · obtain ⟨z, rfl⟩ := hx
      rw [dite_eq_left ⟨_, (hsq z).symm⟩, hdie P n _ ⟨z, rfl⟩]
    · have hy : φ.right.app (op ⦋n⦌) x ∉ Set.range (P'.hom.app (op ⦋n⦌)) := (h n).mapsTo hx
      rw [dite_eq_right hy, (h n).injOn (hψ₁ _ hy) hx (hψ₂ _ hy)]
  refine IsIso.mk ⟨k', ?_, ?_⟩
  · rw [← cancel_epi ((P.chainComplexπ R).f n), ← Category.assoc, ← nat_n, Category.assoc, hk',
      hΨk, Category.comp_id]
  · rw [← cancel_epi ((P'.chainComplexπ R).f n), ← Category.assoc, hk', Category.comp_id]
    apply SSet.chainComplex_hom_ext
    intro y
    rw [← Category.assoc, hk y]
    by_cases hy : y ∈ Set.range (P'.hom.app (op ⦋n⦌))
    · rw [dite_eq_left hy, zero_comp, hdie P' n y hy]
    · rw [dite_eq_right hy, Category.assoc, ← nat_n, ← Category.assoc, SSet.ι_chainComplexMap_f,
        hψ₂ y hy]

/-- Excision in homology, see `isIso_chainComplexMap_of_bijOn`. -/
theorem Kunneth.isIso_homologyMap_of_bijOn {P P' : SSetPair.{w}} (φ : P ⟶ P')
    (h : ∀ k : ℕ, Set.BijOn (φ.right.app (op ⦋k⦌)) (Set.range (P.hom.app (op ⦋k⦌)))ᶜ
      (Set.range (P'.hom.app (op ⦋k⦌)))ᶜ) (n : ℕ) : IsIso (SSetPair.homologyMap φ R n) :=
  haveI := isIso_chainComplexMap_of_bijOn R φ h
  inferInstanceAs (IsIso (HomologicalComplex.homologyMap (SSetPair.chainComplexMap φ R) n))

end Relative

section Contraction

/-- A contraction of a simplicial set `X` onto a vertex `v`: a simplicial homotopy
`h : X ⊗ Δ[1] ⟶ X` from the constant map at `v` (on `ι₀`) to the identity (on `ι₁`). -/
structure Kunneth.Contraction (X : SSet.{w}) where
  /-- The vertex onto which `X` is contracted. -/
  v : X _⦋0⦌
  /-- The contracting homotopy. -/
  h : X ⊗ Δ[1] ⟶ X
  h₀ : SSet.ι₀ ≫ h = SSet.const v
  h₁ : SSet.ι₁ ≫ h = 𝟙 X

/-- The cone formula `(σ, τ) ↦ (i ↦ if τ i = 0 then 0 else σ i)` as a monotone map. -/
def Kunneth.coneOrderHom {n k : ℕ} (σ : Fin (k + 1) →o Fin (n + 1))
    (τ : Fin (k + 1) →o Fin (1 + 1)) : Fin (k + 1) →o Fin (n + 1) where
  toFun i := if τ i = 0 then 0 else σ i
  monotone' := by
    intro i j hij
    by_cases hi : τ i = 0
    · simp only [Nat.reduceAdd, hi, Fin.isValue, ↓reduceIte, zero_le]
    · have hj : τ j ≠ 0 := by
        intro hj
        apply hi
        have := τ.monotone hij
        rw [hj] at this
        exact le_antisymm this (Fin.zero_le _)
      simp only [Nat.reduceAdd, Fin.isValue, hi, ↓reduceIte, hj]
      exact σ.monotone hij

/-- The cone map `Δ[n] ⊗ Δ[1] ⟶ Δ[n]`, sending an `m`-simplex `(σ, τ)` to `i ↦ if τ i = 0 then 0
else σ i`. -/
noncomputable def Kunneth.coneMap (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{w}) ⟶ Δ[n] where
  app m := ↾fun x => SSet.stdSimplex.objMk
    (coneOrderHom (SSet.stdSimplex.asOrderHom x.1) (SSet.stdSimplex.asOrderHom x.2))
  naturality := by
    intro m m' f
    ext x
    rfl

/-- The standard simplex `Δ[n]` is contractible onto its vertex `0` (cone contraction:
`h (σ, τ) i = if τ i = 0 then 0 else σ i`). -/
noncomputable def Kunneth.coneContraction (n : ℕ) : Contraction (Δ[n] : SSet.{w}) where
  v := SSet.stdSimplex.obj₀Equiv.symm 0
  h := coneMap n
  h₀ := by
    ext m x
    apply SSet.stdSimplex.ext
    intro i
    rfl
  h₁ := by
    ext m x
    apply SSet.stdSimplex.ext
    intro i
    rfl

/-- The homotopy of `coneContraction n` is the cone formula
`(σ, τ) ↦ (i ↦ if τ i = 0 then 0 else σ i)`. -/
lemma Kunneth.coneContraction_h_app_apply (n : ℕ) {m : SimplexCategoryᵒᵖ}
    (x : (Δ[n] ⊗ Δ[1] : SSet.{w}).obj m) (i : Fin (m.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom ((coneContraction n).h.app m x) i =
      if SSet.stdSimplex.asOrderHom x.2 i = 0 then 0 else SSet.stdSimplex.asOrderHom x.1 i :=
  rfl

/-- Restrict a contraction to a subcomplex that contains the vertex and is stable under the
homotopy. -/
noncomputable def Kunneth.Contraction.restrict {X : SSet.{w}} (c : Contraction X) (S : X.Subcomplex)
    (hv : c.v ∈ S.obj (op ⦋0⦌))
    (hS : SSet.Subcomplex.range ((S.ι ▷ Δ[1]) ≫ c.h) ≤ S) :
    Contraction (S : SSet.{w}) where
  v := ⟨c.v, hv⟩
  h := SSet.Subcomplex.lift ((S.ι ▷ Δ[1]) ≫ c.h) hS
  h₀ := by
    rw [← cancel_mono S.ι, Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
      SSet.ι₀_comp, Category.assoc, c.h₀, SSet.comp_const]
    rfl
  h₁ := by
    rw [← cancel_mono S.ι, Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc,
      SSet.ι₁_comp, Category.assoc, c.h₁, Category.comp_id, Category.id_comp]

/-- The cone map sends `Λ[p+1, 0] ⊗ Δ[1]` into `Λ[p+1, 0]`. -/
lemma Kunneth.coneMap_range_le_horn (p : ℕ) :
    SSet.Subcomplex.range
      ((Λ[p + 1, (0 : Fin (p + 2))] : (Δ[p + 1] : SSet.{w}).Subcomplex).ι ▷ Δ[1] ≫
        (coneContraction (p + 1)).h) ≤ Λ[p + 1, (0 : Fin (p + 2))] := by
  rintro m _ ⟨⟨⟨σ, hσ⟩, τ⟩, rfl⟩
  rw [SSet.mem_horn_iff] at hσ ⊢
  intro h
  apply hσ
  rw [Set.eq_univ_iff_forall] at h ⊢
  intro j
  rcases h j with ⟨i, hi⟩ | hj
  · have hi' : (if SSet.stdSimplex.asOrderHom τ i = 0 then 0
        else SSet.stdSimplex.asOrderHom σ i) = j := hi
    split_ifs at hi'
    · exact Or.inr hi'.symm
    · exact Or.inl ⟨i, hi'⟩
  · exact Or.inr hj

/-- The vertex `0` lies in the horn `Λ[p+1, 0]`. -/
lemma Kunneth.vertex_mem_horn (p : ℕ) :
    (coneContraction (p + 1)).v ∈
      (Λ[p + 1, (0 : Fin (p + 2))] : (Δ[p + 1] : SSet.{w}).Subcomplex).obj (op ⦋0⦌) := by
  rw [SSet.mem_horn_iff]
  intro h
  have h1 : (1 : Fin (p + 1 + 1)) ∈ Set.range (SSet.stdSimplex.asOrderHom
      (coneContraction (p + 1)).v) ∪ {0} := h ▸ Set.mem_univ _
  rcases h1 with ⟨i, hi⟩ | h1
  · have hi' : (0 : Fin (p + 1 + 1)) = 1 := hi
    simp only [zero_ne_one] at hi'
  · simp only [Set.mem_singleton_iff, one_ne_zero] at h1

/-- The horn `Λ[p+1, 0]` is contractible onto its vertex `0` (restriction of `coneContraction`). -/
noncomputable def Kunneth.hornContraction (p : ℕ) :
    Contraction ((Λ[p + 1, (0 : Fin (p + 2))] : (Δ[p + 1] : SSet.{w}).Subcomplex) : SSet.{w}) :=
  (coneContraction (p + 1)).restrict Λ[p + 1, (0 : Fin (p + 2))] (vertex_mem_horn p)
    (coneMap_range_le_horn p)

variable {A : Type*} [Category* A] [Abelian A] [HasCoproducts.{w} A] (R : A)

/-- If `X` is contractible onto a vertex, then the projection `snd : X ⊗ K ⟶ K` induces
isomorphisms on all simplicial homology groups (with inverse induced by `k ↦ (v, k)`).
Indeed, `j := lift (SSet.const c.v) (𝟙 K) : K ⟶ X ⊗ K` satisfies `j ≫ snd = 𝟙`, and
`snd ≫ j` is simplicially homotopic to `𝟙` via
`lift (lift (fst ≫ fst) snd ≫ c.h) (fst ≫ snd) : (X ⊗ K) ⊗ Δ[1] ⟶ X ⊗ K`. -/
theorem Kunneth.Contraction.isIso_homologyMap_snd {X : SSet.{w}} (c : Contraction X) (K : SSet.{w})
    (n : ℕ) : IsIso (SSet.homologyMap (snd X K) R n) := by
  -- `j : K ⟶ X ⊗ K` is `k ↦ (v, k)`; `H : (X ⊗ K) ⊗ Δ[1] ⟶ X ⊗ K` is
  -- `((x, k), t) ↦ (c.h (x, t), k)`, a homotopy from `snd ≫ j` to `𝟙`.
  obtain ⟨j, hj, H, H₀, H₁⟩ : ∃ (j : K ⟶ X ⊗ K) (_ : j ≫ snd X K = 𝟙 K)
      (H : (X ⊗ K) ⊗ Δ[1] ⟶ X ⊗ K), SSet.ι₀ ≫ H = snd X K ≫ j ∧ SSet.ι₁ ≫ H = 𝟙 (X ⊗ K) := by
    have e₀ : (SSet.ι₀ : X ⊗ K ⟶ (X ⊗ K) ⊗ Δ[1]) ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
        fst X K ≫ SSet.ι₀ := rfl
    have e₁ : (SSet.ι₁ : X ⊗ K ⟶ (X ⊗ K) ⊗ Δ[1]) ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) =
        fst X K ≫ SSet.ι₁ := rfl
    refine ⟨lift (SSet.const c.v) (𝟙 K), by simp only [lift_snd],
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ c.h) (fst _ _ ≫ snd _ _), ?_, ?_⟩
    · simp only [comp_lift, reassoc_of% e₀, c.h₀, SSet.comp_const, SSet.ι₀_fst_assoc,
        Category.comp_id]
    · simp only [comp_lift, reassoc_of% e₁, c.h₁, Category.comp_id, SSet.ι₁_fst_assoc,
        lift_fst_snd]
  -- the relative condition is vacuous since the subcomplexes are empty
  have rel : (⊥ : (X ⊗ K).Subcomplex).ι ▷ Δ[1] ≫ H =
      fst _ _ ≫ SSet.Subcomplex.isInitialBot.to _ ≫ (⊥ : (X ⊗ K).Subcomplex).ι := by
    apply CartesianMonoidalCategory.hom_ext
    · ext m ⟨⟨a, ha⟩, t⟩
      exact (ha : False).elim
    · ext m ⟨⟨a, ha⟩, t⟩
      exact (ha : False).elim
  have key : SSet.homologyMap (snd X K ≫ j) R n = SSet.homologyMap (𝟙 (X ⊗ K)) R n :=
    SSet.Homotopy.congr_homologyMap
      (SSet.RelativeMorphism.Homotopy.mk H H₀ H₁ rel : SSet.Homotopy (snd X K ≫ j) (𝟙 (X ⊗ K)))
      R n
  rw [SSet.homologyMap_comp, SSet.homologyMap_id] at key
  refine ⟨SSet.homologyMap j R n, key, ?_⟩
  rw [← SSet.homologyMap_comp, hj, SSet.homologyMap_id]

/-- A morphism between simplicial sets which are contractible onto a vertex induces, after
tensoring with any simplicial set `K`, isomorphisms on all simplicial homology groups. -/
theorem Kunneth.isIso_homologyMap_whiskerRight_of_contraction {X Y : SSet.{w}}
    (cX : Contraction X) (cY : Contraction Y) (f : Y ⟶ X) (K : SSet.{w}) (n : ℕ) :
    IsIso (SSet.homologyMap (f ▷ K) R n) := by
  have h : f ▷ K ≫ snd X K = snd Y K := by simp only [whiskerRight_snd]
  have h3 : SSet.homologyMap (f ▷ K) R n ≫ SSet.homologyMap (snd X K) R n =
      SSet.homologyMap (snd Y K) R n := by
    rw [← SSet.homologyMap_comp, h]
  have := cX.isIso_homologyMap_snd R K n
  have := cY.isIso_homologyMap_snd R K n
  exact IsIso.of_isIso_fac_right h3

end Contraction

section Geometry

/-- The horn `Λ[p+1, i]` is contained in the boundary `∂Δ[p+1]`. -/
lemma Kunneth.horn_le_boundary (p : ℕ) (i : Fin (p + 2)) :
    (Λ[p + 1, i] : (Δ[p + 1] : SSet.{w}).Subcomplex) ≤ ∂Δ[p + 1] := by
  intro m x hx hsurj
  apply hx
  rw [Set.eq_univ_iff_forall]
  intro j
  exact Or.inl (hsurj j)

/-- The inclusion `Λ[p+1, i] ⟶ ∂Δ[p+1]`. -/
noncomputable def Kunneth.hornToBoundary (p : ℕ) (i : Fin (p + 2)) :
    ((Λ[p + 1, i] : (Δ[p + 1] : SSet.{w}).Subcomplex) : SSet.{w}) ⟶ (∂Δ[p + 1] : SSet.{w}) :=
  SSet.Subcomplex.homOfLE (Kunneth.horn_le_boundary p i)

instance Kunneth.mono_hornToBoundary (p : ℕ) (i : Fin (p + 2)) :
    Mono (Kunneth.hornToBoundary.{w} p i) := by
  dsimp [Kunneth.hornToBoundary]; infer_instance

/-- The image of `∂Δ[p] ⊆ Δ[p]` under the face map `δ i : Δ[p] ⟶ Δ[p+1]` lies in `Λ[p+1,i]`. -/
lemma Kunneth.range_boundary_ι_δ_le_horn (p : ℕ) (i : Fin (p + 2)) :
    SSet.Subcomplex.range (∂Δ[p].ι ≫ SSet.stdSimplex.δ i) ≤
      (Λ[p + 1, i] : (Δ[p + 1] : SSet.{w}).Subcomplex) := by
  rintro m _ ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range x).1 hx
  refine (SSet.mem_horn_iff _ _).2 ?_
  intro huniv
  have hmem := (Set.ext_iff.1 huniv) (i.succAbove j)
  rcases hmem.2 (Set.mem_univ _) with ⟨k, hk⟩ | h0
  · change Fin.succAbove i (SSet.stdSimplex.asOrderHom x k) = i.succAbove j at hk
    exact hj ⟨k, Fin.succAbove_right_injective hk⟩
  · exact Fin.succAbove_ne i j (Set.mem_singleton_iff.1 h0)

/-- The map `∂Δ[p] ⟶ Λ[p+1, i]` given by the restriction of the face map `δ i : Δ[p] ⟶ Δ[p+1]`. -/
noncomputable def Kunneth.boundaryToHorn (p : ℕ) (i : Fin (p + 2)) :
    (∂Δ[p] : SSet.{w}) ⟶ ((Λ[p + 1, i] : (Δ[p + 1] : SSet.{w}).Subcomplex) : SSet.{w}) :=
  SSet.Subcomplex.lift (∂Δ[p].ι ≫ SSet.stdSimplex.δ i) (Kunneth.range_boundary_ι_δ_le_horn p i)

lemma Kunneth.boundaryToHorn_comp (p : ℕ) (i : Fin (p + 2)) :
    Kunneth.boundaryToHorn.{w} p i ≫ Kunneth.hornToBoundary p i =
      ∂Δ[p].ι ≫ SSet.boundary.ι i := by
  apply (cancel_mono (∂Δ[p + 1].ι)).1
  have h1 : Kunneth.hornToBoundary.{w} p i ≫ ∂Δ[p + 1].ι =
      (Λ[p + 1, i] : (Δ[p + 1] : SSet.{w}).Subcomplex).ι :=
    SSet.Subcomplex.homOfLE_ι (Kunneth.horn_le_boundary p i)
  have h2 : Kunneth.boundaryToHorn.{w} p i ≫
      (Λ[p + 1, i] : (Δ[p + 1] : SSet.{w}).Subcomplex).ι =
      ∂Δ[p].ι ≫ SSet.stdSimplex.δ i :=
    SSet.Subcomplex.lift_ι _ _
  simp only [Category.assoc]
  rw [h1, h2, SSet.boundary.ι_ι]

/-- The underlying monotone map of the image of `σ` under `boundary.ι i` is `i.succAbove ∘ σ`. -/
lemma Kunneth.asOrderHom_boundary_ι (p n : ℕ) (i : Fin (p + 2))
    (σ : (Δ[p] : SSet.{w}).obj (op ⦋n⦌)) (j : Fin (n + 1)) :
    SSet.stdSimplex.asOrderHom ((SSet.boundary.ι i).app (op ⦋n⦌) σ).1 j =
      i.succAbove (SSet.stdSimplex.asOrderHom σ j) := rfl

/-- A simplex `(σ, k)` of `Δ[p] ⊗ K` lies in the image of `∂Δ[p] ⊗ K` iff `σ` lies in `∂Δ[p]`. -/
lemma Kunneth.mem_range_boundary_ι_whiskerRight_iff (p : ℕ) (K : SSet.{w}) (n : ℕ)
    (x : (Δ[p] ⊗ K : SSet.{w}).obj (op ⦋n⦌)) :
    x ∈ Set.range ((∂Δ[p].ι ▷ K).app (op ⦋n⦌)) ↔ x.1 ∈ (SSet.boundary p).obj (op ⦋n⦌) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.1.2
  · intro hx
    exact ⟨⟨⟨x.1, hx⟩, x.2⟩, rfl⟩

/-- A simplex `(τ, k)` of `∂Δ[p+1] ⊗ K` lies in the image of `Λ[p+1,i] ⊗ K` iff `τ` lies in
`Λ[p+1,i]`. -/
lemma Kunneth.mem_range_hornToBoundary_whiskerRight_iff (p : ℕ) (i : Fin (p + 2))
    (K : SSet.{w}) (n : ℕ) (z : (∂Δ[p + 1] ⊗ K : SSet.{w}).obj (op ⦋n⦌)) :
    z ∈ Set.range ((Kunneth.hornToBoundary p i ▷ K).app (op ⦋n⦌)) ↔
      z.1.1 ∈ (SSet.horn (p + 1) i).obj (op ⦋n⦌) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact y.1.2
  · intro hz
    exact ⟨⟨⟨z.1.1, hz⟩, z.2⟩, rfl⟩

/-- Pointwise description of `boundary.ι i ▷ K`: it is `boundary.ι i` on the first factor. -/
lemma Kunneth.boundary_ι_whiskerRight_app (p : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) (n : ℕ)
    (x : (Δ[p] ⊗ K : SSet.{w}).obj (op ⦋n⦌)) :
    ((SSet.boundary.ι i ▷ K).app (op ⦋n⦌)) x =
      (((SSet.boundary.ι i).app (op ⦋n⦌) x.1, x.2) :
        (∂Δ[p + 1] : SSet.{w}).obj (op ⦋n⦌) × K.obj (op ⦋n⦌)) := rfl

/-- The face map `δ i : Δ[p] ⟶ Δ[p+1]` induces a bijection from the simplices `(σ, k)` of `Δ[p] ⊗ K`
not in `∂Δ[p] ⊗ K` (i.e. `σ` surjective) onto the simplices of `∂Δ[p+1] ⊗ K` not in
`Λ[p+1,i] ⊗ K`, in each simplicial degree. -/
theorem Kunneth.boundary_ι_whiskerRight_bijOn (p : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) (n : ℕ) :
    Set.BijOn ((SSet.boundary.ι i ▷ K).app (op ⦋n⦌))
      (Set.range ((∂Δ[p].ι ▷ K).app (op ⦋n⦌)))ᶜ
      (Set.range ((Kunneth.hornToBoundary p i ▷ K).app (op ⦋n⦌)))ᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · -- maps to: `i.succAbove ∘ σ` has range `{i}ᶜ` when `σ` is surjective
    intro x hx
    rw [Set.mem_compl_iff, Kunneth.mem_range_boundary_ι_whiskerRight_iff] at hx
    rw [Set.mem_compl_iff, Kunneth.mem_range_hornToBoundary_whiskerRight_iff, SSet.mem_horn_iff,
      ne_eq, not_not, Kunneth.boundary_ι_whiskerRight_app]
    have hsurj : Function.Surjective (SSet.stdSimplex.asOrderHom x.1) := by
      by_contra h
      exact hx h
    rw [Set.eq_univ_iff_forall]
    intro k
    by_cases hk : k = i
    · exact Or.inr hk
    · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      obtain ⟨j, hj⟩ := hsurj k'
      exact Or.inl ⟨j, by rw [Kunneth.asOrderHom_boundary_ι, hj]⟩
  · -- injective: `i.succAbove` is injective
    intro x _ y _ h
    rw [Kunneth.boundary_ι_whiskerRight_app, Kunneth.boundary_ι_whiskerRight_app] at h
    have h1 := congrArg (fun z => z.1.1) h
    have h2 := congrArg (fun z => z.2) h
    refine Prod.ext (SSet.stdSimplex.ext _ _ fun j => ?_) h2
    exact Fin.succAbove_right_injective (congrFun (congrArg DFunLike.coe h1) j)
  · -- surjective: a simplex in `∂Δ[p+1] ∖ Λ[p+1,i]` misses exactly `i`, so factors through `δ i`
    intro z hz
    rw [Set.mem_compl_iff, Kunneth.mem_range_hornToBoundary_whiskerRight_iff, SSet.mem_horn_iff,
      ne_eq, not_not, Set.eq_univ_iff_forall] at hz
    have hnsurj : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom z.1.1) := z.1.2
    have h0 : ∀ j, SSet.stdSimplex.asOrderHom z.1.1 j ≠ i := by
      intro j hj
      apply hnsurj
      intro k
      rcases hz k with hk | hk
      · exact hk
      · exact ⟨j, hj.trans hk.symm⟩
    obtain ⟨θ', hθ'⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
      (SSet.stdSimplex.objEquiv z.1.1) i h0
    have hσz : (SSet.boundary.ι i).app (op ⦋n⦌)
        (SSet.stdSimplex.objEquiv.symm θ') = z.1 := by
      apply Subtype.ext
      show SSet.stdSimplex.objEquiv.symm (θ' ≫ SimplexCategory.δ i) = z.1.1
      rw [← hθ']
      exact Equiv.symm_apply_apply _ _
    have hσsurj : Function.Surjective (SSet.stdSimplex.asOrderHom
        (SSet.stdSimplex.objEquiv.symm θ' : (Δ[p] : SSet.{w}).obj (op ⦋n⦌))) := by
      intro k
      rcases hz (i.succAbove k) with ⟨j, hj⟩ | hk
      · refine ⟨j, Fin.succAbove_right_injective (p := i) ?_⟩
        rw [← hj, ← hσz]
        rfl
      · exact absurd hk (Fin.succAbove_ne i k)
    refine ⟨⟨SSet.stdSimplex.objEquiv.symm θ', z.2⟩, ?_, ?_⟩
    · exact fun h => (Kunneth.mem_range_boundary_ι_whiskerRight_iff p K n _).1 h hσsurj
    · exact (Kunneth.boundary_ι_whiskerRight_app p i K n _).trans (Prod.ext hσz rfl)

end Geometry

section Main

variable {A : Type*} [Category* A] [Abelian A] [HasCoproducts.{w} A] (R : A)

/-- The pair `(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)` of simplicial sets, given by the monomorphism
`∂Δ[p].ι ▷ K : ∂Δ[p] ⊗ K ⟶ Δ[p] ⊗ K`. Its relative homology is `(kunnethPair p K).homology R n`. -/
noncomputable abbrev kunnethPair (p : ℕ) (K : SSet.{w}) : SSetPair.{w} :=
  SSetPair.of (∂Δ[p].ι ▷ K)

/-- The functor `K ↦ (Δ[p] ⊗ K, ∂Δ[p] ⊗ K)` from simplicial sets to pairs of simplicial sets;
a morphism `f : K ⟶ L` is sent to the morphism of pairs `(∂Δ[p] ◁ f, Δ[p] ◁ f)`. -/
noncomputable def kunnethPairFunctor (p : ℕ) : SSet.{w} ⥤ SSetPair.{w} where
  obj K := kunnethPair p K
  map {K L} f := SSetPair.homMk ((∂Δ[p] : SSet.{w}) ◁ f) ((Δ[p] : SSet.{w}) ◁ f)
    (by exact whisker_exchange _ _)

/-- The morphism of pairs `(Δ[p] ⊗ K, ∂Δ[p] ⊗ K) ⟶ (Δ[p] ⊗ L, ∂Δ[p] ⊗ L)` induced by `f : K ⟶ L`
(that is, by `Δ[p] ◁ f`). -/
noncomputable abbrev kunnethPairMap (p : ℕ) {K L : SSet.{w}} (f : K ⟶ L) :
    kunnethPair p K ⟶ kunnethPair p L :=
  (kunnethPairFunctor p).map f

/-- The pair `(∂Δ[p+1] ⊗ K, Λ[p+1,i] ⊗ K)`, given by the monomorphism
`Λ[p+1,i] ⊗ K ⟶ ∂Δ[p+1] ⊗ K`. -/
noncomputable abbrev kunnethHornPair (p : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) : SSetPair.{w} :=
  SSetPair.of (hornToBoundary p i ▷ K)

/-- The morphism of pairs `(∂Δ[p+1] ⊗ K, Λ[p+1,i] ⊗ K) ⟶ (∂Δ[p+1] ⊗ L, Λ[p+1,i] ⊗ L)` induced by
`f : K ⟶ L`. -/
noncomputable def kunnethHornMap (p : ℕ) (i : Fin (p + 2)) {K L : SSet.{w}} (f : K ⟶ L) :
    kunnethHornPair p i K ⟶ kunnethHornPair p i L :=
  SSetPair.homMk (((Λ[p + 1, i] : (Δ[p + 1] : SSet.{w}).Subcomplex) : SSet.{w}) ◁ f)
    ((∂Δ[p + 1] : SSet.{w}) ◁ f) (by exact whisker_exchange _ _)

/-- The excision morphism of pairs `(Δ[p] ⊗ K, ∂Δ[p] ⊗ K) ⟶ (∂Δ[p+1] ⊗ K, Λ[p+1,i] ⊗ K)` induced
by the face map `δ i : Δ[p] ⟶ Δ[p+1]` (that is `boundary.ι i ▷ K` on the right). -/
noncomputable def kunnethExcisionMap (p : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) :
    kunnethPair p K ⟶ kunnethHornPair p i K :=
  SSetPair.homMk (boundaryToHorn p i ▷ K) (SSet.boundary.ι i ▷ K) (by
    change boundaryToHorn p i ▷ K ≫ hornToBoundary p i ▷ K =
      ∂Δ[p].ι ▷ K ≫ SSet.boundary.ι i ▷ K
    rw [← comp_whiskerRight, ← comp_whiskerRight, boundaryToHorn_comp])

lemma kunnethExcisionMap_kunnethHornMap (p : ℕ) (i : Fin (p + 2)) {K L : SSet.{w}} (f : K ⟶ L) :
    kunnethExcisionMap p i K ≫ kunnethHornMap p i f =
      kunnethPairMap p f ≫ kunnethExcisionMap p i L := by
  apply MorphismProperty.Arrow.Hom.ext
  · exact (whisker_exchange (boundaryToHorn p i) f).symm
  · exact (whisker_exchange (SSet.boundary.ι i) f).symm

/-- The excision morphism of pairs induces isomorphisms on relative homology: `δ i` induces a
bijection between the simplices of `Δ[p] ⊗ K` not in `∂Δ[p] ⊗ K` and those of `∂Δ[p+1] ⊗ K` not in
`Λ[p+1,i] ⊗ K`. -/
instance isIso_homologyMap_kunnethExcisionMap (p : ℕ) (i : Fin (p + 2)) (K : SSet.{w}) (m : ℕ) :
    IsIso (SSetPair.homologyMap (kunnethExcisionMap p i K) R m) :=
  Kunneth.isIso_homologyMap_of_bijOn R _ (fun n => boundary_ι_whiskerRight_bijOn p i K n) m

/-- The connecting map of the triple `(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K, Λ[p+1,i] ⊗ K)`:
the composite
`H_{m+1}(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K) ⟶ H_m(∂Δ[p+1] ⊗ K) ⟶ H_m(∂Δ[p+1] ⊗ K, Λ[p+1,i] ⊗ K)`
of the connecting map of the pair `(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K)` and of the projection to the
relative homology of the pair `(∂Δ[p+1] ⊗ K, Λ[p+1,i] ⊗ K)`. -/
noncomputable abbrev kunnethTripleδ (p : ℕ) (i : Fin (p + 2)) (m : ℕ) (K : SSet.{w}) :
    (kunnethPair (p + 1) K).homology R (m + 1) ⟶ (kunnethHornPair p i K).homology R m :=
  (kunnethPair (p + 1) K).homologyδ R (m + 1) m ≫ (kunnethHornPair p i K).homologyπ R m

/-- Naturality in `K` of the connecting map of the triple. -/
lemma kunnethTripleδ_naturality (p : ℕ) (i : Fin (p + 2)) (m : ℕ) {K L : SSet.{w}}
    (f : K ⟶ L) :
    kunnethTripleδ R p i m K ≫ SSetPair.homologyMap (kunnethHornMap p i f) R m =
      SSetPair.homologyMap (kunnethPairMap (p + 1) f) R (m + 1) ≫ kunnethTripleδ R p i m L := by
  have h1 : (kunnethPair (p + 1) K).homologyδ R (m + 1) m ≫
      SSet.homologyMap ((∂Δ[p + 1] : SSet.{w}) ◁ f) R m =
      SSetPair.homologyMap (kunnethPairMap (p + 1) f) R (m + 1) ≫
        (kunnethPair (p + 1) L).homologyδ R (m + 1) m :=
    Kunneth.homologyδ_naturality R (kunnethPairMap (p + 1) f) (m + 1) m rfl
  have h2 : SSet.homologyMap ((∂Δ[p + 1] : SSet.{w}) ◁ f) R m ≫
      (kunnethHornPair p i L).homologyπ R m =
      (kunnethHornPair p i K).homologyπ R m ≫ SSetPair.homologyMap (kunnethHornMap p i f) R m :=
    Kunneth.homologyπ_naturality R (kunnethHornMap p i f) m
  calc kunnethTripleδ R p i m K ≫ SSetPair.homologyMap (kunnethHornMap p i f) R m
      = (kunnethPair (p + 1) K).homologyδ R (m + 1) m ≫
        ((kunnethHornPair p i K).homologyπ R m ≫
          SSetPair.homologyMap (kunnethHornMap p i f) R m) :=
        Category.assoc _ _ _
    _ = (kunnethPair (p + 1) K).homologyδ R (m + 1) m ≫
        (SSet.homologyMap ((∂Δ[p + 1] : SSet.{w}) ◁ f) R m ≫
          (kunnethHornPair p i L).homologyπ R m) :=
        congrArg (fun x => (kunnethPair (p + 1) K).homologyδ R (m + 1) m ≫ x) h2.symm
    _ = ((kunnethPair (p + 1) K).homologyδ R (m + 1) m ≫
        SSet.homologyMap ((∂Δ[p + 1] : SSet.{w}) ◁ f) R m) ≫
          (kunnethHornPair p i L).homologyπ R m :=
        (Category.assoc _ _ _).symm
    _ = (SSetPair.homologyMap (kunnethPairMap (p + 1) f) R (m + 1) ≫
        (kunnethPair (p + 1) L).homologyδ R (m + 1) m) ≫
          (kunnethHornPair p i L).homologyπ R m :=
        congrArg (fun x => x ≫ (kunnethHornPair p i L).homologyπ R m) h1
    _ = SSetPair.homologyMap (kunnethPairMap (p + 1) f) R (m + 1) ≫ kunnethTripleδ R p i m L :=
        Category.assoc _ _ _

/-- The inclusion `Λ[p+1, 0] ⊗ K ⟶ Δ[p+1] ⊗ K` (the composite of `hornToBoundary ▷ K` and
`∂Δ[p+1].ι ▷ K`) induces isomorphisms on all simplicial homology groups: both `Λ[p+1, 0]` and
`Δ[p+1]` are contractible onto the vertex `0`, so both projections to `K` are homology
isomorphisms. -/
theorem Kunneth.isIso_homologyMap_hornToBoundary_comp (p : ℕ) (K : SSet.{w}) (n : ℕ) :
    IsIso (SSet.homologyMap (hornToBoundary p 0 ▷ K ≫ ∂Δ[p + 1].ι ▷ K) R n) := by
  have h1 : hornToBoundary p 0 ▷ K ≫ ∂Δ[p + 1].ι ▷ K =
      (Λ[p + 1, (0 : Fin (p + 2))] : (Δ[p + 1] : SSet.{w}).Subcomplex).ι ▷ K := by
    rw [← comp_whiskerRight]
    rfl
  rw [h1]
  exact Kunneth.isIso_homologyMap_whiskerRight_of_contraction R (coneContraction.{w} (p + 1))
    (hornContraction.{w} p) _ K n

/-- The connecting map of the triple `(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K, Λ[p+1,0] ⊗ K)` is an isomorphism,
because `Λ[p+1,0] ⊗ K ⟶ Δ[p+1] ⊗ K` is a homology isomorphism. -/
instance isIso_kunnethTripleδ_zero (p m : ℕ) (K : SSet.{w}) :
    IsIso (kunnethTripleδ R p 0 m K) :=
  Kunneth.isIso_homologyδ_homologyπ R (hornToBoundary p 0 ▷ K) (∂Δ[p + 1].ι ▷ K)
    (Kunneth.isIso_homologyMap_hornToBoundary_comp R p K) m

/-- The suspension isomorphism
`H_m(Δ[p] ⊗ K, ∂Δ[p] ⊗ K) ≅ H_{m+1}(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K)`: the excision isomorphism induced
by the face map `δ 0`, followed by the inverse of the connecting isomorphism of the triple
`(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K, Λ[p+1,0] ⊗ K)`. It is characterised by
`kunnethStepIso_hom_kunnethTripleδ`. -/
noncomputable def kunnethStepIso (p m : ℕ) (K : SSet.{w}) :
    (kunnethPair p K).homology R m ≅ (kunnethPair (p + 1) K).homology R (m + 1) :=
  asIso (SSetPair.homologyMap (kunnethExcisionMap p 0 K) R m) ≪≫
    (asIso (kunnethTripleδ R p 0 m K)).symm

/-- Characterisation of the suspension isomorphism: composing it with the connecting map of the
triple gives the excision map. -/
lemma kunnethStepIso_hom_kunnethTripleδ (p m : ℕ) (K : SSet.{w}) :
    (kunnethStepIso R p m K).hom ≫ kunnethTripleδ R p 0 m K =
      SSetPair.homologyMap (kunnethExcisionMap p 0 K) R m := by
  simp only [kunnethStepIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

/-- Naturality in `K` of the suspension isomorphism. -/
lemma kunnethStepIso_naturality (p m : ℕ) {K L : SSet.{w}} (f : K ⟶ L) :
    SSetPair.homologyMap (kunnethPairMap p f) R m ≫ (kunnethStepIso R p m L).hom =
      (kunnethStepIso R p m K).hom ≫
        SSetPair.homologyMap (kunnethPairMap (p + 1) f) R (m + 1) := by
  rw [← cancel_mono (kunnethTripleδ R p 0 m L)]
  rw [Category.assoc, kunnethStepIso_hom_kunnethTripleδ, Category.assoc,
    ← kunnethTripleδ_naturality, reassoc_of% (kunnethStepIso_hom_kunnethTripleδ R p m K),
    ← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
    kunnethExcisionMap_kunnethHornMap]

/-- `∂Δ[0] ⊗ K` is empty. -/
instance hasDimensionLT_zero_boundary_tensor (K : SSet.{w}) :
    SSet.HasDimensionLT (((∂Δ[0] : (Δ[0] : SSet.{w}).Subcomplex) : SSet.{w}) ⊗ K) 0 := by
  rw [← SSet.notNonempty_iff_hasDimensionLT_zero]
  rintro ⟨⟨⟨x₁, hx₁⟩, _⟩⟩
  simp only [SSet.boundary_zero, Subfunctor.bot_obj] at hx₁
  exact hx₁

/-- For `p = 0` the projection `H_m(Δ[0] ⊗ K) ⟶ H_m(Δ[0] ⊗ K, ∂Δ[0] ⊗ K)` is an isomorphism,
because `∂Δ[0] ⊗ K` is empty. -/
instance isIso_homologyπ_kunnethPair_zero (K : SSet.{w}) (m : ℕ) :
    IsIso ((kunnethPair 0 K).homologyπ R m) := by
  have : (kunnethPair 0 K).left.HasDimensionLT 0 :=
    inferInstanceAs
      (SSet.HasDimensionLT (((∂Δ[0] : (Δ[0] : SSet.{w}).Subcomplex) : SSet.{w}) ⊗ K) 0)
  infer_instance

/-- The base case `p = 0` of the Künneth-lite isomorphism: `H_m(Δ[0] ⊗ K, ∂Δ[0] ⊗ K) ≅ H_m(K)`,
the inverse of the projection `H_m(Δ[0] ⊗ K) ⟶ H_m(Δ[0] ⊗ K, ∂Δ[0] ⊗ K)` followed by the
homology isomorphism induced by `snd : Δ[0] ⊗ K ⟶ K`. -/
noncomputable def kunnethBaseIso (m : ℕ) (K : SSet.{w}) :
    (kunnethPair 0 K).homology R m ≅ K.homology R m :=
  have h := (coneContraction.{w} 0).isIso_homologyMap_snd R K m
  (asIso ((kunnethPair 0 K).homologyπ R m)).symm ≪≫
    @asIso _ _ _ _ (SSet.homologyMap (snd (Δ[0] : SSet.{w}) K) R m) h

/-- Naturality of a composite `H(φ) ≫ (π')⁻¹ ≫ H(s')`, used for the base case. -/
lemma Kunneth.naturality_inv_homologyπ_comp {P P' : SSetPair.{w}} (φ : P ⟶ P') {K K' : SSet.{w}}
    (f : K ⟶ K') (s : P.right ⟶ K) (s' : P'.right ⟶ K') (hs : φ.right ≫ s' = s ≫ f) (m : ℕ)
    [IsIso (P.homologyπ R m)] [IsIso (P'.homologyπ R m)] :
    SSetPair.homologyMap φ R m ≫ inv (P'.homologyπ R m) ≫ SSet.homologyMap s' R m =
      (inv (P.homologyπ R m) ≫ SSet.homologyMap s R m) ≫ SSet.homologyMap f R m := by
  have h1 := Kunneth.homologyπ_naturality R φ m
  have h2 : SSet.homologyMap φ.right R m ≫ SSet.homologyMap s' R m =
      SSet.homologyMap s R m ≫ SSet.homologyMap f R m := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, hs]
  rw [Category.assoc, IsIso.eq_inv_comp, ← Category.assoc, ← h1, Category.assoc,
    IsIso.hom_inv_id_assoc, h2]

/-- Naturality in `K` of the base case isomorphism. -/
lemma kunnethBaseIso_naturality (m : ℕ) {K L : SSet.{w}} (f : K ⟶ L) :
    SSetPair.homologyMap (kunnethPairMap 0 f) R m ≫ (kunnethBaseIso R m L).hom =
      (kunnethBaseIso R m K).hom ≫ SSet.homologyMap f R m :=
  Kunneth.naturality_inv_homologyπ_comp R (kunnethPairMap 0 f) f (snd (Δ[0] : SSet.{w}) K)
    (snd (Δ[0] : SSet.{w}) L) (by exact whiskerLeft_snd _ _) m

/-- **Künneth-lite.** The relative simplicial homology of `(Δ[p] ⊗ K, ∂Δ[p] ⊗ K)` in degree
`m + p` is the simplicial homology of `K` in degree `m`. It is built by induction on `p` from
`kunnethBaseIso` and the suspension isomorphisms `kunnethStepIso`. -/
noncomputable def kunnethIso : ∀ (p m : ℕ) (K : SSet.{w}),
    (kunnethPair p K).homology R (m + p) ≅ K.homology R m
  | 0, m, K => kunnethBaseIso R m K
  | p + 1, m, K => (kunnethStepIso R p (m + p) K).symm ≪≫ kunnethIso p m K

@[simp]
lemma kunnethIso_zero (m : ℕ) (K : SSet.{w}) : kunnethIso R 0 m K = kunnethBaseIso R m K := rfl

lemma kunnethIso_succ (p m : ℕ) (K : SSet.{w}) :
    kunnethIso R (p + 1) m K = (kunnethStepIso R p (m + p) K).symm ≪≫ kunnethIso R p m K := rfl

/-- How the Künneth-lite isomorphism interacts with the connecting map: the inverse of
`kunnethIso (p + 1)` followed by the connecting map of the triple
`(Δ[p+1] ⊗ K, ∂Δ[p+1] ⊗ K, Λ[p+1,0] ⊗ K)` is the inverse of `kunnethIso p` followed by the
excision map. -/
lemma kunnethIso_succ_inv_kunnethTripleδ (p m : ℕ) (K : SSet.{w}) :
    (kunnethIso R (p + 1) m K).inv ≫ kunnethTripleδ R p 0 (m + p) K =
      (kunnethIso R p m K).inv ≫ SSetPair.homologyMap (kunnethExcisionMap p 0 K) R (m + p) := by
  rw [kunnethIso_succ, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    kunnethStepIso_hom_kunnethTripleδ]

/-- Naturality in `K` of the Künneth-lite isomorphism: for `f : K ⟶ L`, the map induced on relative
homology by the morphism of pairs `(∂Δ[p] ◁ f, Δ[p] ◁ f)` corresponds to the map induced by `f`. -/
theorem kunnethIso_naturality (p m : ℕ) {K L : SSet.{w}} (f : K ⟶ L) :
    SSetPair.homologyMap (kunnethPairMap p f) R (m + p) ≫ (kunnethIso R p m L).hom =
      (kunnethIso R p m K).hom ≫ SSet.homologyMap f R m := by
  induction p generalizing m with
  | zero => exact kunnethBaseIso_naturality R m f
  | succ p ih =>
    have hinv := Kunneth.inv_comp_naturality _ _ _ _ (kunnethStepIso_naturality R p (m + p) f)
    rw [kunnethIso_succ, kunnethIso_succ]
    simp only [Iso.trans_hom, Iso.symm_hom]
    calc SSetPair.homologyMap (kunnethPairMap (p + 1) f) R (m + (p + 1)) ≫
          (kunnethStepIso R p (m + p) L).inv ≫ (kunnethIso R p m L).hom
        = (SSetPair.homologyMap (kunnethPairMap (p + 1) f) R (m + p + 1) ≫
          (kunnethStepIso R p (m + p) L).inv) ≫ (kunnethIso R p m L).hom :=
          (Category.assoc _ _ _).symm
      _ = ((kunnethStepIso R p (m + p) K).inv ≫
            SSetPair.homologyMap (kunnethPairMap p f) R (m + p)) ≫
          (kunnethIso R p m L).hom := by rw [hinv]
      _ = (kunnethStepIso R p (m + p) K).inv ≫
          (SSetPair.homologyMap (kunnethPairMap p f) R (m + p) ≫ (kunnethIso R p m L).hom) :=
          Category.assoc _ _ _
      _ = (kunnethStepIso R p (m + p) K).inv ≫ ((kunnethIso R p m K).hom ≫
          SSet.homologyMap f R m) := by rw [ih]
      _ = ((kunnethStepIso R p (m + p) K).inv ≫ (kunnethIso R p m K).hom) ≫
          SSet.homologyMap f R m := (Category.assoc _ _ _).symm

end Main

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
