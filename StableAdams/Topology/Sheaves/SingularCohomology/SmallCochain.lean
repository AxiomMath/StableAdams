module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochainNaturality
public import StableAdams.Topology.Sheaves.SingularCohomology.LocallyZeroQuotient
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.Basic
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.SingularCohomology.CochainGluing
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.CechDescent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular cochains modulo locally zero cochains compute singular cohomology

For an open `U` of a space, the cohomology in positive degrees of
the quotient complex `Q^•(U) = C^•(Sing U) / C^•₀(U)` of singular cochains modulo locally zero cochains is the
cohomology of `C^•(Sing U)`, i.e. singular cohomology (`concHEquivConstCoh`). A locally zero cochain is one
vanishing on the `𝒱`-small simplices of some open cover `𝒱` of `U`, and restriction to `𝒱`-small simplices is a
cohomology isomorphism by the small-simplex theorem `isWeak_smallSub` and `Hmap_bijective_of_isWeakEquivalence`.

* `restr_concH_bijective`: a weak equivalence of simplicial sets induces a bijection on `concH` in positive degrees;
* `small_cocycle_lift`, `small_coboundary`: its concrete surjectivity and injectivity;
* `zeroCover`, `vanish_of_zeroCover`, `locZero_of_vanish`: locally zero cochains are those vanishing on small simplices;
* **`qCohMap`**, **`qCohMap_surjective`**, **`qCohMap_injective`**, **`qCohEquiv`**: `Hⁿ⁺¹(C^•(Sing U)) ≃+ Hⁿ⁺¹(Q^•(U))`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Set StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.EtaleHomotopyType.SmallSimplices

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

section simplicial

variable (k : Type u) [Field k] {A S : SSet.{u}} (ι : A ⟶ S)

/-- Restriction of cochains along `ι`, on positive-degree concrete cohomology. -/
abbrev restrCoh (n : ℕ) :=
  Resolution.concHMap (A := fun m => S _⦋m⦌ → k) (A' := fun m => A _⦋m⦌ → k)
    (d := simpD k S) (d' := simpD k A) (fun m => precompK k (ι.app (op ⦋m⦌))) (simpD_naturality k ι) n

/-- **Weak equivalences induce bijections on simplicial cochain cohomology.** -/
theorem restr_concH_bijective (hι : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ι) (n : ℕ) :
    Function.Bijective (restrCoh k ι n) := by
  have h : ⇑(restrCoh k ι n) = (concHEquivConstCoh k A (n + 1)).symm ∘ ConstCoh.Hmap k ι (n + 1) ∘
      concHEquivConstCoh k S (n + 1) := by
    funext x
    simp only [Function.comp_apply]
    rw [← concHEquivConstCoh_naturality, AddEquiv.symm_apply_apply]
  rw [h]
  exact (concHEquivConstCoh k A (n + 1)).symm.bijective.comp
    ((ConstCoh.Hmap_bijective_of_isWeakEquivalence k ι hι (n + 1)).comp (concHEquivConstCoh k S (n + 1)).bijective)

variable {k ι}

/-- **Lifting cocycles along a weak equivalence**, up to a coboundary. -/
theorem small_cocycle_lift (hι : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ι) (n : ℕ) (f : A _⦋n + 1⦌ → k)
    (hf : simpD k A (n + 1) f = 0) : ∃ z : S _⦋n + 1⦌ → k, simpD k S (n + 1) z = 0 ∧
      ∃ b : A _⦋n⦌ → k, precompK k (ι.app _) z = f + simpD k A n b := by
  obtain ⟨x, hx⟩ := (restr_concH_bijective k ι hι n).2 (QuotientAddGroup.mk ⟨f, hf⟩)
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    refine ⟨z.1, z.2, ?_⟩
    have := (QuotientAddGroup.eq).1 hx
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range] at this
    obtain ⟨b, hb⟩ := this
    refine ⟨-b, ?_⟩
    have hb' : simpD k A n b = -precompK k (ι.app _) z.1 + f := hb
    rw [map_neg, hb']
    abel

/-- **Cocycles that become coboundaries along a weak equivalence are coboundaries.** -/
theorem small_coboundary (hι : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ι) (n : ℕ) (z : S _⦋n + 1⦌ → k)
    (hz : simpD k S (n + 1) z = 0) (b : A _⦋n⦌ → k) (hb : simpD k A n b = precompK k (ι.app _) z) :
    ∃ c : S _⦋n⦌ → k, simpD k S n c = z := by
  have h0 : restrCoh k ι n (QuotientAddGroup.mk ⟨z, hz⟩) = restrCoh k ι n 0 := by
    rw [map_zero]
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    exact ⟨b, hb⟩
  have := (QuotientAddGroup.eq_zero_iff _).1 ((restr_concH_bijective k ι hι n).1 h0)
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range] at this
  exact this

end simplicial

section top

variable (k : Type u) [Field k] {X : TopCat.{u}}

/-- The open cover of `U` by the opens on which a cochain restricts to zero. -/
def zeroCover {m : ℕ} {U : Opens X} (c : (cochPre (X := X) k m).obj (op U)) : Set (Set (TopCat.of U)) :=
  {V | ∃ (W : Opens X) (h : W ⟶ U), V = Subtype.val ⁻¹' (W : Set X) ∧ (cochPre k m).map h.op c = 0}

variable {k}

lemma zeroCover_open {m : ℕ} {U : Opens X} (c : (cochPre (X := X) k m).obj (op U)) :
    ∀ V ∈ zeroCover k c, IsOpen V := by
  rintro V ⟨W, h, rfl, -⟩
  exact W.isOpen.preimage continuous_subtype_val

lemma zeroCover_cov {m : ℕ} {U : Opens X} {c : (cochPre (X := X) k m).obj (op U)} (hc : c ∈ locZero k m U) :
    ⋃₀ zeroCover k c = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨W, h, hyW, e⟩ := hc y.1 y.2
  exact ⟨_, ⟨W, h, rfl, e⟩, hyW⟩

/-- **A cochain vanishes on the simplices small for its zero cover.** -/
lemma vanish_of_zeroCover {m : ℕ} {U : Opens X} (c : (cochPre (X := X) k m).obj (op U))
    (σ : (TopCat.toSSet.obj (TopCat.of U)) _⦋m⦌) (hσ : Small (zeroCover k c) σ) : c σ = 0 := by
  obtain ⟨V, ⟨W, h, rfl, e⟩, hσV⟩ := hσ
  let σ' := simpLift σ W hσV
  have hσ' : (TopCat.toSSet.map (inclOp h)).app _ σ' = σ :=
    simplex_ext fun t => by rw [inclOp_pt]; exact simpLift_pt σ W hσV t
  rw [← hσ']
  exact congrFun (congrArg (fun f => (f : _ → k)) e) σ'

/-- **A cochain vanishing on the `𝒱`-small simplices of an open cover is locally zero.** -/
lemma locZero_of_vanish {m : ℕ} {U : Opens X} (𝒱 : Set (Set (TopCat.of U))) (hopen : ∀ V ∈ 𝒱, IsOpen V)
    (hcov : ⋃₀ 𝒱 = univ) (c : (cochPre (X := X) k m).obj (op U))
    (hc : ∀ σ, Small 𝒱 σ → c σ = 0) : c ∈ locZero k m U := by
  intro x hx
  have hmem : (⟨x, hx⟩ : U) ∈ ⋃₀ 𝒱 := by rw [hcov]; trivial
  obtain ⟨V, hV, hxV⟩ := hmem
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (hopen V hV)
  let W : Opens X := U ⊓ ⟨O, hO⟩
  refine ⟨W, homOfLE inf_le_left, ⟨hx, by rw [← hOV] at hxV; exact hxV⟩, ?_⟩
  funext τ
  refine hc _ ⟨V, hV, fun t => ?_⟩
  rw [← hOV]
  exact (simpPt τ t).2.2

variable (k)

/-- A function on singular simplices of `U`, as a section of the cochain presheaf. -/
abbrev cochOf {U : Opens X} {m : ℕ} (f : (TopCat.toSSet.obj (TopCat.of U)) _⦋m⦌ → k) :
    (cochPre (X := X) k m).obj (op U) := f

/-- **Singular cochains to `Q^•(U)`**, on positive-degree cohomology. -/
def qCohMap (U : Opens X) (n : ℕ) :
    Resolution.concH (fun m => (TopCat.toSSet.obj (TopCat.of U)) _⦋m⦌ → k)
        (simpD k (TopCat.toSSet.obj (TopCat.of U))) (n + 1) →+
      Resolution.concH (fun m => (qPre (X := X) k m).obj (op U)) (fun m => ((qD k m).app (op U)).hom) (n + 1) :=
  Resolution.concHMap (fun m => ((qMk (X := X) k m).app (op U)).hom) (fun _ _ => rfl) n

/-- **Surjectivity**: a cocycle of `Q^•(U)` is, modulo coboundaries, represented by a singular cocycle. -/
theorem qCohMap_surjective (U : Opens X) (n : ℕ) : Function.Surjective (qCohMap k U n) := by
  classical
  intro y
  induction y using QuotientAddGroup.induction_on with
  | H y =>
    obtain ⟨q, hq⟩ := y
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
    let c0 : (TopCat.toSSet.obj (TopCat.of U)) _⦋n + 1⦌ → k := c
    let dc : (cochPre (X := X) k (n + 2)).obj (op U) := (cochD k (n + 1)).app (op U) c
    have hdc : dc ∈ locZero k (n + 2) U := by
      have h0 : (QuotientAddGroup.mk dc : (cochPre (X := X) k (n + 2)).obj (op U) ⧸ locZero k (n + 2) U) = 0 := hq
      exact (QuotientAddGroup.eq_zero_iff _).1 h0
    let 𝒱 := zeroCover k dc
    have hι := isWeak_smallSub (TopCat.of U) 𝒱 (zeroCover_open dc) (zeroCover_cov hdc)
    let ι := (smallSub 𝒱).ι
    let f := precompK k (ι.app (op ⦋n + 1⦌)) c0
    have hf : simpD k _ (n + 1) f = 0 := by
      change simpD k _ (n + 1) (precompK k (ι.app (op ⦋n + 1⦌)) c0) = 0
      rw [← simpD_naturality]
      funext x
      exact vanish_of_zeroCover dc x.1 x.2
    obtain ⟨z, hz, b, hzb⟩ := small_cocycle_lift hι n f hf
    let b' : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ → k := fun σ => if h : Small 𝒱 σ then b ⟨σ, h⟩ else 0
    have hb' : precompK k (ι.app (op ⦋n⦌)) b' = b := by
      funext x
      exact dite_eq_left_of_eq_true (eq_true x.2)
    let r : (TopCat.toSSet.obj (TopCat.of U)) _⦋n + 1⦌ → k := z - c0 - simpD k _ n b'
    have hr0 : precompK k (ι.app (op ⦋n + 1⦌)) r = 0 := by
      change precompK k (ι.app (op ⦋n + 1⦌)) (z - c0 - simpD k _ n b') = 0
      rw [map_sub, map_sub, simpD_naturality, hb', hzb]
      abel
    have hr : cochOf k r ∈ locZero k (n + 1) U :=
      locZero_of_vanish 𝒱 (zeroCover_open dc) (zeroCover_cov hdc) r fun σ hσ => congrFun hr0 ⟨σ, hσ⟩
    refine ⟨QuotientAddGroup.mk ⟨z, hz⟩, ?_⟩
    refine (QuotientAddGroup.eq).2 ?_
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    refine ⟨QuotientAddGroup.mk (-cochOf k b'), ?_⟩
    change (QuotientAddGroup.mk ((cochD k n).app (op U) (-cochOf k b')) :
        (cochPre (X := X) k (n + 1)).obj (op U) ⧸ locZero k (n + 1) U) =
      QuotientAddGroup.mk (-cochOf k z + cochOf k c0)
    rw [QuotientAddGroup.eq_iff_sub_mem]
    convert hr using 1
    change simpD k _ n (-b') - (-z + c0) = z - c0 - simpD k _ n b'
    rw [map_neg]
    abel

/-- **Injectivity**: a singular cocycle that is a coboundary in `Q^•(U)` is a singular coboundary. -/
theorem qCohMap_injective (U : Opens X) (n : ℕ) : Function.Injective (qCohMap k U n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | H x =>
    obtain ⟨z, hz⟩ := x
    have h1 := (QuotientAddGroup.eq_zero_iff _).1 hx
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range] at h1
    obtain ⟨w, hw⟩ := h1
    obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective w
    let c0 : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌ → k := c'
    have hw' : (QuotientAddGroup.mk (cochOf k z) :
        (cochPre (X := X) k (n + 1)).obj (op U) ⧸ locZero k (n + 1) U) =
        QuotientAddGroup.mk ((cochD k n).app (op U) c') := hw.symm
    have hr := (QuotientAddGroup.eq_iff_sub_mem).1 hw'
    let r : (cochPre (X := X) k (n + 1)).obj (op U) := cochOf k z - (cochD k n).app (op U) c'
    let 𝒱 := zeroCover k r
    have hι := isWeak_smallSub (TopCat.of U) 𝒱 (zeroCover_open r) (zeroCover_cov hr)
    let ι := (smallSub 𝒱).ι
    have hb : simpD k _ n (precompK k (ι.app (op ⦋n⦌)) c0) = precompK k (ι.app (op ⦋n + 1⦌)) z := by
      rw [← simpD_naturality]
      funext y
      have := vanish_of_zeroCover r y.1 y.2
      change z y.1 - simpD k _ n c0 y.1 = 0 at this
      exact (sub_eq_zero.1 this).symm
    obtain ⟨c, hc⟩ := small_coboundary hι n z hz _ hb
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
    exact ⟨c, hc⟩

/-- **`Hⁿ⁺¹(Sing U; k) ≃+ Hⁿ⁺¹(Q^•(U))`.** -/
def qCohEquiv (U : Opens X) (n : ℕ) :
    Resolution.concH (fun m => (TopCat.toSSet.obj (TopCat.of U)) _⦋m⦌ → k)
        (simpD k (TopCat.toSSet.obj (TopCat.of U))) (n + 1) ≃+
      Resolution.concH (fun m => (qPre (X := X) k m).obj (op U)) (fun m => ((qD k m).app (op U)).hom) (n + 1) :=
  AddEquiv.ofBijective (qCohMap k U n) ⟨qCohMap_injective k U n, qCohMap_surjective k U n⟩

end top

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
