module

public import StableAdams.AlgebraicTopology.Hurewicz.Relative.BoundaryLifting
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.WeakHomotopyEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KeyFacts
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BasepointConjugacy
import StableAdams.AlgebraicTopology.Hurewicz.Relative.SkeletonHomology
import StableAdams.AlgebraicTopology.Hurewicz.Relative.SkeletonLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative Hurewicz: `n`-connected maps of Kan complexes are `n`-connected in homology

For a commutative ring `R : Type u`, `n : ℕ` and a map `a : K ⟶ L` of Kan complexes in `SSet.{u}` (empty
complexes allowed), suppose that `π₀(a)` is surjective, injective when `0 < n`, and that at every vertex `x` of `K`
the map `π_{k+1}(a, x)` is bijective for `k + 1 < n` and surjective for `k + 1 = n`. Then
`SSet.homologyMap a (ModuleCat.of R R) k` is an isomorphism for `k < n` and an epimorphism for `k = n`
(**`piToHomologyConnectivity_explicit`**). There is no connectedness, base point, finiteness, field or nonzero
hypothesis on `R`, and coefficients are arbitrary: the argument works for any object of any abelian category with
coproducts (`homConn_of_conn`).

The argument is simplicial and uses the unnormalized chain complex only through chain maps:

1. `a = i ≫ q` with `i` a monomorphism and `q ∈ I.rlp` (`StableAdams.GammaSpaceHomotopyTheory.KanQuillen` factorization). `q` is a
   simplicial homotopy equivalence (`homotopyEquiv_of_rlp_I`), hence a homology isomorphism, and a weak
   equivalence, so `i` inherits the connectivity data (`conn_of_comp_kanW`).
2. `i = j ≫ p` with `j` anodyne and `p` a Kan fibration. `j` is a simplicial homotopy equivalence
   (`homotopyEquiv_of_anodyne`) and a weak equivalence; the data of `p` at `j x` come from `i`, and they transfer
   to every vertex of the total space by the base-point conjugacy (`degConn_of_kanW`).
3. By the degreewise key lemma, `p` lifts against `∂Δ[d]` for `d ≤ n`. Hence the relative skeleton
   `T = skeletonOfMono i (n + 1)` has a lift `s : T ⟶ E` of its inclusion extending `j`.
4. `T` contains every simplex of dimension `≤ n`, so `H_k(T) → H_k(M)` is an isomorphism for `k < n` and an
   epimorphism for `k = n`. From `s ≫ p = ι_T`, `H(p)` is epi in degrees `≤ n`; from `toSkel ≫ s = j`, `H(toSkel)`
   is split mono. Hence `H(i) = H(j) ≫ H(p)` is epi in degrees `≤ n`, and `H(i) = H(toSkel) ≫ H(ι_T)` is mono in
   degrees `< n`.
-/

open CategoryTheory Limits MorphismProperty MonoidalCategory Simplicial HomotopicalAlgebra Opposite

noncomputable section

universe u v w

namespace StableAdams.ConnectiveComplexKTheory.Connectivity

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-! ### Elementary function facts -/

lemma surjective_of_comp_of_injective {α β γ : Type*} {f : α → β} {g : β → γ}
    (h : Function.Surjective (g ∘ f)) (hg : Function.Injective g) : Function.Surjective f := fun b => by
  obtain ⟨a, ha⟩ := h (g b)
  exact ⟨a, hg ha⟩

lemma injective_of_comp_of_surjective {α β γ : Type*} {f : α → β} {g : β → γ}
    (h : Function.Injective (g ∘ f)) (hf : Function.Surjective f) : Function.Injective g := by
  intro b b' hb
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨a', rfl⟩ := hf b'
  exact congrArg f (h hb)

lemma mapπ₀_comp_eq {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    SSet.mapπ₀ (f ≫ g) = SSet.mapπ₀ g ∘ SSet.mapπ₀ f := funext (SSet.mapπ₀_comp_apply f g)

lemma mapπ_comp_eq {X Y Z : SSet.{u}} [KanComplex X] [KanComplex Y] [KanComplex Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (x : X _⦋0⦌) :
    KanCx.mapπ (n := n) (f ≫ g) (rfl : (f ≫ g).app _ x = _) =
      KanCx.mapπ (n := n) g (rfl : g.app _ (f.app _ x) = _) ∘ KanCx.mapπ (n := n) f (rfl : f.app _ x = _) :=
  funext fun a => (KanCx.mapπ_comp f g rfl rfl a).symm

lemma kanW_of_weq {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) :
    KanW f :=
  (SimplicialModelFunctionComplex.riouW_iff_kanW f).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence f).2 hf)

/-! ### The connectivity data -/

/-- The four connectivity fields of the contract, for `a : K ⟶ L`, at the vertices of `K`. -/
structure Conn {K L : SSet.{u}} [KanComplex K] [KanComplex L] (a : K ⟶ L) (n : ℕ) : Prop where
  surjective_π₀ : Function.Surjective (SSet.mapπ₀ a)
  injective_π₀ : 0 < n → Function.Injective (SSet.mapπ₀ a)
  bijective_π : ∀ (k : ℕ) (x : K _⦋0⦌), k + 1 < n →
    Function.Bijective (KanCx.mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x))
  surjective_π : ∀ (k : ℕ) (x : K _⦋0⦌), k + 1 = n →
    Function.Surjective (KanCx.mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x))

namespace Conn

variable {K L : SSet.{u}} [KanComplex K] [KanComplex L] {a : K ⟶ L} {n : ℕ}

lemma surj (h : Conn a n) (k : ℕ) (x : K _⦋0⦌) (hk : k + 1 ≤ n) :
    Function.Surjective (KanCx.mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x)) := by
  rcases hk.lt_or_eq with hk | hk
  · exact (h.bijective_π k x hk).2
  · exact h.surjective_π k x hk

end Conn

/-- Step 1: a factor `a = i ≫ q` with `q` a weak equivalence inherits the data. -/
lemma conn_of_comp_kanW {K M L : SSet.{u}} [KanComplex K] [KanComplex M] [KanComplex L] {a : K ⟶ L} {n : ℕ}
    (i : K ⟶ M) (q : M ⟶ L) (hq : KanW q) (hfac : i ≫ q = a) (ha : Conn a n) : Conn i n := by
  subst hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact surjective_of_comp_of_injective (by rw [← mapπ₀_comp_eq]; exact ha.surjective_π₀) hq.1.1
  · exact fun hn => Function.Injective.of_comp (by rw [← mapπ₀_comp_eq]; exact ha.injective_π₀ hn)
  · intro k x hk
    have h := ha.bijective_π k x hk
    rw [mapπ_comp_eq] at h
    exact ⟨Function.Injective.of_comp h.1, surjective_of_comp_of_injective h.2 (hq.2 k (i.app _ x)).1⟩
  · intro k x hk
    have h := ha.surjective_π k x hk
    rw [mapπ_comp_eq] at h
    exact surjective_of_comp_of_injective h (hq.2 k (i.app _ x)).1

/-- Step 2: for `i = j ≫ p` with `j` a weak equivalence, `p` has the degreewise data at every vertex. -/
lemma degConn_of_kanW {K E M : SSet.{u}} [KanComplex K] [KanComplex E] [KanComplex M] {i : K ⟶ M} {n : ℕ}
    (j : K ⟶ E) (p : E ⟶ M) (hj : KanW j) (hfac : j ≫ p = i) (hi : Conn i n) : DegConn p n := by
  subst hfac
  have hcomp : ∀ k (x : K _⦋0⦌), KanCx.mapπ (n := k) (j ≫ p) (rfl : (j ≫ p).app _ x = _) =
      KanCx.mapπ (n := k) p (rfl : p.app _ (j.app _ x) = _) ∘ KanCx.mapπ (n := k) j (rfl : j.app _ x = _) :=
    fun k x => mapπ_comp_eq j p k x
  have hcomp₀ := mapπ₀_comp_eq j p
  have hvert : ∀ e : E _⦋0⦌, ∃ x : K _⦋0⦌, π₀.mk (j.app _ x) = π₀.mk e := fun e => by
    obtain ⟨c, hc⟩ := hj.1.2 (π₀.mk e)
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact ⟨x, by rw [← hc, SSet.mapπ₀_mk]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Function.Surjective.of_comp (g := SSet.mapπ₀ j) (by rw [← hcomp₀]; exact hi.surjective_π₀)
  · exact fun hn => injective_of_comp_of_surjective (by rw [← hcomp₀]; exact hi.injective_π₀ hn) hj.1.2
  · intro k e hk
    obtain ⟨x, hx⟩ := hvert e
    refine surjective_mapπ_of_π₀ p (k + 1) hx ?_
    have h := hi.surj k x hk
    rw [hcomp] at h
    exact Function.Surjective.of_comp h
  · intro k e hk
    obtain ⟨x, hx⟩ := hvert e
    refine injective_mapπ_of_π₀ p (k + 1) hx ?_
    have h := (hi.bijective_π k x hk).1
    rw [hcomp] at h
    exact injective_of_comp_of_surjective h (hj.2 k x).2

/-! ### Simplicial homotopy equivalences -/

section HomotopyEquiv

variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- A simplicial homotopy from `H : X ⊗ Δ[1] ⟶ Y` inducing `f` and `g`. -/
def mkHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y} (H : X ⊗ (Δ[1] : SSet.{u}) ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) : SSet.Homotopy f g where
  h := H
  h₀ := h₀
  h₁ := h₁
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

/-- A simplicial homotopy equivalence is a homology isomorphism (homotopy invariance). -/
theorem isIso_homologyMap_of_homotopyEquiv {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : SSet.Homotopy (f ≫ g) (𝟙 X)) (h₂ : SSet.Homotopy (g ≫ f) (𝟙 Y)) (k : ℕ) :
    IsIso (SSet.homologyMap f R k) := by
  have e₁ := SSet.Homotopy.congr_homologyMap h₁ R k
  have e₂ := SSet.Homotopy.congr_homologyMap h₂ R k
  rw [SSet.homologyMap_comp, SSet.homologyMap_id] at e₁ e₂
  exact ⟨SSet.homologyMap g R k, e₁, e₂⟩

/-- An anodyne extension between Kan complexes is a simplicial homotopy equivalence. -/
theorem homotopyEquiv_of_anodyne {K E : SSet.{u}} [KanComplex K] [KanComplex E] (j : K ⟶ E)
    (hj : anodyneExtensions j) :
    ∃ ρ : E ⟶ K, Nonempty (SSet.Homotopy (j ≫ ρ) (𝟙 K)) ∧ Nonempty (SSet.Homotopy (ρ ≫ j) (𝟙 E)) := by
  have : Mono j := anodyneExtensions_le_monomorphisms _ hj
  obtain ⟨ρ, hρ⟩ := exists_ext hj (𝟙 K)
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_of_eq hj (ρ ≫ j) (𝟙 E) (by rw [reassoc_of% hρ, Category.comp_id])
  refine ⟨ρ, ⟨?_⟩, ⟨mkHomotopy H h₀ h₁⟩⟩
  rw [hρ]
  exact RelativeMorphism.Homotopy.refl _

/-- Two maps into the source of `q` with equal images, homotopic over the base when `q` lifts against the
monomorphism `B ⊗ ∂Δ[1] ⟶ B ⊗ Δ[1]` (empty-source `cylUnion`). -/
lemma exists_homotopy_over {B Z W : SSet.{u}} (q : Z ⟶ W) (hq : I.rlp q) (G₀ G₁ : B ⟶ Z) (h : G₀ ≫ q = G₁ ≫ q) :
    ∃ H : B ⊗ Δ[1] ⟶ Z, ι₀ ≫ H = G₀ ∧ ι₁ ≫ H = G₁ := by
  let i := (⊥ : B.Subcomplex).ι
  have hi : i ≫ G₀ = i ≫ G₁ := by ext _ ⟨_, ⟨⟩⟩
  rw [← rlp_monomorphisms] at hq
  have := hq _ (monomorphisms.infer_property (cylUnion i).ι)
  have sq : CommSq (cylUnionDesc G₀ G₁ hi) (cylUnion i).ι q (CartesianMonoidalCategory.fst _ _ ≫ G₀ ≫ q) := ⟨by
    ext n z
    change q.app n ((cylUnionDesc G₀ G₁ hi).app n z) = q.app n (G₀.app n z.1.1)
    rw [cylUnionDesc_app]
    split_ifs
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h n) z.1.1).symm
    · rfl⟩
  refine ⟨sq.lift, ?_, ?_⟩
  · ext n x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, mem_cylUnion_ι 0 x⟩
    exact this.trans ((cylUnionDesc_app G₀ G₁ hi n ⟨_, mem_cylUnion_ι 0 x⟩).trans
      (ite_eq_right (fun h' => (by decide : ¬ ((0 : Fin 2) = 1)) h')))
  · ext n x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨_, mem_cylUnion_ι 1 x⟩
    exact this.trans ((cylUnionDesc_app G₀ G₁ hi n ⟨_, mem_cylUnion_ι 1 x⟩).trans (ite_eq_left rfl))

/-- A map with the right lifting property against all boundary inclusions is a simplicial homotopy
equivalence. -/
theorem homotopyEquiv_of_rlp_I {M L : SSet.{u}} (q : M ⟶ L) (hq : I.rlp q) :
    ∃ σ : L ⟶ M, Nonempty (SSet.Homotopy (q ≫ σ) (𝟙 M)) ∧ Nonempty (SSet.Homotopy (σ ≫ q) (𝟙 L)) := by
  have hq' := hq
  rw [← rlp_monomorphisms] at hq'
  have := hq' _ (monomorphisms.infer_property (⊥ : L.Subcomplex).ι)
  have sq : CommSq (Subcomplex.isInitialBot.to M) (⊥ : L.Subcomplex).ι q (𝟙 L) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hσ : sq.lift ≫ q = 𝟙 L := sq.fac_right
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_over q hq (q ≫ sq.lift) (𝟙 M) (by rw [Category.assoc, hσ]; rfl)
  refine ⟨sq.lift, ⟨mkHomotopy H h₀ h₁⟩, ⟨?_⟩⟩
  rw [hσ]
  exact RelativeMorphism.Homotopy.refl _

end HomotopyEquiv

/-! ### The mono case and the general case -/

section Main

variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- **The monomorphism case.** -/
theorem homConn_of_mono {K M : SSet.{u}} [KanComplex K] [KanComplex M] (i : K ⟶ M) [Mono i] (n : ℕ)
    (hi : Conn i n) :
    (∀ k < n, IsIso (SSet.homologyMap i R k)) ∧ Epi (SSet.homologyMap i R n) := by
  let F := (functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).factorizationData i
  have : Fibration F.p := (fibration_iff _).2 F.hp
  have : KanComplex F.Z := isFibrant_of_fibration F.p
  have : Mono F.i := anodyneExtensions_le_monomorphisms _ F.hi
  have hjW : KanW F.i := kanW_of_weq _ (anodyneExtensions_le_weakEquivalences _ F.hi)
  have hp : DegConn F.p n := degConn_of_kanW F.i F.p hjW F.fac hi
  obtain ⟨s, hs, hsj⟩ := exists_skeletonOfMono_lift (i := i) F.i F.fac (n + 1)
    (fun d hd => hasLiftingProperty_boundary hp (Nat.le_of_lt_succ hd))
  obtain ⟨ρ, ⟨h₁⟩, ⟨h₂⟩⟩ := homotopyEquiv_of_anodyne F.i F.hi
  have hj : ∀ k, IsIso (SSet.homologyMap F.i R k) := isIso_homologyMap_of_homotopyEquiv R F.i ρ h₁ h₂
  have hiFac : ∀ k, SSet.homologyMap i R k = SSet.homologyMap F.i R k ≫ SSet.homologyMap F.p R k := fun k => by
    rw [← SSet.homologyMap_comp, F.fac]
  have hpS : ∀ k, SSet.homologyMap s R k ≫ SSet.homologyMap F.p R k =
      SSet.homologyMap (skeletonOfMono i (n + 1)).ι R k := fun k => by rw [← SSet.homologyMap_comp, hs]
  have hSkel : ∀ k, SSet.homologyMap (toSkel i (n + 1)) R k ≫ SSet.homologyMap s R k =
      SSet.homologyMap F.i R k := fun k => by rw [← SSet.homologyMap_comp, hsj]
  have hiSkel : ∀ k, SSet.homologyMap i R k =
      SSet.homologyMap (toSkel i (n + 1)) R k ≫ SSet.homologyMap (skeletonOfMono i (n + 1)).ι R k := fun k => by
    rw [← SSet.homologyMap_comp, toSkel_ι]
  have hepi : ∀ k, Epi (SSet.homologyMap (skeletonOfMono i (n + 1)).ι R k) →
      Epi (SSet.homologyMap i R k) := fun k hk => by
    have : Epi (SSet.homologyMap s R k ≫ SSet.homologyMap F.p R k) := by rw [hpS]; exact hk
    have : Epi (SSet.homologyMap F.p R k) := epi_of_epi (SSet.homologyMap s R k) _
    rw [hiFac]
    infer_instance
  refine ⟨fun k hk => ?_, hepi n (epi_homologyMap_skeletonOfMono R i n)⟩
  have hT := isIso_homologyMap_skeletonOfMono R i n k hk
  have : Epi (SSet.homologyMap i R k) := hepi k inferInstance
  have : Mono (SSet.homologyMap (toSkel i (n + 1)) R k) := by
    have : Mono (SSet.homologyMap (toSkel i (n + 1)) R k ≫ SSet.homologyMap s R k) := by
      rw [hSkel]; infer_instance
    exact mono_of_mono _ (SSet.homologyMap s R k)
  have : Mono (SSet.homologyMap i R k) := by rw [hiSkel]; infer_instance
  exact isIso_of_mono_of_epi _

/-- **The general case**, for coefficients in any object of an abelian category with coproducts. -/
theorem homConn_of_conn {K L : SSet.{u}} [KanComplex K] [KanComplex L] (a : K ⟶ L) (n : ℕ) (ha : Conn a n) :
    (∀ k < n, IsIso (SSet.homologyMap a R k)) ∧ Epi (SSet.homologyMap a R n) := by
  let F := (functorialFactorizationData (cofibrations SSet.{u}) I.{u}.rlp).factorizationData a
  have : Mono F.i := (cofibration_iff _).1 ((HomotopicalAlgebra.cofibration_iff _).2 F.hi)
  have : Fibration F.p := (fibration_iff _).2 (rlp_I_le_rlp_J _ F.hp)
  have : KanComplex F.Z := isFibrant_of_fibration F.p
  have hqW : KanW F.p := kanW_of_weq _ (rlp_I_le_weakEquivalences _ F.hp)
  obtain ⟨hiso, hepi⟩ := homConn_of_mono R F.i n (conn_of_comp_kanW F.i F.p hqW F.fac ha)
  obtain ⟨σ, ⟨h₁⟩, ⟨h₂⟩⟩ := homotopyEquiv_of_rlp_I F.p F.hp
  have hq : ∀ k, IsIso (SSet.homologyMap F.p R k) := isIso_homologyMap_of_homotopyEquiv R F.p σ h₁ h₂
  have hfac : ∀ k, SSet.homologyMap a R k = SSet.homologyMap F.i R k ≫ SSet.homologyMap F.p R k := fun k => by
    rw [← SSet.homologyMap_comp, F.fac]
  refine ⟨fun k hk => ?_, ?_⟩
  · have := hiso k hk
    rw [hfac]
    infer_instance
  · rw [hfac]
    infer_instance

/-- **Relative Hurewicz for Kan complexes, expanded contract form.** -/
theorem piToHomologyConnectivity_explicit (R : Type u) [CommRing R] (n : ℕ) {K L : SSet.{u}} [KanComplex K]
    [KanComplex L] (a : K ⟶ L)
    (h₀s : Function.Surjective (SSet.mapπ₀ a))
    (h₀i : 0 < n → Function.Injective (SSet.mapπ₀ a))
    (hπi : ∀ (k : ℕ) (x : K _⦋0⦌), k + 1 < n →
      Function.Bijective (StableAdams.GammaSpaceHomotopyTheory.KanCx.mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x)))
    (hπs : ∀ (k : ℕ) (x : K _⦋0⦌), k + 1 = n →
      Function.Surjective (StableAdams.GammaSpaceHomotopyTheory.KanCx.mapπ (n := k + 1) a (rfl : a.app _ x = a.app _ x))) :
    (∀ k < n, IsIso (SSet.homologyMap a (ModuleCat.of R R) k)) ∧
      Epi (SSet.homologyMap a (ModuleCat.of R R) n) :=
  homConn_of_conn (ModuleCat.of R R) a n ⟨h₀s, h₀i, hπi, hπs⟩

end Main

end StableAdams.ConnectiveComplexKTheory.Connectivity

namespace StableAdams.ConnectiveComplexKTheory.Connectivity

open SSet StableAdams.GammaSpaceHomotopyTheory

/-- A weak equivalence of Kan complexes (`KanW`) is connected in every degree. -/
theorem conn_of_kanW {K L : SSet.{u}} [KanComplex K] [KanComplex L] (a : K ⟶ L) (ha : KanW a) (n : ℕ) :
    Conn a n :=
  ⟨ha.1.2, fun _ => ha.1.1, fun k x _ => ha.2 k x, fun k x _ => (ha.2 k x).2⟩

/-- **Corollary**: a `π`-bijective map of Kan complexes is a homology isomorphism in every degree, with
coefficients in any object of any abelian category with coproducts. -/
theorem isIso_homologyMap_of_kanW {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C] (R : C)
    {K L : SSet.{u}} [KanComplex K] [KanComplex L] (a : K ⟶ L) (ha : KanW a) (k : ℕ) :
    IsIso (SSet.homologyMap a R k) :=
  (homConn_of_conn R a (k + 1) (conn_of_kanW a ha (k + 1))).1 k (Nat.lt_succ_self k)

end StableAdams.ConnectiveComplexKTheory.Connectivity
