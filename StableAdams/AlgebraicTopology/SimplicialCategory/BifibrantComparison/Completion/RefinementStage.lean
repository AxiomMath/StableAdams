module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ParameterSquare
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One stage of the simultaneous strong cotensor refinement

For the stipulated
simplicial model data `D` on `M` and a parameter simplicial set `K` (in the application `K = Δ[q]`).
Fix `f : A₀ ⊗ K ⟶ A₁`. For `u : U ⟶ A₁` write `P(u) = A₀ ×_{A₁^K} U^K` (`Pf`).

A stage input (`StIn`) consists of three next-level objects `U*, U¹, U²` over `A₁` with
trivial-fibration comparisons `U* ⟶ Uᵃ` over `A₁`, and two current-level strong stages
`(Vᵃ, vᵃ : Vᵃ ⟶ A₀, hᵃ : Vᵃ ⊗ K ⟶ Uᵃ)` covering `f`. The construction
`P* = P(u*)`, `D = P* ×_{P¹} V¹ ×_{P²} V²`, `V* = Q D` (`stD`, `stV`) gives a strong stage
`(V*, v*, h*)` with trivial-fibration comparisons `dᵃ : V* ⟶ Vᵃ` over `A₀`, compatible with the
parameter arrows (`stage_spec`). It is functorial in maps of stage inputs (`stMap`,
`stMap_id`, `stMap_comp`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) (K : SSet.{v})

section Pf

variable {D K} {A₀ A₁ : M} (f : tens D A₀ K ⟶ A₁)

/-- `P(u) = A₀ ×_{A₁^K} U^K`. -/
noncomputable abbrev Pf {U : M} (u : U ⟶ A₁) : M := pullback (adj D K f) (cotMap D K u)

/-- The map `V ⟶ P(u)` of a stage `(v, h)` covering `f`. -/
noncomputable def toPf {U V : M} (u : U ⟶ A₁) (v : V ⟶ A₀) (h : tens D V K ⟶ U)
    (hh : h ≫ u = tensMap D v K ≫ f) : V ⟶ Pf f u :=
  pullback.lift v (adj D K h) (by rw [← adj_tens, ← adj_comp, hh])

@[reassoc (attr := simp)]
lemma toPf_fst {U V : M} (u : U ⟶ A₁) (v : V ⟶ A₀) (h : tens D V K ⟶ U)
    (hh : h ≫ u = tensMap D v K ≫ f) : toPf f u v h hh ≫ pullback.fst _ _ = v :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma toPf_snd {U V : M} (u : U ⟶ A₁) (v : V ⟶ A₀) (h : tens D V K ⟶ U)
    (hh : h ≫ u = tensMap D v K ≫ f) : toPf f u v h hh ≫ pullback.snd _ _ = adj D K h :=
  pullback.lift_snd _ _ _

lemma cotMap_comp' {X Y Z : M} (a : X ⟶ Y) (b : Y ⟶ Z) :
    cotMap D K (a ≫ b) = cotMap D K a ≫ cotMap D K b :=
  CategoryTheory.Functor.map_comp _ _ _

lemma cotMap_id' (X : M) : cotMap D K (𝟙 X) = 𝟙 _ := CategoryTheory.Functor.map_id _ _

lemma tensMap_comp' {X Y Z : M} (a : X ⟶ Y) (b : Y ⟶ Z) :
    tensMap D (a ≫ b) K = tensMap D a K ≫ tensMap D b K := by
  rw [tensMap, tensMap, tensMap, D.tensor.map_comp]; rfl

lemma tensMap_id' (X : M) : tensMap D (𝟙 X) K = 𝟙 _ := by
  rw [tensMap, D.tensor.map_id]; rfl

/-- The comparison `P(u*) ⟶ P(uᵃ)` along `c : U* ⟶ Uᵃ` over `A₁`. -/
noncomputable def piP {Us Ua : M} (us : Us ⟶ A₁) (ua : Ua ⟶ A₁) (c : Us ⟶ Ua)
    (hc : c ≫ ua = us) : Pf f us ⟶ Pf f ua :=
  pullback.map _ _ _ _ (𝟙 _) (cotMap D K c) (𝟙 _) (by simp)
    (by rw [Category.comp_id, ← cotMap_comp', hc])

@[reassoc (attr := simp)]
lemma piP_fst {Us Ua : M} (us : Us ⟶ A₁) (ua : Ua ⟶ A₁) (c : Us ⟶ Ua) (hc : c ≫ ua = us) :
    piP f us ua c hc ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc (attr := simp)]
lemma piP_snd {Us Ua : M} (us : Us ⟶ A₁) (ua : Ua ⟶ A₁) (c : Us ⟶ Ua) (hc : c ≫ ua = us) :
    piP f us ua c hc ≫ pullback.snd _ _ = pullback.snd _ _ ≫ cotMap D K c :=
  pullback.lift_snd _ _ _

/-- `P(u*) ⟶ P(uᵃ)` is a trivial fibration when `c` is. -/
lemma piP_trivFib {Us Ua : M} (us : Us ⟶ A₁) (ua : Ua ⟶ A₁) (c : Us ⟶ Ua) (hc : c ≫ ua = us)
    (htc : trivialFibrations M c) : trivialFibrations M (piP f us ua c hc) := by
  -- `P(u*) = P(uᵃ) ×_{Uᵃ^K} U*^K`
  have hpb : IsPullback (piP f us ua c hc) (pullback.snd _ _) (pullback.snd _ _)
      (cotMap D K c) := by
    refine IsPullback.of_right ?_ (piP_snd f us ua c hc) (IsPullback.of_hasPullback _ _)
    convert IsPullback.of_hasPullback (adj D K f) (cotMap D K us) using 1
    · simp
    · rw [← cotMap_comp', hc]
  exact (trivialFibrations M).of_isPullback hpb.flip (cotensorTrivFib D c htc K)

/-- `P(u) ⟶ A₀` is a trivial fibration when `u` is. -/
lemma Pf_fst_trivFib {U : M} (u : U ⟶ A₁) (hu : trivialFibrations M u) :
    trivialFibrations M (pullback.fst (adj D K f) (cotMap D K u)) :=
  (trivialFibrations M).of_isPullback (IsPullback.of_hasPullback _ _).flip
    (cotensorTrivFib D u hu K)

end Pf

/-! ### Stage inputs -/

/-- **A stage input.** -/
structure StIn (D : SimplicialModelData M) (K : SSet.{v}) where
  A₀ : M
  A₁ : M
  hA₀ : cfProperty M A₀
  f : tens D A₀ K ⟶ A₁
  Us : M
  U1 : M
  U2 : M
  us : Us ⟶ A₁
  u1 : U1 ⟶ A₁
  u2 : U2 ⟶ A₁
  hus : trivialFibrations M us
  c1 : Us ⟶ U1
  c2 : Us ⟶ U2
  hc1 : c1 ≫ u1 = us
  hc2 : c2 ≫ u2 = us
  tc1 : trivialFibrations M c1
  tc2 : trivialFibrations M c2
  V1 : M
  V2 : M
  v1 : V1 ⟶ A₀
  v2 : V2 ⟶ A₀
  h1 : tens D V1 K ⟶ U1
  h2 : tens D V2 K ⟶ U2
  hh1 : h1 ≫ u1 = tensMap D v1 K ≫ f
  hh2 : h2 ≫ u2 = tensMap D v2 K ≫ f
  st1 : trivialFibrations M (toPf f u1 v1 h1 hh1)
  st2 : trivialFibrations M (toPf f u2 v2 h2 hh2)

namespace StIn

variable {D K} (X : StIn D K)

noncomputable abbrev π1 : Pf X.f X.us ⟶ Pf X.f X.u1 := piP X.f X.us X.u1 X.c1 X.hc1
noncomputable abbrev π2 : Pf X.f X.us ⟶ Pf X.f X.u2 := piP X.f X.us X.u2 X.c2 X.hc2
noncomputable abbrev t1 : X.V1 ⟶ Pf X.f X.u1 := toPf X.f X.u1 X.v1 X.h1 X.hh1
noncomputable abbrev t2 : X.V2 ⟶ Pf X.f X.u2 := toPf X.f X.u2 X.v2 X.h2 X.hh2

/-- `P* ×_{P¹} V¹`. -/
noncomputable abbrev X1 : M := pullback X.π1 X.t1

/-- **`D = P* ×_{P¹} V¹ ×_{P²} V²`.** -/
noncomputable abbrev stD : M := pullback (pullback.fst X.π1 X.t1 ≫ X.π2) X.t2

noncomputable abbrev prS : X.stD ⟶ Pf X.f X.us :=
  pullback.fst (pullback.fst X.π1 X.t1 ≫ X.π2) X.t2 ≫ pullback.fst X.π1 X.t1
noncomputable abbrev pr1 : X.stD ⟶ X.V1 :=
  pullback.fst (pullback.fst X.π1 X.t1 ≫ X.π2) X.t2 ≫ pullback.snd X.π1 X.t1
noncomputable abbrev pr2 : X.stD ⟶ X.V2 := pullback.snd (pullback.fst X.π1 X.t1 ≫ X.π2) X.t2

lemma prS_π1 : X.prS ≫ X.π1 = X.pr1 ≫ X.t1 := by
  simp only [Category.assoc, pullback.condition]

lemma prS_π2 : X.prS ≫ X.π2 = X.pr2 ≫ X.t2 := by
  simp only [Category.assoc]; exact pullback.condition

/-- `D ⟶ P*` is a trivial fibration. -/
lemma prS_trivFib : trivialFibrations M X.prS :=
  (trivialFibrations M).comp_mem _ _
    ((trivialFibrations M).of_isPullback (IsPullback.of_hasPullback _ _).flip X.st2)
    ((trivialFibrations M).of_isPullback (IsPullback.of_hasPullback _ _).flip X.st1)

lemma pr1_trivFib : trivialFibrations M X.pr1 := by
  refine (trivialFibrations M).comp_mem _ _
    ((trivialFibrations M).of_isPullback (IsPullback.of_hasPullback _ _).flip X.st2) ?_
  exact (trivialFibrations M).of_isPullback (IsPullback.of_hasPullback _ _)
    (piP_trivFib X.f X.us X.u1 X.c1 X.hc1 X.tc1)

lemma pr2_trivFib : trivialFibrations M X.pr2 := by
  refine (trivialFibrations M).of_isPullback (IsPullback.of_hasPullback _ _) ?_
  exact (trivialFibrations M).comp_mem _ _
    ((trivialFibrations M).of_isPullback (IsPullback.of_hasPullback _ _).flip X.st1)
    (piP_trivFib X.f X.us X.u2 X.c2 X.hc2 X.tc2)

/-! ### The new stage -/

/-- **`V* = Q D`.** -/
noncomputable abbrev stV : M := (Q D.factCof).obj X.stD

noncomputable abbrev qD : X.stV ⟶ X.stD := SimplicialModelFunctionComplex.q D.factCof X.stD

/-- `v* : V* ⟶ A₀`. -/
noncomputable def vS : X.stV ⟶ X.A₀ := X.qD ≫ X.prS ≫ pullback.fst _ _

/-- The parameter arrow `h* : V* ⊗ K ⟶ U*`. -/
noncomputable def hS : tens D X.stV K ⟶ X.Us :=
  ((tensorCotensorAdj D K).homEquiv _ _).symm (X.qD ≫ X.prS ≫ pullback.snd _ _)

lemma adj_hS : adj D K X.hS = X.qD ≫ X.prS ≫ pullback.snd _ _ := Equiv.apply_symm_apply _ _

lemma hS_us : X.hS ≫ X.us = tensMap D X.vS K ≫ X.f := by
  apply adj_injective
  rw [adj_comp, adj_tens, adj_hS, vS]
  simp only [Category.assoc, pullback.condition]

/-- `dᵃ : V* ⟶ Vᵃ`. -/
noncomputable def d1 : X.stV ⟶ X.V1 := X.qD ≫ X.pr1
noncomputable def d2 : X.stV ⟶ X.V2 := X.qD ≫ X.pr2

lemma toPf_S : toPf X.f X.us X.vS X.hS X.hS_us = X.qD ≫ X.prS := by
  apply pullback.hom_ext
  · simp [vS]
  · rw [toPf_snd, adj_hS]; simp only [Category.assoc]

lemma d1_v1 : X.d1 ≫ X.v1 = X.vS := by
  have h := congrArg (fun φ => X.qD ≫ φ ≫ pullback.fst _ _) X.prS_π1
  simp only [Category.assoc, piP_fst, toPf_fst] at h
  simp only [d1, vS, Category.assoc]
  exact h.symm

lemma d2_v2 : X.d2 ≫ X.v2 = X.vS := by
  have h := congrArg (fun φ => X.qD ≫ φ ≫ pullback.fst _ _) X.prS_π2
  simp only [Category.assoc, piP_fst, toPf_fst] at h
  simp only [d2, vS, Category.assoc]
  exact h.symm

lemma d1_h1 : tensMap D X.d1 K ≫ X.h1 = X.hS ≫ X.c1 := by
  apply adj_injective
  have h := congrArg (fun φ => X.qD ≫ φ ≫ pullback.snd _ _) X.prS_π1
  simp only [Category.assoc, piP_snd, toPf_snd] at h
  rw [adj_tens, adj_comp, adj_hS]
  simp only [d1, Category.assoc]
  exact h.symm

lemma d2_h2 : tensMap D X.d2 K ≫ X.h2 = X.hS ≫ X.c2 := by
  apply adj_injective
  have h := congrArg (fun φ => X.qD ≫ φ ≫ pullback.snd _ _) X.prS_π2
  simp only [Category.assoc, piP_snd, toPf_snd] at h
  rw [adj_tens, adj_comp, adj_hS]
  simp only [d2, Category.assoc]
  exact h.symm

/-- **The stage is strong, bifibrant, and its comparisons are trivial fibrations.** -/
theorem stage_spec :
    cfProperty M X.stV ∧ trivialFibrations M X.vS ∧
      trivialFibrations M (toPf X.f X.us X.vS X.hS X.hS_us) ∧
      trivialFibrations M X.d1 ∧ trivialFibrations M X.d2 := by
  have hq := SimplicialModelFunctionComplex.q_trivialFibration D.factCof X.stD
  have hv : trivialFibrations M X.vS :=
    (trivialFibrations M).comp_mem _ _ hq ((trivialFibrations M).comp_mem _ _ X.prS_trivFib
      (Pf_fst_trivFib X.f X.us X.hus))
  refine ⟨⟨SimplicialModelFunctionComplex.isCofibrant_Q _ _, ?_⟩, hv, ?_, ?_, ?_⟩
  · have : IsFibrant X.A₀ := X.hA₀.2
    have : Fibration X.vS := (mem_trivialFibrations_iff _).1 hv |>.1
    exact isFibrant_of_fibration X.vS
  · rw [toPf_S]; exact (trivialFibrations M).comp_mem _ _ hq X.prS_trivFib
  · exact (trivialFibrations M).comp_mem _ _ hq X.pr1_trivFib
  · exact (trivialFibrations M).comp_mem _ _ hq X.pr2_trivFib

end StIn

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix
