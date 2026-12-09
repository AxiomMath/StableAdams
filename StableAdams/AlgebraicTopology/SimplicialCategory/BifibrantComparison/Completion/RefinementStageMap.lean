module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.RefinementStage
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of one refinement stage

Maps of stage inputs
(`StIn.Hom`, with identities and composition) induce maps of the new stages
(`StIn.Hom.stMap = Q(D-map)`), compatible with `v*`, `h*` and the comparisons `dᵃ`
(`stMap_vS`, `stMap_hS`, `stMap_d1`, `stMap_d2`), strictly functorial (`stMap_id`,
`stMap_comp`).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

section PfMap

variable {A₀ A₁ B₀ B₁ : M} {f : tens D A₀ K ⟶ A₁} {f' : tens D B₀ K ⟶ B₁}
  (α₀ : A₀ ⟶ B₀) (α₁ : A₁ ⟶ B₁) (hf : f ≫ α₁ = tensMap D α₀ K ≫ f')

/-- The map `P(u) ⟶ P(u')` along `(α₀, α₁, β)`. -/
noncomputable def PfMap {U U' : M} (u : U ⟶ A₁) (u' : U' ⟶ B₁) (β : U ⟶ U')
    (hβ : u ≫ α₁ = β ≫ u') : Pf f u ⟶ Pf f' u' :=
  pullback.map _ _ _ _ α₀ (cotMap D K β) (cotMap D K α₁) (adj_naturality α₀ f f' α₁ hf)
    (by rw [← cotMap_comp', ← cotMap_comp', hβ])

@[reassoc (attr := simp)]
lemma PfMap_fst {U U' : M} (u : U ⟶ A₁) (u' : U' ⟶ B₁) (β : U ⟶ U') (hβ : u ≫ α₁ = β ≫ u') :
    PfMap α₀ α₁ hf u u' β hβ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ α₀ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma PfMap_snd {U U' : M} (u : U ⟶ A₁) (u' : U' ⟶ B₁) (β : U ⟶ U') (hβ : u ≫ α₁ = β ≫ u') :
    PfMap α₀ α₁ hf u u' β hβ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ cotMap D K β :=
  pullback.lift_snd _ _ _

lemma toPf_PfMap {U U' V V' : M} (u : U ⟶ A₁) (u' : U' ⟶ B₁) (β : U ⟶ U')
    (hβ : u ≫ α₁ = β ≫ u') (v : V ⟶ A₀) (h : tens D V K ⟶ U) (hh : h ≫ u = tensMap D v K ≫ f)
    (v' : V' ⟶ B₀) (h' : tens D V' K ⟶ U') (hh' : h' ≫ u' = tensMap D v' K ≫ f')
    (γ : V ⟶ V') (hv : v ≫ α₀ = γ ≫ v') (hh₂ : h ≫ β = tensMap D γ K ≫ h') :
    toPf f u v h hh ≫ PfMap α₀ α₁ hf u u' β hβ = γ ≫ toPf f' u' v' h' hh' := by
  apply pullback.hom_ext
  · rw [Category.assoc, PfMap_fst, toPf_fst_assoc, Category.assoc, toPf_fst, hv]
  · rw [Category.assoc, PfMap_snd, toPf_snd_assoc, Category.assoc, toPf_snd, ← adj_comp, hh₂,
      adj_tens]

lemma piP_PfMap {Us Ua Us' Ua' : M} (us : Us ⟶ A₁) (ua : Ua ⟶ A₁) (c : Us ⟶ Ua)
    (hc : c ≫ ua = us) (us' : Us' ⟶ B₁) (ua' : Ua' ⟶ B₁) (c' : Us' ⟶ Ua')
    (hc' : c' ≫ ua' = us') (βs : Us ⟶ Us') (βa : Ua ⟶ Ua') (hβs : us ≫ α₁ = βs ≫ us')
    (hβa : ua ≫ α₁ = βa ≫ ua') (hcc : c ≫ βa = βs ≫ c') :
    piP f us ua c hc ≫ PfMap α₀ α₁ hf ua ua' βa hβa =
      PfMap α₀ α₁ hf us us' βs hβs ≫ piP f' us' ua' c' hc' := by
  apply pullback.hom_ext
  · simp only [Category.assoc, PfMap_fst, piP_fst, piP_fst_assoc, PfMap_fst]
  · simp only [Category.assoc, PfMap_snd, piP_snd, piP_snd_assoc, PfMap_snd_assoc]
    rw [← cotMap_comp', ← cotMap_comp', hcc]

end PfMap

lemma PfMap_id {A₀ A₁ : M} (f : tens D A₀ K ⟶ A₁) {U : M} (u : U ⟶ A₁) :
    PfMap (𝟙 A₀) (𝟙 A₁) (by rw [Category.comp_id, tensMap_id', Category.id_comp]) u u (𝟙 U)
      (by simp) = 𝟙 (Pf f u) := by
  apply pullback.hom_ext
  · rw [PfMap_fst, Category.comp_id, Category.id_comp]
  · rw [PfMap_snd, cotMap_id', Category.comp_id, Category.id_comp]

lemma PfMap_comp {A₀ A₁ B₀ B₁ C₀ C₁ : M} {f : tens D A₀ K ⟶ A₁} {f' : tens D B₀ K ⟶ B₁}
    {f'' : tens D C₀ K ⟶ C₁} (α₀ : A₀ ⟶ B₀) (α₁ : A₁ ⟶ B₁) (hf : f ≫ α₁ = tensMap D α₀ K ≫ f')
    (α₀' : B₀ ⟶ C₀) (α₁' : B₁ ⟶ C₁) (hf' : f' ≫ α₁' = tensMap D α₀' K ≫ f'')
    {U U' U'' : M} (u : U ⟶ A₁) (u' : U' ⟶ B₁) (u'' : U'' ⟶ C₁) (β : U ⟶ U') (β' : U' ⟶ U'')
    (hβ : u ≫ α₁ = β ≫ u') (hβ' : u' ≫ α₁' = β' ≫ u'') :
    PfMap α₀ α₁ hf u u' β hβ ≫ PfMap α₀' α₁' hf' u' u'' β' hβ' =
      PfMap (α₀ ≫ α₀') (α₁ ≫ α₁')
        (by rw [reassoc_of% hf, hf', ← Category.assoc, ← tensMap_comp']) u u'' (β ≫ β')
        (by rw [reassoc_of% hβ, hβ', Category.assoc]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, PfMap_fst, PfMap_fst_assoc]
  · simp only [Category.assoc, PfMap_snd, PfMap_snd_assoc, cotMap_comp']

namespace StIn

/-- **A map of stage inputs.** -/
structure Hom (X Y : StIn D K) where
  α₀ : X.A₀ ⟶ Y.A₀
  α₁ : X.A₁ ⟶ Y.A₁
  hf : X.f ≫ α₁ = tensMap D α₀ K ≫ Y.f
  βs : X.Us ⟶ Y.Us
  β1 : X.U1 ⟶ Y.U1
  β2 : X.U2 ⟶ Y.U2
  hus : X.us ≫ α₁ = βs ≫ Y.us
  hu1 : X.u1 ≫ α₁ = β1 ≫ Y.u1
  hu2 : X.u2 ≫ α₁ = β2 ≫ Y.u2
  hc1 : X.c1 ≫ β1 = βs ≫ Y.c1
  hc2 : X.c2 ≫ β2 = βs ≫ Y.c2
  γ1 : X.V1 ⟶ Y.V1
  γ2 : X.V2 ⟶ Y.V2
  hv1 : X.v1 ≫ α₀ = γ1 ≫ Y.v1
  hv2 : X.v2 ≫ α₀ = γ2 ≫ Y.v2
  hh1 : X.h1 ≫ β1 = tensMap D γ1 K ≫ Y.h1
  hh2 : X.h2 ≫ β2 = tensMap D γ2 K ≫ Y.h2

variable {X Y Z : StIn D K}

/-- The identity. -/
def Hom.id (X : StIn D K) : Hom X X where
  α₀ := 𝟙 _
  α₁ := 𝟙 _
  hf := by rw [Category.comp_id, tensMap_id', Category.id_comp]
  βs := 𝟙 _
  β1 := 𝟙 _
  β2 := 𝟙 _
  hus := by simp
  hu1 := by simp
  hu2 := by simp
  hc1 := by simp
  hc2 := by simp
  γ1 := 𝟙 _
  γ2 := 𝟙 _
  hv1 := by simp
  hv2 := by simp
  hh1 := by rw [Category.comp_id, tensMap_id', Category.id_comp]
  hh2 := by rw [Category.comp_id, tensMap_id', Category.id_comp]

/-- The composite. -/
def Hom.comp (φ : Hom X Y) (ψ : Hom Y Z) : Hom X Z where
  α₀ := φ.α₀ ≫ ψ.α₀
  α₁ := φ.α₁ ≫ ψ.α₁
  hf := by rw [reassoc_of% φ.hf, ψ.hf, ← Category.assoc, ← tensMap_comp']
  βs := φ.βs ≫ ψ.βs
  β1 := φ.β1 ≫ ψ.β1
  β2 := φ.β2 ≫ ψ.β2
  hus := by rw [reassoc_of% φ.hus, ψ.hus, Category.assoc]
  hu1 := by rw [reassoc_of% φ.hu1, ψ.hu1, Category.assoc]
  hu2 := by rw [reassoc_of% φ.hu2, ψ.hu2, Category.assoc]
  hc1 := by rw [reassoc_of% φ.hc1, ψ.hc1, Category.assoc]
  hc2 := by rw [reassoc_of% φ.hc2, ψ.hc2, Category.assoc]
  γ1 := φ.γ1 ≫ ψ.γ1
  γ2 := φ.γ2 ≫ ψ.γ2
  hv1 := by rw [reassoc_of% φ.hv1, ψ.hv1, Category.assoc]
  hv2 := by rw [reassoc_of% φ.hv2, ψ.hv2, Category.assoc]
  hh1 := by rw [reassoc_of% φ.hh1, ψ.hh1, ← Category.assoc, ← tensMap_comp']
  hh2 := by rw [reassoc_of% φ.hh2, ψ.hh2, ← Category.assoc, ← tensMap_comp']

namespace Hom

variable (φ : Hom X Y)

noncomputable abbrev mS : Pf X.f X.us ⟶ Pf Y.f Y.us := PfMap φ.α₀ φ.α₁ φ.hf _ _ φ.βs φ.hus
noncomputable abbrev m1 : Pf X.f X.u1 ⟶ Pf Y.f Y.u1 := PfMap φ.α₀ φ.α₁ φ.hf _ _ φ.β1 φ.hu1
noncomputable abbrev m2 : Pf X.f X.u2 ⟶ Pf Y.f Y.u2 := PfMap φ.α₀ φ.α₁ φ.hf _ _ φ.β2 φ.hu2

lemma π1_m : X.π1 ≫ φ.m1 = φ.mS ≫ Y.π1 :=
  piP_PfMap φ.α₀ φ.α₁ φ.hf X.us X.u1 X.c1 X.hc1 Y.us Y.u1 Y.c1 Y.hc1 φ.βs φ.β1 φ.hus φ.hu1 φ.hc1
lemma π2_m : X.π2 ≫ φ.m2 = φ.mS ≫ Y.π2 :=
  piP_PfMap φ.α₀ φ.α₁ φ.hf X.us X.u2 X.c2 X.hc2 Y.us Y.u2 Y.c2 Y.hc2 φ.βs φ.β2 φ.hus φ.hu2 φ.hc2
lemma t1_m : X.t1 ≫ φ.m1 = φ.γ1 ≫ Y.t1 :=
  toPf_PfMap φ.α₀ φ.α₁ φ.hf X.u1 Y.u1 φ.β1 φ.hu1 X.v1 X.h1 X.hh1 Y.v1 Y.h1 Y.hh1 φ.γ1 φ.hv1 φ.hh1
lemma t2_m : X.t2 ≫ φ.m2 = φ.γ2 ≫ Y.t2 :=
  toPf_PfMap φ.α₀ φ.α₁ φ.hf X.u2 Y.u2 φ.β2 φ.hu2 X.v2 X.h2 X.hh2 Y.v2 Y.h2 Y.hh2 φ.γ2 φ.hv2 φ.hh2

/-- The map of `P* ×_{P¹} V¹`. -/
noncomputable def mX1 : X.X1 ⟶ Y.X1 :=
  pullback.map _ _ _ _ φ.mS φ.γ1 φ.m1 φ.π1_m φ.t1_m

@[reassoc (attr := simp)]
lemma mX1_fst : φ.mX1 ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.mS := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
lemma mX1_snd : φ.mX1 ≫ pullback.snd _ _ = pullback.snd _ _ ≫ φ.γ1 := pullback.lift_snd _ _ _

/-- **The map of `D`.** -/
noncomputable def mD : X.stD ⟶ Y.stD :=
  pullback.map _ _ _ _ φ.mX1 φ.γ2 φ.m2
    (by rw [Category.assoc, π2_m, ← Category.assoc, ← mX1_fst, Category.assoc]) φ.t2_m

@[reassoc (attr := simp)]
lemma mD_fst : φ.mD ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.mX1 := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
lemma mD_snd : φ.mD ≫ pullback.snd _ _ = pullback.snd _ _ ≫ φ.γ2 := pullback.lift_snd _ _ _

lemma mD_prS : φ.mD ≫ Y.prS = X.prS ≫ φ.mS := by
  simp only [Category.assoc, mD_fst_assoc, mX1_fst]
lemma mD_pr1 : φ.mD ≫ Y.pr1 = X.pr1 ≫ φ.γ1 := by
  simp only [Category.assoc, mD_fst_assoc, mX1_snd]
lemma mD_pr2 : φ.mD ≫ Y.pr2 = X.pr2 ≫ φ.γ2 := mD_snd φ

/-- **The map of new stages** `V*_X ⟶ V*_Y`. -/
noncomputable def stMap : X.stV ⟶ Y.stV := (Q D.factCof).map φ.mD

lemma stMap_q : φ.stMap ≫ Y.qD = X.qD ≫ φ.mD := SimplicialModelFunctionComplex.q_naturality _ _

lemma stMap_vS : φ.stMap ≫ Y.vS = X.vS ≫ φ.α₀ := by
  simp only [vS, reassoc_of% φ.stMap_q, reassoc_of% φ.mD_prS, Category.assoc, PfMap_fst]

lemma stMap_hS : tensMap D φ.stMap K ≫ Y.hS = X.hS ≫ φ.βs := by
  apply adj_injective
  rw [adj_tens, adj_comp, adj_hS, adj_hS]
  simp only [reassoc_of% φ.stMap_q, reassoc_of% φ.mD_prS, Category.assoc, PfMap_snd]

lemma stMap_d1 : φ.stMap ≫ Y.d1 = X.d1 ≫ φ.γ1 := by
  simp only [d1, reassoc_of% φ.stMap_q, φ.mD_pr1, Category.assoc]

lemma stMap_d2 : φ.stMap ≫ Y.d2 = X.d2 ≫ φ.γ2 := by
  simp only [d2, reassoc_of% φ.stMap_q, φ.mD_pr2, Category.assoc]

end Hom

lemma mD_id (X : StIn D K) : (Hom.id X).mD = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Hom.mD_fst, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, Hom.mX1_fst, Hom.mS, Hom.id]
      simp only [PfMap_id, Category.comp_id]
    · rw [Category.assoc, Hom.mX1_snd]
      simp only [Hom.id, Category.comp_id, Category.id_comp]
  · rw [Hom.mD_snd, Category.id_comp]
    change _ ≫ 𝟙 _ = _
    rw [Category.comp_id]

lemma mD_comp (φ : Hom X Y) (ψ : Hom Y Z) : (φ.comp ψ).mD = φ.mD ≫ ψ.mD := by
  apply pullback.hom_ext
  · rw [Hom.mD_fst, Category.assoc, Hom.mD_fst, Hom.mD_fst_assoc]
    apply pullback.hom_ext
    · simp only [Category.assoc, Hom.mX1_fst, Hom.mX1_fst_assoc, Hom.mS]
      rw [PfMap_comp]; rfl
    · simp only [Category.assoc, Hom.mX1_snd, Hom.mX1_snd_assoc]; rfl
  · simp only [Category.assoc, Hom.mD_snd, Hom.mD_snd_assoc]; rfl

/-- Maps of stage inputs are determined by their data. -/
lemma Hom.ext' {φ ψ : Hom X Y} (h₀ : φ.α₀ = ψ.α₀) (h₁ : φ.α₁ = ψ.α₁) (hs : φ.βs = ψ.βs)
    (h1 : φ.β1 = ψ.β1) (h2 : φ.β2 = ψ.β2) (g1 : φ.γ1 = ψ.γ1) (g2 : φ.γ2 = ψ.γ2) : φ = ψ := by
  cases φ; cases ψ
  simp only at h₀ h₁ hs h1 h2 g1 g2
  subst h₀ h₁ hs h1 h2 g1 g2
  rfl

/-- **The stage map preserves identities.** -/
theorem stMap_id (X : StIn D K) : (Hom.id X).stMap = 𝟙 _ := by
  rw [Hom.stMap, mD_id, CategoryTheory.Functor.map_id]

/-- **The stage map preserves composition.** -/
theorem stMap_comp (φ : Hom X Y) (ψ : Hom Y Z) : (φ.comp ψ).stMap = φ.stMap ≫ ψ.stMap := by
  rw [Hom.stMap, mD_comp, CategoryTheory.Functor.map_comp]; rfl

end StIn

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix
