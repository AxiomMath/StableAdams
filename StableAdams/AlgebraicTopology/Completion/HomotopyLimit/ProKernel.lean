module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.Kernel
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercoverCech
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.FiniteType
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.AffineStage
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ResolutionStageFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pro-long-exact sequence of an objectwise surjective map of diagrams

For `β : F ⟶ G` of diagrams `I ⥤ SimplicialObject (ModuleCat R)` write `H_n` for the homology of
the normalized Moore complex.

* `ProKerZero β n`: the pro-kernel of `H_n(β)` vanishes: for every `i` there is `g : i' ⟶ i` such
  that every class of `H_n(F i')` killed by `β` dies in `H_n(F i)`.
* `ProCokerZero β n`: the pro-cokernel vanishes: for every `i` there is `g : i' ⟶ i` such that the
  image in `H_n(G i)` of every class of `H_n(G i')` comes from `H_n(F i)`.
* `ProZero K n`: `H_n(K)` is pro-zero.
* **`proZero_kerDiag`**: if `β` is objectwise surjective, `ProKerZero β n` and
  `ProCokerZero β (n + 1)` imply that `H_n` of the kernel diagram `kerDiag β` is pro-zero (the
  connecting argument of the long exact sequence, carried through two refinements, with
  normalized-chain lifting along the Kan fibration `β`).

* `proZero_kerDiag_of_proIso`, `rhoKernel_proZero`, `compMidKernel_proZero`: all degrees, and the
  actual `ρ`/`compMid` stage maps (objectwise surjective by `ActualFibre`).

These are the pro-homology input conditions for the kernel premise of `holim_isWeak_iff_kernel`.
They are not claimed for the actual stage maps here.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
  SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel ModuleHomology

variable {R : Type u} [Ring R]

lemma cls_zero' {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{w} R) c) (j : ι)
    (h : (K.d j (c.next j)).hom 0 = 0) : cls K j 0 h = 0 := by
  have : (⟨0, LinearMap.mem_ker.2 h⟩ : LinearMap.ker (K.sc j).g.hom) = 0 := rfl
  unfold cls
  erw [this, map_zero]

lemma clsOf_zero (G : SimplicialObject (ModuleCat.{w} R)) (n : ℕ) :
    clsOf G 0 (zero_cyc G n) = 0 := by
  unfold clsOf
  rw [cls_congr (moore G) (n + 1) ((mc_eq_iff G 0 _ 0).2 (map_zero _).symm) _
    (by rw [map_zero])]
  exact cls_zero' _ _ _

lemma clsOf₀_zero (G : SimplicialObject (ModuleCat.{w} R)) : clsOf₀ G 0 = 0 := by
  unfold clsOf₀
  rw [cls_congr (moore G) 0 ((mc₀_eq_iff G 0 0).2 (map_zero _).symm) _ (by rw [map_zero])]
  exact cls_zero' _ _ _

variable {I : Type u₁} [Category.{v₁} I]

/-- The map on `H_n` induced by a map of simplicial modules. -/
abbrev Hm {A B : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B) (n : ℕ) :
    (moore A).homology n →ₗ[R] (moore B).homology n :=
  (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{w} R)).map f) n).hom

/-- **The pro-kernel of `H_n(β)` vanishes.** -/
def ProKerZero {F G : I ⥤ SimplicialObject (ModuleCat.{w} R)} (β : F ⟶ G) (n : ℕ) : Prop :=
  ∀ i : I, ∃ (i' : I) (g : i' ⟶ i), ∀ c : (moore (F.obj i')).homology n,
    Hm (β.app i') n c = 0 → Hm (F.map g) n c = 0

/-- **The pro-cokernel of `H_n(β)` vanishes.** -/
def ProCokerZero {F G : I ⥤ SimplicialObject (ModuleCat.{w} R)} (β : F ⟶ G) (n : ℕ) : Prop :=
  ∀ i : I, ∃ (i' : I) (g : i' ⟶ i), ∀ d : (moore (G.obj i')).homology n,
    ∃ c : (moore (F.obj i)).homology n, Hm (β.app i) n c = Hm (G.map g) n d

/-- **`H_n` of a diagram is pro-zero.** -/
def ProZero (K : I ⥤ SimplicialObject (ModuleCat.{w} R)) (n : ℕ) : Prop :=
  ∀ i : I, ∃ (i' : I) (g : i' ⟶ i), ∀ c : (moore (K.obj i')).homology n, Hm (K.map g) n c = 0

variable {F G : I ⥤ SimplicialObject (ModuleCat.{w} R)} (β : F ⟶ G)

lemma map_apply_val {i i' : I} (g : i' ⟶ i) (m : SimplexCategoryᵒᵖ) (y : ((kerDiag β).obj i').obj m) :
    ((((kerDiag β).map g).app m).hom y).1 = ((F.map g).app m).hom y.1 := rfl

/-- **The pro-long-exact sequence**: pro-vanishing of the kernel of `H_n(β)` and of the cokernel of
`H_{n+1}(β)` give pro-vanishing of `H_n` of the kernel diagram. -/
theorem proZero_kerDiag (hβ : ∀ i m, Function.Surjective ((β.app i).app m).hom) (n : ℕ)
    (hk : ProKerZero β n) (hc : ProCokerZero β (n + 1)) : ProZero (kerDiag β) n := by
  intro i
  obtain ⟨i₁, g₁, hg₁⟩ := hc i
  obtain ⟨i₂, g₂, hg₂⟩ := hk i₁
  have hfib : ∀ j, Fibration (Umap (β.app j)) := fun j => fibration_of_surjective _ (hβ j)
  refine ⟨i₂, g₂ ≫ g₁, fun c => ?_⟩
  cases n with
  | zero =>
    obtain ⟨y, rfl⟩ := clsOf₀_surjective c
    rw [homologyMap_clsOf₀, ← clsOf₀_zero]
    have hx : Hm (β.app i₂) 0 (clsOf₀ _ y.1) = 0 := by
      rw [homologyMap_clsOf₀, show ((β.app i₂).app _).hom y.1 = 0 from y.2, clsOf₀_zero]
    have h2 := hg₂ _ hx
    rw [homologyMap_clsOf₀, ← clsOf₀_zero] at h2
    obtain ⟨w, hw1, hw0⟩ := (clsOf₀_eq_iff _ _).1 h2
    rw [sub_zero] at hw0
    have hβw : ∀ k : Fin 2, ((G.obj i₁).δ k).hom (((β.app i₁).app _).hom w) = 0 := fun k => by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · rw [app_δ_apply, hw0, β_map_apply, show ((β.app i₂).app _).hom y.1 = 0 from y.2, map_zero]
      · rw [Fin.fin_one_eq_zero k, app_δ_apply]
        change ((β.app i₁).app _).hom (((F.obj i₁).δ 1).hom w) = 0
        rw [hw1, map_zero]
    obtain ⟨c', hc'⟩ := hg₁ (clsOf _ _ hβw)
    obtain ⟨z, hz, rfl⟩ := clsOf_surjective c'
    rw [homologyMap_clsOf _ z hz (cyc_map _ hz), homologyMap_clsOf _ _ hβw (cyc_map _ hβw)] at hc'
    obtain ⟨u, hu, hu0⟩ := (clsOf_eq_iff _ _ _ _).1 hc'
    have := hfib i
    obtain ⟨u', hu', rfl⟩ := lift_normalized (β.app i) 1 u hu
    let w' := ((F.map g₁).app _).hom w - z + ((F.obj i).δ 0).hom u'
    have hβw' : ((β.app i).app _).hom w' = 0 := by
      simp only [w', map_add, map_sub, ← app_δ_apply, hu0, β_map_apply]
      abel
    refine (clsOf₀_eq_iff _ _).2 ⟨⟨w', hβw'⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · change ((F.obj i).δ 1).hom w' = 0
      have h3 : ((F.obj i).δ 1).hom (((F.obj i).δ 0).hom u') = 0 :=
        (δ_succ_δ_zero (G := F.obj i) (n := 0) 0 u').trans ((congrArg _ (hu' 1)).trans (map_zero _))
      simp only [w', map_add, map_sub, app_δ_apply (F.map g₁), hw1, map_zero, hz 1, h3]
      simp
    · change ((F.obj i).δ 0).hom w' = ((F.map (g₂ ≫ g₁)).app _).hom y.1 - 0
      simp only [w', map_add, map_sub, app_δ_apply (F.map g₁), hw0, hz 0, δ_zero_δ_zero,
        show ((F.obj i).δ (1 : Fin 3)).hom u' = 0 from hu' 0, map_zero, F.map_comp,
        NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
      abel
  | succ m =>
    obtain ⟨y, hy, rfl⟩ := clsOf_surjective c
    have hyF : ∀ k : Fin (m + 2), ((F.obj i₂).δ k).hom y.1 = 0 := fun k =>
      congrArg Subtype.val (hy k)
    have hyβ : ((β.app i₂).app _).hom y.1 = 0 := y.2
    rw [homologyMap_clsOf _ y hy (cyc_map _ hy), ← clsOf_zero]
    have hx : Hm (β.app i₂) (m + 1) (clsOf _ y.1 hyF) = 0 := by
      rw [homologyMap_clsOf _ _ hyF (cyc_map _ hyF), ← clsOf_zero]
      exact clsOf_congr hyβ _ _
    have h2 := hg₂ _ hx
    rw [homologyMap_clsOf _ _ hyF (cyc_map _ hyF), ← clsOf_zero] at h2
    obtain ⟨w, hw, hw0⟩ := (clsOf_eq_iff _ _ _ _).1 h2
    rw [sub_zero] at hw0
    have hβw : ∀ k : Fin (m + 3), ((G.obj i₁).δ k).hom (((β.app i₁).app _).hom w) = 0 := fun k => by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · rw [app_δ_apply, hw0, β_map_apply, hyβ, map_zero]
      · rw [app_δ_apply, hw k, map_zero]
    obtain ⟨c', hc'⟩ := hg₁ (clsOf _ _ hβw)
    obtain ⟨z, hz, rfl⟩ := clsOf_surjective c'
    rw [homologyMap_clsOf _ z hz (cyc_map _ hz), homologyMap_clsOf _ _ hβw (cyc_map _ hβw)] at hc'
    obtain ⟨u, hu, hu0⟩ := (clsOf_eq_iff _ _ _ _).1 hc'
    have := hfib i
    obtain ⟨u', hu', rfl⟩ := lift_normalized (β.app i) (m + 2) u hu
    let w' := ((F.map g₁).app _).hom w - z + ((F.obj i).δ 0).hom u'
    have hβw' : ((β.app i).app _).hom w' = 0 := by
      simp only [w', map_add, map_sub, ← app_δ_apply, hu0, β_map_apply]
      abel
    refine (clsOf_eq_iff _ _ _ _).2 ⟨⟨w', hβw'⟩, fun k => Subtype.ext ?_, Subtype.ext ?_⟩
    · change ((F.obj i).δ k.succ).hom w' = 0
      simp only [w', map_add, map_sub, app_δ_apply (F.map g₁), hw k, map_zero, hz k.succ,
        δ_succ_δ_zero, hu' k.succ]
      simp
    · change ((F.obj i).δ 0).hom w' = ((F.map (g₂ ≫ g₁)).app _).hom y.1 - 0
      simp only [w', map_add, map_sub, app_δ_apply (F.map g₁), hw0, hz 0, δ_zero_δ_zero,
        show ((F.obj i).δ (1 : Fin (m + 4))).hom u' = 0 from hu' 0, map_zero, F.map_comp,
        NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
      abel

/-- **Pro-homology isomorphisms have pro-acyclic kernel diagrams** (objectwise surjective case). -/
theorem proZero_kerDiag_of_proIso (hβ : ∀ i m, Function.Surjective ((β.app i).app m).hom)
    (h : ∀ n, ProKerZero β n ∧ ProCokerZero β n) (n : ℕ) : ProZero (kerDiag β) n :=
  proZero_kerDiag β hβ n (h n).1 (h (n + 1)).2

section actual

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle Artin Generality LiftOver SimplicialZigzag Pi0 AlgebraicGeometry

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
  (p : ℕ)

include hL in
/-- **The actual `ρ` stage kernels are pro-acyclic if the stage map is a pro-homology isomorphism.** -/
theorem rhoKernel_proZero (s : ℕ)
    (h : letI := isLocallyNoetherian_of_lft X hL
      ∀ n, ProKerZero (kStageMap (R := ZMod p) (analyticρh ℂ X) s) n ∧
        ProCokerZero (kStageMap (R := ZMod p) (analyticρh ℂ X) s) n) (n : ℕ) :
    letI := isLocallyNoetherian_of_lft X hL
    ProZero (kerDiag (kStageMap (R := ZMod p) (analyticρh ℂ X) s)) n := by
  let := isLocallyNoetherian_of_lft X hL
  exact proZero_kerDiag_of_proIso _ (kStageMap_surjective _ (analyticρh_app_surjective X hL) s) h n

include hL in
/-- **The actual `compMid` stage kernels are pro-acyclic if the stage map is a pro-homology
isomorphism.** -/
theorem compMidKernel_proZero (s : ℕ)
    (h : letI := isLocallyNoetherian_of_lft X hL
      ∀ n, ProKerZero (kStageMap (R := ZMod p) (compMid X) s) n ∧
        ProCokerZero (kStageMap (R := ZMod p) (compMid X) s) n) (n : ℕ) :
    letI := isLocallyNoetherian_of_lft X hL
    ProZero (kerDiag (kStageMap (R := ZMod p) (compMid X) s)) n := by
  let := isLocallyNoetherian_of_lft X hL
  exact proZero_kerDiag_of_proIso _ (kStageMap_surjective _ (compMid_app_surjective X hL) s) h n

end actual

end HolimTot

end StableAdams.EtaleHomotopyType
