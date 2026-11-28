module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.AcyclicCone
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovBase
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The suspension of a diagram of simplicial modules and its homotopy limit

* `quotSM G S hS`: the quotient of a simplicial module by a family of submodules closed under the
  simplicial operators; `quotπ`, `quotMap`.
* `suspSM K = coneS K / K` (the image of the levelwise injective `coneSι`), `suspπ : coneS K ⟶ suspSM K`;
  `suspDiag D`: the diagram version.
* **`proZero_suspDiag_zero`**: `H₀` of the suspension vanishes; **`proZero_suspDiag_succ`**: pro-zero
  `H_n(D)` gives pro-zero `H_{n+1}(suspDiag D)` (lift along the fibration `suspπ`, kill the
  boundary on a refinement, and use acyclicity of the cone).
* **`holimM_suspDiag_acyclic`**: over a thin cofiltered index, if `H_n(D)` is pro-zero for all `n`,
  `holimM (suspDiag D)` is Moore-acyclic.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
  SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

variable {R : Type u} [Ring R]

section quot

variable (G : SimplicialObject (ModuleCat.{w} R)) (S : ∀ m, Submodule R (G.obj m))
  (hS : ∀ {m m'} (θ : m ⟶ m') (x : G.obj m), x ∈ S m → (G.map θ).hom x ∈ S m')

/-- **The quotient simplicial module.** -/
def quotSM : SimplicialObject (ModuleCat.{w} R) where
  obj m := ModuleCat.of R (G.obj m ⧸ S m)
  map θ := ModuleCat.ofHom ((S _).mapQ (S _) (G.map θ).hom fun x hx => hS θ x hx)
  map_id m := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((G.map (𝟙 m)).hom y) = Submodule.Quotient.mk y
    rw [G.map_id]; rfl
  map_comp θ θ' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((G.map (θ ≫ θ')).hom y) =
      Submodule.Quotient.mk ((G.map θ').hom ((G.map θ).hom y))
    rw [G.map_comp]; rfl

/-- The quotient map. -/
def quotπ : G ⟶ quotSM G S hS where
  app m := ModuleCat.ofHom (S m).mkQ

lemma quotπ_surjective (m : SimplexCategoryᵒᵖ) : Function.Surjective ((quotπ G S hS).app m).hom :=
  Submodule.Quotient.mk_surjective _

lemma quotπ_eq_zero_iff {m : SimplexCategoryᵒᵖ} (x : G.obj m) :
    ((quotπ G S hS).app m).hom x = 0 ↔ x ∈ S m :=
  Submodule.Quotient.mk_eq_zero _

variable {G S hS} {G' : SimplicialObject (ModuleCat.{w} R)} {S' : ∀ m, Submodule R (G'.obj m)}
  {hS' : ∀ {m m'} (θ : m ⟶ m') (x : G'.obj m), x ∈ S' m → (G'.map θ).hom x ∈ S' m'}

/-- Functoriality of quotients. -/
def quotMap (f : G ⟶ G') (hf : ∀ m (x : G.obj m), x ∈ S m → (f.app m).hom x ∈ S' m) :
    quotSM G S hS ⟶ quotSM G' S' hS' where
  app m := ModuleCat.ofHom ((S m).mapQ (S' m) (f.app m).hom fun x hx => hf m x hx)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((f.app m').hom ((G.map θ).hom y)) =
      Submodule.Quotient.mk ((G'.map θ).hom ((f.app m).hom y))
    rw [app_map_apply]

end quot

section susp

variable (K : SimplicialObject (ModuleCat.{w} R))

/-- The inclusion into the cone, with its plain type. -/
def cι : K ⟶ coneSF.obj K := coneSι.app K

lemma cι_injective (m : SimplexCategoryᵒᵖ) : Function.Injective ((cι K).app m).hom :=
  coneSι_injective K m

lemma coneSι_map_apply {A B : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B)
    {m : SimplexCategoryᵒᵖ} (x : A.obj m) :
    ((coneSF.map f).app m).hom (((cι A).app m).hom x) = ((cι B).app m).hom ((f.app m).hom x) := by
  have := congrArg (fun φ => (φ.app m).hom x) (coneSι_naturality f)
  exact this.symm

/-- The image of `K` in its cone. -/
def suspSub (m : SimplexCategoryᵒᵖ) : Submodule R ((coneSF.obj K).obj m) :=
  LinearMap.range ((cι K).app m).hom

lemma suspSub_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (x : (coneSF.obj K).obj m)
    (hx : x ∈ suspSub K m) : ((coneSF.obj K).map θ).hom x ∈ suspSub K m' := by
  obtain ⟨k, rfl⟩ := hx
  refine ⟨(K.map θ).hom k, ?_⟩
  exact (app_map_apply (cι K) θ k)

/-- **The suspension** `cone K / K`. -/
abbrev suspSM : SimplicialObject (ModuleCat.{w} R) := quotSM (coneSF.obj K) (suspSub K) (suspSub_map K)

/-- The projection from the cone. -/
abbrev suspπ : coneSF.obj K ⟶ suspSM K := quotπ _ _ _

variable {J : Type u₁} [Category.{v₁} J] (D : J ⥤ SimplicialObject (ModuleCat.{w} R))

lemma suspSub_hom {A B : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B) (m : SimplexCategoryᵒᵖ)
    (x : (coneSF.obj A).obj m) (hx : x ∈ suspSub A m) : ((coneSF.map f).app m).hom x ∈ suspSub B m := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨(f.app m).hom k, (coneSι_map_apply f k).symm⟩

/-- **The suspension diagram.** -/
def suspDiag : J ⥤ SimplicialObject (ModuleCat.{w} R) where
  obj j := suspSM (D.obj j)
  map g := quotMap (coneSF.map (D.map g)) (suspSub_hom (D.map g))
  map_id j := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((coneSF.map (D.map (𝟙 j))).app m).hom y) = Submodule.Quotient.mk y
    rw [D.map_id, coneSF.map_id]; rfl
  map_comp g g' := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((coneSF.map (D.map (g ≫ g'))).app m).hom y) =
      Submodule.Quotient.mk (((coneSF.map (D.map g')).app m).hom (((coneSF.map (D.map g)).app m).hom y))
    rw [D.map_comp, coneSF.map_comp]; rfl

/-- **`H₀` of the suspension vanishes.** -/
theorem proZero_suspDiag_zero : ProZero (suspDiag D) 0 := by
  intro i
  refine ⟨i, 𝟙 i, fun c => ?_⟩
  obtain ⟨z, rfl⟩ := clsOf₀_surjective c
  obtain ⟨x, hx⟩ := quotπ_surjective _ _ (suspSub_map (D.obj i)) _ z
  obtain ⟨v, hv1, hv0⟩ := (mooreAcyclic_coneS (D.obj i)).1 x
  have hz0 : clsOf₀ ((suspDiag D).obj i) z = 0 := by
    rw [← clsOf₀_zero]
    refine (clsOf₀_eq_iff _ _).2 ⟨((suspπ (D.obj i)).app _).hom v, ?_, ?_⟩
    · erw [app_δ_apply (suspπ (D.obj i)), hv1, map_zero]
      try rfl
    · erw [app_δ_apply (suspπ (D.obj i)), hv0, sub_zero]
      exact hx
  rw [hz0, map_zero]

/-- **Pro-zero `H_n` of `D` gives pro-zero `H_{n+1}` of its suspension.** -/
theorem proZero_suspDiag_succ (n : ℕ) (hD : ProZero D n) : ProZero (suspDiag D) (n + 1) := by
  intro i
  obtain ⟨i', g, hg⟩ := hD i
  refine ⟨i', g, fun c => ?_⟩
  obtain ⟨z, hz, rfl⟩ := clsOf_surjective c
  have hfib := fibration_of_surjective (suspπ (D.obj i')) (quotπ_surjective _ _ (suspSub_map _))
  obtain ⟨x, hx, rfl⟩ := lift_normalized (suspπ (D.obj i')) n z fun j => hz j.succ
  -- `d₀ x` lies in the image of `D i'`
  have hx0 : ((coneSF.obj (D.obj i')).δ 0).hom x ∈ suspSub (D.obj i') _ := by
    rw [← quotπ_eq_zero_iff _ _ (suspSub_map (D.obj i'))]
    change ((suspπ (D.obj i')).app _).hom _ = 0
    erw [← app_δ_apply (suspπ (D.obj i'))]; exact hz 0
  obtain ⟨y, hy⟩ := hx0
  -- a normalized `u` with `d₀ u = D g y` on the refinement
  obtain ⟨u, hu, hu0⟩ : ∃ u : (D.obj i) _⦋n + 1⦌, (∀ j : Fin (n + 1), ((D.obj i).δ j.succ).hom u = 0) ∧
      ((D.obj i).δ 0).hom u = (((D.map g).app _).hom y) := by
    cases n with
    | zero =>
      have h := hg (clsOf₀ _ y)
      rw [homologyMap_clsOf₀, ← clsOf₀_zero] at h
      obtain ⟨u, hu1, hu0⟩ := (clsOf₀_eq_iff _ _).1 h
      exact ⟨u, fun j => by rw [Fin.fin_one_eq_zero j]; exact hu1, by rw [hu0, sub_zero]⟩
    | succ m =>
      have hyc : ∀ j : Fin (m + 2), ((D.obj i').δ j).hom y = 0 := fun j => by
        apply cι_injective (D.obj i')
        rw [map_zero, ← app_δ_apply (cι (D.obj i')), hy]
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
        · rw [δ_zero_δ_zero, show ((coneSF.obj (D.obj i')).δ (1 : Fin (m + 3))).hom x = 0 from hx 0,
            map_zero]
        · rw [δ_succ_δ_zero, hx j.succ, map_zero]
      have h := hg (clsOf _ y hyc)
      rw [homologyMap_clsOf (D.map g) y hyc (cyc_map (D.map g) hyc), ← clsOf_zero] at h
      obtain ⟨u, hu, hu0⟩ := (clsOf_eq_iff _ _ _ _).1 h
      exact ⟨u, hu, by rw [hu0, sub_zero]⟩
  -- the corrected cycle in the cone
  let x' := ((coneSF.map (D.map g)).app _).hom x - ((cι (D.obj i)).app _).hom u
  have hx' : ∀ j : Fin (n + 2), ((coneSF.obj (D.obj i)).δ j).hom x' = 0 := fun j => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp only [x', map_sub]
      rw [app_δ_apply (coneSF.map (D.map g)), app_δ_apply (cι (D.obj i)), hu0, ← hy,
        coneSι_map_apply, sub_self]
    · simp only [x', map_sub]
      rw [app_δ_apply (coneSF.map (D.map g)), app_δ_apply (cι (D.obj i)), hx j, hu j, map_zero,
        map_zero, sub_zero]
  obtain ⟨v, hv, hv0⟩ := (mooreAcyclic_coneS (D.obj i)).2 n x' hx'
  rw [homologyMap_clsOf ((suspDiag D).map g) _ hz (cyc_map ((suspDiag D).map g) hz), ← clsOf_zero]
  refine (clsOf_eq_iff _ _ _ _).2 ⟨((suspπ (D.obj i)).app _).hom v, fun j => ?_, ?_⟩
  · erw [app_δ_apply (suspπ (D.obj i)), hv j, map_zero]
    try rfl
  · erw [app_δ_apply (suspπ (D.obj i)), hv0, sub_zero]
    simp only [x', map_sub]
    rw [(quotπ_eq_zero_iff _ _ (suspSub_map (D.obj i)) _).2 ⟨u, rfl⟩, sub_zero]
    rfl

variable [Quiver.IsThin J] [IsCofiltered J]

/-- **The homotopy limit of the suspension of a pro-acyclic diagram is acyclic.** -/
theorem holimM_suspDiag_acyclic (hD : ∀ n, ProZero D n) :
    MooreAcyclic ((holimM R J).obj (suspDiag D)) :=
  holimM_acyclic_of_proZero fun n => by
    cases n with
    | zero => exact proZero_suspDiag_zero D
    | succ n => exact proZero_suspDiag_succ D n (hD n)

end susp

end HolimTot

end StableAdams.EtaleHomotopyType
