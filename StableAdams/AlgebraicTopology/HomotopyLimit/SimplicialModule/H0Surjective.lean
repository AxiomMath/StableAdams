module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.Suspension
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ResolutionStageFiber
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ResolutionStageLinear
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovBase
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `H₀`-surjectivity of the homotopy limit of a surjection with pro-acyclic kernel

For `β : F ⟶ G` objectwise surjective with kernel `K = kerDiag β` let `M = (F ⊕ coneS K) / K` be the
pushout of `F ← K → coneS K`:

* `M ⟶ G` is objectwise surjective with acyclic kernel `coneS K`, so `holimM M ⟶ holimM G` is a
  homology isomorphism (objectwise homotopy invariance); in particular it is `H₀`-surjective;
* `F ⟶ M` is injective with quotient the suspension `suspSM K`; since `holimM (suspDiag K)` is
  acyclic (`holimM_suspDiag_acyclic`), every class of `holimM M` comes from `holimM F`.

* `prodSM`, `pushSM`, and the maps `pushE`, `pushI`, `pushQ`, `pushR`, with their kernels;
  the diagram versions `pushDiag`, `pushED`, `pushQD`, `pushRD`.
* `holimM_lift_of_kernel`: a `holimM`-element killed by `holimM f` comes from `holimM ι` when `ι`
  is objectwise injective onto `ker f`.
* **`holimM_H0Surj_of_proZero`**: over a thin cofiltered index, `H₀(holimM β)` is surjective if
  `β` is objectwise surjective and `H_n(ker β)` is pro-zero for every `n`.
* **`holim_isWeak_of_proZero_kernel`**: hence `holim β` is a weak equivalence.
* Actual: **`rhoGoal_of_stageProIso`**, **`compMidGoal_of_stageProIso`**: the literal completed
  `ρ`/`compMid` goals from pro-homology isomorphisms of the actual stage maps alone.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology AlgebraicGeometry HomotopicalAlgebra
  StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

variable {R : Type u} [Ring R]

section prod

variable (A B : SimplicialObject (ModuleCat.{w} R))

/-- The product of simplicial modules. -/
def prodSM : SimplicialObject (ModuleCat.{w} R) where
  obj m := ModuleCat.of R (A.obj m × B.obj m)
  map θ := ModuleCat.ofHom ((A.map θ).hom.prodMap (B.map θ).hom)
  map_id m := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨a, b⟩ := x
    change ((A.map (𝟙 m)).hom a, (B.map (𝟙 m)).hom b) = (a, b)
    rw [A.map_id, B.map_id]; rfl
  map_comp θ θ' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨a, b⟩ := x
    change ((A.map (θ ≫ θ')).hom a, (B.map (θ ≫ θ')).hom b) =
      ((A.map θ').hom ((A.map θ).hom a), (B.map θ').hom ((B.map θ).hom b))
    rw [A.map_comp, B.map_comp]; rfl

/-- The first projection. -/
def fstSM : prodSM A B ⟶ A where
  app m := ModuleCat.ofHom (LinearMap.fst R _ _)

/-- The second projection. -/
def sndSM : prodSM A B ⟶ B where
  app m := ModuleCat.ofHom (LinearMap.snd R _ _)

/-- The first inclusion. -/
def inlSM : A ⟶ prodSM A B where
  app m := ModuleCat.ofHom (LinearMap.inl R _ _)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext rfl ?_)
    exact (map_zero (B.map θ).hom).symm

/-- The second inclusion. -/
def inrSM : B ⟶ prodSM A B where
  app m := ModuleCat.ofHom (LinearMap.inr R _ _)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext ?_ rfl)
    exact (map_zero (A.map θ).hom).symm

variable {A B} {A' B' : SimplicialObject (ModuleCat.{w} R)}

/-- The product of two maps. -/
def prodMapSM (f : A ⟶ A') (g : B ⟶ B') : prodSM A B ⟶ prodSM A' B' where
  app m := ModuleCat.ofHom ((f.app m).hom.prodMap (g.app m).hom)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨a, b⟩ := x
    change ((f.app m').hom ((A.map θ).hom a), (g.app m').hom ((B.map θ).hom b)) =
      ((A'.map θ).hom ((f.app m).hom a), (B'.map θ).hom ((g.app m).hom b))
    rw [app_map_apply, app_map_apply]

end prod

section quotDesc

variable {G : SimplicialObject (ModuleCat.{w} R)} {S : ∀ m, Submodule R (G.obj m)}
  {hS : ∀ {m m'} (θ : m ⟶ m') (x : G.obj m), x ∈ S m → (G.map θ).hom x ∈ S m'}
  {H : SimplicialObject (ModuleCat.{w} R)}

/-- The map out of a quotient induced by a map killing the submodules. -/
def quotDesc (f : G ⟶ H) (hf : ∀ m (x : G.obj m), x ∈ S m → (f.app m).hom x = 0) :
    quotSM G S hS ⟶ H where
  app m := ModuleCat.ofHom ((S m).liftQ (f.app m).hom fun x hx => (LinearMap.mem_ker).2 (hf m x hx))
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (f.app m').hom ((G.map θ).hom y) = (H.map θ).hom ((f.app m).hom y)
    rw [app_map_apply]

end quotDesc

section push

variable (K A : SimplicialObject (ModuleCat.{w} R)) (i : K ⟶ A)

/-- The image of `K` in `A × coneS K`, antidiagonally. -/
def pushSub (m : SimplexCategoryᵒᵖ) : Submodule R ((prodSM A (coneSF.obj K)).obj m) :=
  LinearMap.range (LinearMap.prod (i.app m).hom (-((cι K).app m).hom))

lemma pushSub_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (x : (prodSM A (coneSF.obj K)).obj m)
    (hx : x ∈ pushSub K A i m) : ((prodSM A (coneSF.obj K)).map θ).hom x ∈ pushSub K A i m' := by
  obtain ⟨k, rfl⟩ := hx
  refine ⟨(K.map θ).hom k, ?_⟩
  change ((i.app m').hom ((K.map θ).hom k), -((cι K).app m').hom ((K.map θ).hom k)) =
    ((A.map θ).hom ((i.app m).hom k), ((coneSF.obj K).map θ).hom (-((cι K).app m).hom k))
  rw [app_map_apply, app_map_apply, map_neg]

/-- **The pushout of `A ← K → coneS K`.** -/
abbrev pushSM : SimplicialObject (ModuleCat.{w} R) :=
  quotSM (prodSM A (coneSF.obj K)) (pushSub K A i) (pushSub_map K A i)

/-- `A ⟶ pushSM`. -/
def pushE : A ⟶ pushSM K A i := inlSM A (coneSF.obj K) ≫ quotπ _ _ _

/-- `coneS K ⟶ pushSM`. -/
def pushI : coneSF.obj K ⟶ pushSM K A i := inrSM A (coneSF.obj K) ≫ quotπ _ _ _

/-- `pushSM ⟶ G` induced by `f : A ⟶ G` with `i ≫ f = 0`. -/
def pushQ {G : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ G) (hf : i ≫ f = 0) :
    pushSM K A i ⟶ G :=
  quotDesc (fstSM A (coneSF.obj K) ≫ f) fun m x hx => by
    obtain ⟨k, rfl⟩ := hx
    change (f.app m).hom ((i.app m).hom k) = 0
    rw [← ModuleCat.comp_apply, ← NatTrans.comp_app, hf]; rfl

/-- `pushSM ⟶ suspSM K`. -/
def pushR : pushSM K A i ⟶ suspSM K :=
  quotMap (sndSM A (coneSF.obj K)) fun m x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ⟨-k, by change ((cι K).app m).hom (-k) = -((cι K).app m).hom k; rw [map_neg]⟩

variable {K A i}

lemma pushE_apply {m : SimplexCategoryᵒᵖ} (a : A.obj m) :
    ((pushE K A i).app m).hom a = Submodule.Quotient.mk (a, 0) := rfl

lemma pushI_apply {m : SimplexCategoryᵒᵖ} (x : (coneSF.obj K).obj m) :
    ((pushI K A i).app m).hom x = Submodule.Quotient.mk (0, x) := rfl

lemma pushE_injective (m : SimplexCategoryᵒᵖ) : Function.Injective ((pushE K A i).app m).hom := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  rw [pushE_apply] at ha
  obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
  have h1 : (i.app m).hom k = a := congrArg Prod.fst hk
  have h2 : -((cι K).app m).hom k = 0 := congrArg Prod.snd hk
  have : k = 0 := cι_injective K m (by rw [map_zero]; exact neg_eq_zero.1 h2)
  rw [← h1, this, map_zero]

lemma pushI_injective (hi : ∀ m, Function.Injective (i.app m).hom) (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((pushI K A i).app m).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [pushI_apply] at hx
  obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
  have h1 : (i.app m).hom k = 0 := congrArg Prod.fst hk
  have h2 : -((cι K).app m).hom k = x := congrArg Prod.snd hk
  have : k = 0 := hi m (by rw [map_zero]; exact h1)
  rw [← h2, this, map_zero, neg_zero]

lemma pushR_ker (m : SimplexCategoryᵒᵖ) (y : (pushSM K A i).obj m) :
    ((pushR K A i).app m).hom y = 0 ↔ ∃ a, ((pushE K A i).app m).hom a = y := by
  obtain ⟨⟨a, x⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    change ((cι K).app m).hom k = x at hk
    refine ⟨a + (i.app m).hom k, (Submodule.Quotient.eq _).2 ⟨k, Prod.ext ?_ ?_⟩⟩
    · change (i.app m).hom k = (a + (i.app m).hom k) - a
      rw [add_sub_cancel_left]
    · change -((cι K).app m).hom k = 0 - x
      rw [zero_sub, hk]
  · rintro ⟨a', ha'⟩
    rw [← ha', pushE_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨0, map_zero _⟩

lemma pushQ_ker {G : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ G) (hf : i ≫ f = 0)
    (hker : ∀ m (a : A.obj m), (f.app m).hom a = 0 → ∃ k, (i.app m).hom k = a)
    (m : SimplexCategoryᵒᵖ) (y : (pushSM K A i).obj m) :
    ((pushQ K A i f hf).app m).hom y = 0 ↔ ∃ x, ((pushI K A i).app m).hom x = y := by
  obtain ⟨⟨a, x⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := hker m a h
    refine ⟨x + ((cι K).app m).hom k, (Submodule.Quotient.eq _).2 ⟨-k, Prod.ext ?_ ?_⟩⟩
    · change (i.app m).hom (-k) = 0 - (i.app m).hom k
      rw [map_neg, zero_sub]
    · change -((cι K).app m).hom (-k) = (x + ((cι K).app m).hom k) - x
      rw [map_neg, neg_neg, add_sub_cancel_left]
  · rintro ⟨x', hx'⟩
    rw [← hx']
    change (f.app m).hom 0 = 0
    exact map_zero _

lemma pushQ_surjective {G : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ G) (hf : i ≫ f = 0)
    (hsurj : ∀ m, Function.Surjective (f.app m).hom) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective ((pushQ K A i f hf).app m).hom := fun b => by
  obtain ⟨a, rfl⟩ := hsurj m b
  exact ⟨((pushE K A i).app m).hom a, rfl⟩

lemma pushR_surjective (m : SimplexCategoryᵒᵖ) : Function.Surjective ((pushR K A i).app m).hom :=
  fun z => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨((pushI K A i).app m).hom x, rfl⟩

/-- **The map `pushSM ⟶ G` is a Moore-homology isomorphism.** -/
theorem pushQ_homology_isIso {G : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ G) (hf : i ≫ f = 0)
    (hi : ∀ m, Function.Injective (i.app m).hom)
    (hker : ∀ m (a : A.obj m), (f.app m).hom a = 0 → ∃ k, (i.app m).hom k = a)
    (hsurj : ∀ m, Function.Surjective (f.app m).hom) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{w} R)).map (pushQ K A i f hf)) n) := by
  have := fibration_of_surjective _ (pushQ_surjective f hf hsurj)
  refine (homology_isIso_iff_fibre _).2 ⟨?_, fun b => ?_⟩ n
  · exact (fibreAcyclic_iff_of_kernel (pushI K A i) _ (pushI_injective hi)
      fun m y => pushQ_ker f hf hker m y).2 (mooreAcyclic_coneS K)
  · obtain ⟨a, rfl⟩ := hsurj _ b
    exact ⟨((pushE K A i).app _).hom a, 0, map_zero _, by rw [map_zero]; exact (sub_self _).symm⟩

end push

section diagram

variable {J : Type u₁} [Category.{v₁} J]

/-- **Lifting along an objectwise kernel inclusion, after `holimM`.** -/
theorem holimM_lift_of_kernel {A B C : J ⥤ SimplicialObject (ModuleCat.{w} R)} (ι : A ⟶ B)
    (f : B ⟶ C) (hinj : ∀ j m, Function.Injective ((ι.app j).app m).hom)
    (hker : ∀ j m (b : (B.obj j).obj m), ((f.app j).app m).hom b = 0 →
      ∃ a, ((ι.app j).app m).hom a = b)
    {k : SimplexCategoryᵒᵖ} (s : ((holimM R J).obj B).obj k)
    (hs : (((holimM R J).map f).app k).hom s = 0) :
    ∃ t, (((holimM R J).map ι).app k).hom t = s := by
  have hv : ∀ j l x, ((f.app j).app l).hom (s.1 j l x).down = 0 := fun j l x =>
    congrArg (fun r : famSub C k.unop => (r.1 j l x).down) hs
  choose a ha using fun j l x => hker j l _ (hv j l x)
  refine ⟨⟨fun j l x => ⟨a j l x⟩, fun j l l' g x => ?_, fun {j j'} g l x => ?_⟩, ?_⟩
  · apply hinj j l'
    change _ = ((ι.app j).app l').hom (((A.obj j).map g).hom (a j l x))
    rw [ha, app_map_apply, ha]
    exact s.2.1 j g x
  · apply hinj j' l
    change _ = ((ι.app j').app l).hom (((A.map g).app l).hom (a j l x))
    rw [ha]
    have : ((ι.app j').app l).hom (((A.map g).app l).hom (a j l x)) =
        ((B.map g).app l).hom (((ι.app j).app l).hom (a j l x)) := by
      change ((A.map g ≫ ι.app j').app l).hom _ = ((ι.app j ≫ B.map g).app l).hom _
      rw [ι.naturality]
    rw [this, ha]
    exact s.2.2 g l x
  · apply Subtype.ext
    funext j l x
    exact ULift.ext (ha j l x)

variable (K A : J ⥤ SimplicialObject (ModuleCat.{w} R)) (i : K ⟶ A)

lemma pushSub_hom {j j' : J} (g : j ⟶ j') (m : SimplexCategoryᵒᵖ)
    (x : (prodSM (A.obj j) (coneSF.obj (K.obj j))).obj m) (hx : x ∈ pushSub (K.obj j) (A.obj j) (i.app j) m) :
    ((prodMapSM (A.map g) (coneSF.map (K.map g))).app m).hom x ∈
      pushSub (K.obj j') (A.obj j') (i.app j') m := by
  obtain ⟨k, rfl⟩ := hx
  refine ⟨((K.map g).app m).hom k, ?_⟩
  change (((i.app j').app m).hom (((K.map g).app m).hom k),
      -((cι (K.obj j')).app m).hom (((K.map g).app m).hom k)) =
    (((A.map g).app m).hom (((i.app j).app m).hom k),
      ((coneSF.map (K.map g)).app m).hom (-((cι (K.obj j)).app m).hom k))
  rw [map_neg, coneSι_map_apply]
  congr 1
  change ((K.map g ≫ i.app j').app m).hom k = ((i.app j ≫ A.map g).app m).hom k
  rw [i.naturality]

/-- **The pushout diagram.** -/
def pushDiag : J ⥤ SimplicialObject (ModuleCat.{w} R) where
  obj j := pushSM (K.obj j) (A.obj j) (i.app j)
  map g := quotMap (prodMapSM (A.map g) (coneSF.map (K.map g))) (pushSub_hom K A i g)
  map_id j := by
    ext m x : 3
    obtain ⟨⟨a, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((A.map (𝟙 j)).app m).hom a,
      ((coneSF.map (K.map (𝟙 j))).app m).hom y) = Submodule.Quotient.mk (a, y)
    rw [A.map_id, K.map_id, coneSF.map_id]; rfl
  map_comp g g' := by
    ext m x : 3
    obtain ⟨⟨a, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((A.map (g ≫ g')).app m).hom a,
      ((coneSF.map (K.map (g ≫ g'))).app m).hom y) =
      Submodule.Quotient.mk (((A.map g').app m).hom (((A.map g).app m).hom a),
        ((coneSF.map (K.map g')).app m).hom (((coneSF.map (K.map g)).app m).hom y))
    rw [A.map_comp, K.map_comp, coneSF.map_comp]; rfl

/-- The diagram version of `pushE`. -/
def pushED : A ⟶ pushDiag K A i where
  app j := pushE (K.obj j) (A.obj j) (i.app j)
  naturality j j' g := by
    ext m a : 3
    change Submodule.Quotient.mk (((A.map g).app m).hom a, 0) =
      Submodule.Quotient.mk (((A.map g).app m).hom a, ((coneSF.map (K.map g)).app m).hom 0)
    rw [map_zero]

/-- The diagram version of `pushR`. -/
def pushRD : pushDiag K A i ⟶ suspDiag K where
  app j := pushR (K.obj j) (A.obj j) (i.app j)
  naturality j j' g := by
    ext m x : 3
    obtain ⟨⟨a, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

variable {G : J ⥤ SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ G) (hf : i ≫ f = 0)

/-- The diagram version of `pushQ`. -/
def pushQD : pushDiag K A i ⟶ G where
  app j := pushQ (K.obj j) (A.obj j) (i.app j) (f.app j) (by
    rw [← NatTrans.comp_app, hf]; rfl)
  naturality j j' g := by
    ext m x : 3
    obtain ⟨⟨a, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change ((f.app j').app m).hom (((A.map g).app m).hom a) =
      ((G.map g).app m).hom (((f.app j).app m).hom a)
    change ((A.map g ≫ f.app j').app m).hom a = ((f.app j ≫ G.map g).app m).hom a
    rw [f.naturality]

lemma pushED_pushQD : pushED K A i ≫ pushQD K A i f hf = f := rfl

end diagram

section main

variable {J : Type u₁} [Category.{v₁} J] [Quiver.IsThin J] [IsCofiltered J]
  {F G : J ⥤ SimplicialObject (ModuleCat.{w} R)}

/-- **`H₀`-surjectivity of the homotopy limit of a surjection with pro-acyclic kernel.** -/
theorem holimM_H0Surj_of_proZero (β : F ⟶ G) (hβ : ∀ j m, Function.Surjective ((β.app j).app m).hom)
    (hK : ∀ n, ProZero (kerDiag β) n) : H0Surj ((holimM R J).map β) := by
  let K := kerDiag β
  let i := kerDiagι β
  have hi0 : i ≫ β = 0 := by
    refine NatTrans.ext (funext fun j => NatTrans.ext (funext fun m =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ?_)))
    exact LinearMap.mem_ker.1 x.2
  have hiinj : ∀ j m, Function.Injective ((i.app j).app m).hom := fun _ _ => Subtype.val_injective
  have hiker : ∀ j m (a : (F.obj j).obj m), ((β.app j).app m).hom a = 0 → ∃ k, ((i.app j).app m).hom k = a :=
    fun _ _ a ha => ⟨⟨a, ha⟩, rfl⟩
  let Q := pushQD K F i β hi0
  let E := pushED K F i
  let Rr := pushRD K F i
  -- (1) `holimM Q` is a homology isomorphism, hence `H₀`-surjective
  have hQiso : ∀ n, IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex _).map ((holimM R J).map Q)) n) :=
    holimM_homology_isIso_of_objectwise Q fun j n =>
      pushQ_homology_isIso (β.app j) (by rw [← NatTrans.comp_app, hi0]; rfl) (hiinj j) (hiker j)
        (hβ j) n
  have hQfib : Fibration (Umap ((holimM R J).map Q)) :=
    holimM_fibration Q fun j => fibration_of_surjective _
      (pushQ_surjective (β.app j) (by rw [← NatTrans.comp_app, hi0]; rfl) (hβ j))
  have hQ0 := ((homology_isIso_iff_fibre _).1 hQiso).2
  -- (2) every class of `holimM (pushDiag)` comes from `holimM F`
  have hS := holimM_suspDiag_acyclic K hK
  have hRfib : Fibration (Umap ((holimM R J).map Rr)) :=
    holimM_fibration Rr fun j => fibration_of_surjective _ (pushR_surjective (A := F.obj j))
  have hE : ∀ m : ((holimM R J).obj (pushDiag K F i)) _⦋0⦌, ∃ (a : ((holimM R J).obj F) _⦋0⦌)
      (v : ((holimM R J).obj (pushDiag K F i)) _⦋1⦌),
      (((holimM R J).obj (pushDiag K F i)).δ 1).hom v = 0 ∧
      (((holimM R J).obj (pushDiag K F i)).δ 0).hom v = (((holimM R J).map E).app _).hom a - m := by
    intro m
    obtain ⟨w, hw1, hw0⟩ := hS.1 ((((holimM R J).map Rr).app _).hom m)
    obtain ⟨w', hw', rfl⟩ := lift_normalized ((holimM R J).map Rr) 0 w fun j => by
      rw [Fin.fin_one_eq_zero j]; exact hw1
    have hm' : (((holimM R J).map Rr).app _).hom
        (m - (((holimM R J).obj (pushDiag K F i)).δ 0).hom w') = 0 := by
      rw [map_sub, ← app_δ_apply, hw0, sub_self]
    obtain ⟨a, ha⟩ := holimM_lift_of_kernel E Rr
      (fun j m => pushE_injective (i := i.app j) m)
      (fun j m b hb => (pushR_ker m b).1 hb) _ hm'
    refine ⟨a, -w', ?_, ?_⟩
    · rw [map_neg, show (((holimM R J).obj (pushDiag K F i)).δ (1 : Fin 2)).hom w' = 0 from hw' 0,
        neg_zero]
    · rw [map_neg, ha]; abel
  -- (3) assemble
  intro b
  obtain ⟨m, v₁, hv₁1, hv₁0⟩ := hQ0 b
  obtain ⟨a, v₂, hv₂1, hv₂0⟩ := hE m
  refine ⟨a, (((holimM R J).map Q).app _).hom v₂ + v₁, ?_, ?_⟩
  · rw [map_add, app_δ_apply, hv₂1, map_zero, hv₁1, add_zero]
  · rw [map_add, app_δ_apply, hv₂0, hv₁0, map_sub]
    have hcomp : (((holimM R J).map Q).app _).hom ((((holimM R J).map E).app _).hom a) =
        (((holimM R J).map β).app _).hom a := by
      rw [← pushED_pushQD K F i β hi0, (holimM R J).map_comp]; rfl
    rw [hcomp]; abel

/-- **The homotopy limit of a surjection with pro-acyclic kernel is a weak equivalence.** -/
theorem holim_isWeak_of_proZero_kernel (β : F ⟶ G)
    (hβ : ∀ j m, Function.Surjective ((β.app j).app m).hom) (hK : ∀ n, ProZero (kerDiag β) n) :
    SSetW.IsWeakEquivalence ((holim J).map (Functor.whiskerRight β
      ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))))) :=
  (holim_isWeak_iff_kernel β hβ).2 ⟨holimM_acyclic_of_proZero hK, holimM_H0Surj_of_proZero β hβ hK⟩

end main

section actual

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle Artin Generality LiftOver SimplicialZigzag Pi0
  StableAdams.ArithmeticFractureSquare.Totalization

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
  (p : ℕ)

include hL in
/-- **The literal completed `ρ` goal from pro-homology isomorphisms of the actual stage maps.** -/
theorem rhoGoal_of_stageProIso (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌))
    (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)
    (h : letI := isLocallyNoetherian_of_lft X hL
      ∀ s n, ProKerZero (kStageMap (R := ZMod p) (analyticρh ℂ X) s) n ∧
        ProCokerZero (kStageMap (R := ZMod p) (analyticρh ℂ X) s) n) :
    letI := isLocallyNoetherian_of_lft X hL
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (analyticρh ℂ X) (completionFunctor₀ p))) := by
  let := isLocallyNoetherian_of_lft X hL
  exact rhoGoal_of_kStages X x₀ hx₀ p fun s =>
    holim_isWeak_of_proZero_kernel _ (kStageMap_surjective _ (analyticρh_app_surjective X hL) s)
      (rhoKernel_proZero X hL p s (h s))

include hL in
/-- **The literal completed `compMid` goal from pro-homology isomorphisms of the actual stage maps.** -/
theorem compMidGoal_of_stageProIso (x₀ : SpecC ⟶ (Xs X).obj (op ⦋0⦌))
    (hx₀ : x₀ ≫ (X.obj (op ⦋0⦌)).hom = 𝟙 _)
    (h : letI := isLocallyNoetherian_of_lft X hL
      ∀ s n, ProKerZero (kStageMap (R := ZMod p) (compMid X) s) n ∧
        ProCokerZero (kStageMap (R := ZMod p) (compMid X) s) n) :
    letI := isLocallyNoetherian_of_lft X hL
    SSetW.IsWeakEquivalence ((holim (SimplicialRigidHypercover ℂ (Xs X))).map
      (Functor.whiskerRight (compMid X) (completionFunctor₀ p))) := by
  let := isLocallyNoetherian_of_lft X hL
  exact compMidGoal_of_kStages X x₀ hx₀ p fun s =>
    holim_isWeak_of_proZero_kernel _ (kStageMap_surjective _ (compMid_app_surjective X hL) s)
      (compMidKernel_proZero X hL p s (h s))

end actual

end HolimTot

end StableAdams.EtaleHomotopyType
