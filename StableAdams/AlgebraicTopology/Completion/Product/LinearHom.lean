module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.ReedyFibrancyComparison
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.HornFillers
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of linear cosimplicial structures and split linear Reedy fibrations

* `LinearHom L L' φ`: a map `φ : Z ⟶ Z'` of cosimplicial simplicial sets carrying linear
  structures (`StableAdams.ArithmeticFractureSquare.Reedy.LinearStructure`), given in every cosimplicial degree by a map
  of simplicial modules;
* `matchingSSetMap`: functoriality of the concrete matching objects;
* `LinearHom.matchingModMap`, with the naturality of the matching map and of the linear matching
  section;
* `reedyFib_of_linearHom`: **a linear map with a degreewise simplicial linear section is a Reedy
  fibration** in the Reedy structure on `Δ` (`SimplexReedy.reedy`): its relative matching
  maps have the simplicial linear section
  `(g, t) ↦ s(g) + σ_K(t - m_K(s g))`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe v u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AffineProducts

open StableAdams.ArithmeticFractureSquare.Reedy

/-! ### Functoriality of the concrete matching objects -/

section MatchingFunctor

variable {Z Z' Z'' : CosimplicialObject SSet.{u}}

lemma app_map_app (φ : Z ⟶ Z') {n n' : SimplexCategory} (α : n ⟶ n') (p : SimplexCategoryᵒᵖ)
    (y : (Z.obj n).obj p) :
    (Z'.map α).app p ((φ.app n).app p y) = (φ.app n').app p ((Z.map α).app p y) :=
  (congrArg (fun g => g.app p y) (φ.naturality α)).symm

/-- The matching object is functorial: componentwise application. -/
def matchingSSetMap (φ : Z ⟶ Z') (m : ℕ) : matchingSSet Z m ⟶ matchingSSet Z' m where
  app p := TypeCat.ofHom fun t => ⟨fun i => (φ.app ⦋m⦌).app p (t.1 i), by
    rcases m with _ | k
    · trivial
    · intro i j hij hj
      change (Z'.map _).app p ((φ.app _).app p _) = (Z'.map _).app p ((φ.app _).app p _)
      rw [app_map_app, app_map_app]
      exact congrArg _ (t.2 i j hij hj)⟩
  naturality p p' θ := by
    ext t
    apply Subtype.ext
    funext i
    exact NatTrans.naturality_apply (φ.app ⦋m⦌) θ (t.1 i)

lemma matchingSSetMap_app_val (φ : Z ⟶ Z') (m : ℕ) (p : SimplexCategoryᵒᵖ)
    (t : (matchingSSet Z m).obj p) (i : Fin (m + 1)) :
    ((matchingSSetMap φ m).app p t).1 i = (φ.app ⦋m⦌).app p (t.1 i) := rfl

lemma matchingSSetMap_id (m : ℕ) : matchingSSetMap (𝟙 Z) m = 𝟙 _ := by
  ext p t
  apply Subtype.ext
  funext i
  rfl

lemma matchingSSetMap_comp (φ : Z ⟶ Z') (ψ : Z' ⟶ Z'') (m : ℕ) :
    matchingSSetMap (φ ≫ ψ) m = matchingSSetMap φ m ≫ matchingSSetMap ψ m := by
  ext p t
  apply Subtype.ext
  funext i
  rfl

/-- The matching object as a functor. -/
def matchingSSetFunctor (m : ℕ) : CosimplicialObject SSet.{u} ⥤ SSet.{u} where
  obj Z := matchingSSet Z m
  map φ := matchingSSetMap φ m
  map_id _ := matchingSSetMap_id m
  map_comp φ ψ := matchingSSetMap_comp φ ψ m

/-- Naturality of the matching map. -/
lemma matchingMapSSet_naturality (φ : Z ⟶ Z') (m : ℕ) :
    matchingMapSSet Z m ≫ matchingSSetMap φ m = φ.app ⦋m + 1⦌ ≫ matchingMapSSet Z' m := by
  ext p z
  apply Subtype.ext
  funext i
  exact (app_map_app φ (SimplexCategory.σ i) p z).symm

end MatchingFunctor

/-! ### Linear maps -/

variable {R : Type v} [Ring R]

/-- A map of cosimplicial simplicial sets with linear structures, given degreewise by maps of
simplicial modules. -/
structure LinearHom {Z Z' : CosimplicialObject SSet.{u}} (L : LinearStructure R Z)
    (L' : LinearStructure R Z') (φ : Z ⟶ Z') where
  /-- The linear maps. -/
  f : ∀ n, L.M n ⟶ L'.M n
  /-- They lift `φ`. -/
  comm : ∀ n, Functor.whiskerRight (f n) (forget _) ≫ (L'.e n).hom = (L.e n).hom ≫ φ.app ⦋n⦌

namespace LinearHom

variable {Z Z' : CosimplicialObject SSet.{u}} {L : LinearStructure R Z}
  {L' : LinearStructure R Z'} {φ : Z ⟶ Z'} (h : LinearHom L L' φ)

/-- The linear map in degree `n`, simplicial degree `p`. -/
def fL (n : ℕ) (p : SimplexCategoryᵒᵖ) : (L.M n).obj p →ₗ[R] (L'.M n).obj p := ((h.f n).app p).hom

lemma E_fL (n : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.M n).obj p) :
    L'.E n p (h.fL n p x) = (φ.app ⦋n⦌).app p (L.E n p x) :=
  congrArg (fun g => g.app p x) (h.comm n)

lemma fL_map (n : ℕ) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (x : (L.M n).obj p) :
    h.fL n p' (((L.M n).map θ).hom x) = ((L'.M n).map θ).hom (h.fL n p x) :=
  NatTrans.naturality_apply (h.f n) θ x

lemma fL_sL (n i : ℕ) (hi : i < n + 1) (p : SimplexCategoryᵒᵖ) (x : (L.M (n + 1)).obj p) :
    h.fL n p (L.sL n i hi p x) = L'.sL n i hi p (h.fL (n + 1) p x) := by
  apply L'.E_injective
  rw [E_fL, L.E_sL, L'.E_sL, E_fL]
  exact (app_map_app φ (SimplexCategory.σ _) p _).symm

lemma fL_dL (n i : ℕ) (hi : i < n + 2) (h0 : 0 < i) (p : SimplexCategoryᵒᵖ)
    (x : (L.M n).obj p) :
    h.fL (n + 1) p (L.dL n i hi h0 p x) = L'.dL n i hi h0 p (h.fL n p x) := by
  apply L'.E_injective
  rw [E_fL, L.E_dL, L'.E_dL, E_fL]
  exact (app_map_app φ (SimplexCategory.δ _) p _).symm

lemma tuple_mem (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : Fin (m + 1) → (L.M m).obj p)
    (hx : x ∈ L.matchingSub m p) : (fun i => h.fL m p (x i)) ∈ L'.matchingSub m p := by
  rcases m with _ | k
  · exact Submodule.mem_top
  · intro i j hij hj
    change L'.sL k i _ p (h.fL (k + 1) p (x ⟨j, hj⟩)) =
      L'.sL k (j - 1) _ p (h.fL (k + 1) p (x ⟨i, _⟩))
    rw [← h.fL_sL, ← h.fL_sL, (L.mem_matchingSub_succ k p x).1 hx i j hij hj]

/-- The induced map of matching modules. -/
def matchingModMap (m : ℕ) : L.matchingMod m ⟶ L'.matchingMod m where
  app p := ModuleCat.ofHom ((LinearMap.pi fun i => (h.fL m p).comp (LinearMap.proj i)).restrict
    fun x hx => h.tuple_mem m p x hx)
  naturality p p' θ := by
    ext x : 2
    apply Subtype.ext
    funext i
    exact h.fL_map m θ (x.1 i)

lemma matchingModMap_app_val (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (L.matchingMod m).obj p)
    (i : Fin (m + 1)) :
    (((h.matchingModMap m).app p).hom x).1 i = h.fL m p (x.1 i) := rfl

/-- Naturality of the linear matching map. -/
theorem matchingMapMod_comp (m : ℕ) :
    L.matchingMapMod m ≫ h.matchingModMap m = h.f (m + 1) ≫ L'.matchingMapMod m := by
  ext p z : 3
  apply Subtype.ext
  funext i
  exact h.fL_sL m i.val i.isLt p z

lemma fL_secAux (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : Fin (m + 1) → (L.M m).obj p) (r : ℕ) :
    h.fL (m + 1) p (L.secAux m p x r) = L'.secAux m p (fun i => h.fL m p (x i)) r := by
  induction r with
  | zero => simp [LinearStructure.secAux]
  | succ r ih =>
    by_cases hr : r < m + 1
    · rw [LinearStructure.secAux_succ _ _ _ _ _ hr, LinearStructure.secAux_succ _ _ _ _ _ hr,
        map_add, ih, h.fL_dL, map_sub, h.fL_sL, ih]
    · simp only [LinearStructure.secAux, dite_eq_right_of_eq_false (eq_false hr), ih]

/-- Naturality of the linear matching section. -/
theorem matchingSection_comp (m : ℕ) :
    L.matchingSection m ≫ h.f (m + 1) = h.matchingModMap m ≫ L'.matchingSection m := by
  ext p x : 3
  exact h.fL_secAux m p x.1 (m + 1)

/-- Compatibility with the identification of the matching module and the matching object. -/
theorem matchingIso_comm (m : ℕ) :
    Functor.whiskerRight (h.matchingModMap m) (forget _) ≫ (L'.matchingIso m).hom =
      (L.matchingIso m).hom ≫ matchingSSetMap φ m := by
  ext p x
  apply Subtype.ext
  funext i
  exact h.E_fL m p (x.1 i)

end LinearHom

/-! ### Split linear maps are Reedy fibrations -/

section ReedyFib

open StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy
  SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy

attribute [local instance] hasPullbacks_of_small

variable {K Q : CosimplicialObject SSet.{u}}

/-- The categorical matching functoriality corresponds to the concrete one. -/
theorem matchFIso_hom_matchFMap (q : K ⟶ Q) (m : ℕ) :
    (matchFIso K m).hom ≫ matchFMap reedy q ⦋m + 1⦌ =
      matchingSSetMap q m ≫ (matchFIso Q m).hom := by
  refine matching_hom_ext reedy _ le_rfl fun b => ?_
  rw [Category.assoc, Category.assoc, matchingMap_matchπ, matchFIso_hom_π_assoc, matchFIso_hom_π]
  ext p t
  obtain ⟨i, β, hb⟩ := StableAdams.ArithmeticFractureSquare.Reedy.exists_σ_factor b.hom (MatchObj.len_le b)
  change (q.app b.tgt).app p ((coneApp K m b).app p t) =
    (coneApp Q m b).app p ((matchingSSetMap q m).app p t)
  rw [coneApp_apply K m b p t i β hb, coneApp_apply Q m b p _ i β hb]
  exact (app_map_app q β p (t.1 i)).symm

lemma isIso_pullback_fst_of_isTerminal {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hB : IsTerminal B) (hC : IsTerminal C) : IsIso (pullback.fst f g) := by
  refine ⟨pullback.lift (𝟙 _) (hB.from _) (hC.hom_ext _ _), ?_, pullback.lift_fst _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
  · exact hB.hom_ext _ _

variable {R' : Type u} [Ring R']

lemma fibration_of_linear_section {Z Z' : CosimplicialObject SSet.{u}}
    {L : LinearStructure R' Z} {L' : LinearStructure R' Z'} {φ : Z ⟶ Z'}
    (h : LinearHom L L' φ) (n : ℕ) (sec : L'.M n ⟶ L.M n) (hsec : sec ≫ h.f n = 𝟙 _) :
    fibrations SSet.{u} (φ.app ⦋n⦌) := by
  have hf := (HornFillers.fibration_of_section_moduleCat (h.f n) sec hsec).mem
  refine ((fibrations SSet.{u}).arrow_mk_iso_iff ?_).1 hf
  exact CategoryTheory.Arrow.isoMk (L.e n) (L'.e n) (h.comm n).symm

/-- **Split linear maps are Reedy fibrations.** A map `q : K ⟶ Q` of cosimplicial simplicial
sets with linear structures (linear codegeneracies and positive cofaces), linear in each
degree, and with a simplicial linear section in each degree, is a Reedy fibration: every
relative matching map is a Kan fibration. -/
theorem reedyFib_of_linearHom {LK : LinearStructure R' K} {LQ : LinearStructure R' Q}
    {q : K ⟶ Q} (h : LinearHom LK LQ q) (sec : ∀ n, LQ.M n ⟶ LK.M n)
    (hsec : ∀ n, sec n ≫ h.f n = 𝟙 _) :
    reedyFib reedy SSet.{u} q := by
  intro x
  induction x using SimplexCategory.rec with | _ n => ?_
  rcases n with _ | k
  · -- degree `0`: the matching objects are terminal
    have := isIso_pullback_fst_of_isTerminal (matchMap reedy Q ⦋0⦌) (matchFMap reedy q ⦋0⦌)
      (isTerminalMatchFZero K) (isTerminalMatchFZero Q)
    refine ((fibrations SSet.{u}).arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk (f := CategoryTheory.Arrow.mk (relMatch reedy q ⦋0⦌))
        (g := CategoryTheory.Arrow.mk (q.app ⦋0⦌)) (Iso.refl _)
        (asIso (pullback.fst (matchMap reedy Q ⦋0⦌) (matchFMap reedy q ⦋0⦌))) ?_)).2
      (fibration_of_linear_section h 0 (sec 0) (hsec 0))
    simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right, Iso.refl_hom, Category.id_comp, CategoryTheory.Arrow.mk_hom,
      asIso_hom]
    exact (relMatch_fst reedy q ⦋0⦌).symm
  · -- degree `k + 1`: the relative matching module and its section
    let mQ := LQ.matchingMapMod k
    let mm := h.matchingModMap k
    let mK := LK.matchingMapMod k
    let lift : LK.M (k + 1) ⟶ pullback mQ mm :=
      pullback.lift (h.f (k + 1)) mK (h.matchingMapMod_comp k).symm
    let σ : pullback mQ mm ⟶ LK.M (k + 1) :=
      pullback.fst mQ mm ≫ sec (k + 1) +
        (pullback.snd mQ mm - pullback.fst mQ mm ≫ sec (k + 1) ≫ mK) ≫ LK.matchingSection k
    have hσ : σ ≫ lift = 𝟙 _ := by
      apply pullback.hom_ext
      · simp only [σ, lift, Category.assoc, pullback.lift_fst, Category.id_comp,
          Preadditive.add_comp, Preadditive.sub_comp, h.matchingSection_comp, hsec,
          Category.comp_id]
        have h1 : pullback.snd mQ mm ≫ mm = pullback.fst mQ mm ≫ mQ := pullback.condition.symm
        have h2 : mK ≫ mm = h.f (k + 1) ≫ mQ := h.matchingMapMod_comp k
        have h3 : sec (k + 1) ≫ mK ≫ mm = mQ := by
          rw [h2, ← Category.assoc, hsec, Category.id_comp]
        rw [← Category.assoc (pullback.snd mQ mm), h1, reassoc_of% h3, Category.assoc, sub_self,
          add_zero]
      · have h4 : LK.matchingSection k ≫ mK = 𝟙 _ := LK.matchingSection_spec k
        simp only [σ, lift, Category.assoc, pullback.lift_snd, Category.id_comp,
          Preadditive.add_comp, Preadditive.sub_comp, h4, Category.comp_id]
        abel
    have hfib := (HornFillers.fibration_of_section_moduleCat lift σ hσ).mem
    -- transport to the categorical relative matching map
    have hPB : IsPullback (pullback.fst mQ mm) (pullback.snd mQ mm) mQ mm :=
      IsPullback.of_hasPullback mQ mm
    let Φ := (Functor.whiskeringRight SimplexCategoryᵒᵖ (ModuleCat.{u} R') (Type u)).obj
      (forget (ModuleCat.{u} R'))
    have hPB' := hPB.map Φ
    -- the isomorphic cospan of concrete matching objects
    have hcospan : IsPullback
        (Functor.whiskerRight (pullback.fst mQ mm) (forget _) ≫ (LQ.e (k + 1)).hom)
        (Functor.whiskerRight (pullback.snd mQ mm) (forget _) ≫ (LK.matchingIso k).hom ≫
          (matchFIso K k).hom)
        (matchMap reedy Q ⦋k + 1⦌) (matchFMap reedy q ⦋k + 1⦌) := by
      refine IsPullback.of_iso hPB' (Iso.refl _) (LQ.e (k + 1))
        ((LK.matchingIso k) ≪≫ matchFIso K k) ((LQ.matchingIso k) ≪≫ matchFIso Q k)
        (by simp [Φ]) (by simp [Φ]) ?_ ?_
      · simp only [Iso.trans_hom, Φ]
        rw [← matchingMapSSet_matchFIso, ← Category.assoc ((LQ.e (k + 1)).hom),
          ← LQ.matchingIso_comm]
        rfl
      · simp only [Iso.trans_hom, Φ]
        rw [Category.assoc, matchFIso_hom_matchFMap, ← Category.assoc, ← Category.assoc,
          ← h.matchingIso_comm, Category.assoc]
        rfl
    refine ((fibrations SSet.{u}).arrow_mk_iso_iff
      (CategoryTheory.Arrow.isoMk (LK.e (k + 1)) hcospan.isoPullback ?_)).1 hfib
    apply pullback.hom_ext
    · simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right, CategoryTheory.Arrow.mk_hom, Category.assoc,
        IsPullback.isoPullback_hom_fst, relMatch_fst]
      rw [← Category.assoc, ← Functor.whiskerRight_comp, pullback.lift_fst]
      exact (h.comm (k + 1)).symm
    · simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right, CategoryTheory.Arrow.mk_hom, Category.assoc,
        IsPullback.isoPullback_hom_snd, relMatch_snd]
      rw [← Category.assoc, ← Functor.whiskerRight_comp, pullback.lift_snd,
        ← Category.assoc, LK.matchingIso_comm, Category.assoc, matchingMapSSet_matchFIso]

end ReedyFib

end StableAdams.ArithmeticFractureSquare.AffineProducts
