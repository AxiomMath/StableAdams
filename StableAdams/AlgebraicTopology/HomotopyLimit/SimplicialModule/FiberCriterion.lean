module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre criterion for Moore-homology isomorphisms of simplicial modules

For a map `f : A ⟶ B` of simplicial `R`-modules whose underlying map is a Kan fibration:

* **`lift_normalized`**: every normalized chain of `B` in positive degree (all faces but `d₀`
  vanish) lifts to a normalized chain of `A` (the horn `Λ[n+1, 0]` lifting problem with zero
  horn).
* `FibreAcyclic f`: the fibre `ker f` has vanishing Moore homology in every degree, stated on
  elements (every cycle of `A` in the kernel of `f` bounds a normalized chain in the kernel).
* `H0Surj f`: `H₀(f)` is surjective, stated on elements.
* **`homology_isIso_iff_fibre`**: `f` is a Moore-homology isomorphism in all degrees iff
  `FibreAcyclic f ∧ H0Surj f` (the long exact sequence of the fibration, on elements).

For the module-valued homotopy limit:

* **`holimM_fibration`**: `holimM` of an objectwise Kan fibration is a Kan fibration
  (`HoLim.holim_fibration` through `holimMIso`).
* **`holim_isWeak_iff_fibre`**: for an objectwise Kan fibration `α`, the stage-type premise
  `holim (α)` weak holds iff the fibre of `holimM α` (the compatible families with values in
  `ker α`) is Moore-acyclic and `H₀(holimM α)` is surjective.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra SSet
  SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

section fibre

variable {R : Type u} [Ring R] {A B : SimplicialObject (ModuleCat.{w} R)} (f : A ⟶ B)

lemma app_δ_apply {n : ℕ} (i : Fin (n + 2)) (a : A _⦋n + 1⦌) :
    (B.δ i).hom ((f.app _).hom a) = (f.app _).hom ((A.δ i).hom a) := by
  change (f.app _ ≫ B.map (SimplexCategory.δ i).op).hom a = (A.map (SimplexCategory.δ i).op ≫ f.app _).hom a
  rw [f.naturality]

variable {f} in
lemma δ_succ_δ_zero {G : SimplicialObject (ModuleCat.{w} R)} {n : ℕ} (i : Fin (n + 1))
    (x : G _⦋n + 2⦌) :
    (G.δ i.succ).hom ((G.δ 0).hom x) = (G.δ 0).hom ((G.δ i.succ.succ).hom x) := by
  have := congrArg (fun φ => φ.hom x)
    (SimplicialObject.δ_comp_δ (X := G) (i := (0 : Fin (n + 2))) (j := i.succ) (Fin.zero_le _))
  simpa using this.symm

variable {f} in
lemma δ_zero_δ_zero {G : SimplicialObject (ModuleCat.{w} R)} {n : ℕ} (x : G _⦋n + 2⦌) :
    (G.δ 0).hom ((G.δ 0).hom x) = (G.δ 0).hom ((G.δ 1).hom x) := by
  have := congrArg (fun φ => φ.hom x)
    (SimplicialObject.δ_comp_δ (X := G) (i := (0 : Fin (n + 2))) (j := 0) le_rfl)
  simpa using this.symm

/-- **Lifting normalized chains along a Kan fibration.** -/
theorem lift_normalized [Fibration (Umap f)] (n : ℕ) (b : B _⦋n + 1⦌)
    (hb : ∀ i : Fin (n + 1), (B.δ i.succ).hom b = 0) :
    ∃ a : A _⦋n + 1⦌, (∀ i : Fin (n + 1), (A.δ i.succ).hom a = 0) ∧ (f.app _).hom a = b := by
  let t : (Λ[n + 1, 0] : SSet.{w}) ⟶ U A := SSet.const (zeroV A)
  have sq : CommSq t Λ[n + 1, 0].ι (Umap f) (SSet.yonedaEquiv.symm b) := ⟨by
    refine horn.hom_ext' fun j hj => ?_
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
    rw [← Category.assoc, ← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (f.app _).hom (SSet.yonedaEquiv (horn.ι 0 i.succ hj ≫ SSet.const (zeroV A))) = _
    rw [SSet.comp_const, yoneda_const_zero, map_zero]
    exact (hb i).symm⟩
  let l := sq.lift
  refine ⟨SSet.yonedaEquiv l, fun i => ?_, ?_⟩
  · have h := congrArg SSet.yonedaEquiv (horn.ι 0 i.succ (Fin.succ_ne_zero i) ≫= sq.fac_left)
    rw [← Category.assoc, horn.ι_ι, stdSimplex.yonedaEquiv_δ_comp, SSet.comp_const,
      yoneda_const_zero] at h
    exact h
  · have h := congrArg SSet.yonedaEquiv sq.fac_right
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h

/-- **The fibre of `f` is Moore-acyclic**, on elements: every cycle of `A` killed by `f` is the
`d₀` of a normalized chain killed by `f`. -/
def FibreAcyclic : Prop :=
  (∀ x : A _⦋0⦌, (f.app _).hom x = 0 →
    ∃ v : A _⦋1⦌, (A.δ 1).hom v = 0 ∧ (f.app _).hom v = 0 ∧ (A.δ 0).hom v = x) ∧
  ∀ (n : ℕ) (x : A _⦋n + 1⦌), (∀ i : Fin (n + 2), (A.δ i).hom x = 0) → (f.app _).hom x = 0 →
    ∃ v : A _⦋n + 2⦌, (∀ i : Fin (n + 2), (A.δ i.succ).hom v = 0) ∧ (f.app _).hom v = 0 ∧
      (A.δ 0).hom v = x

/-- **`H₀(f)` is surjective**, on elements. -/
def H0Surj : Prop :=
  ∀ b : B _⦋0⦌, ∃ (a : A _⦋0⦌) (v : B _⦋1⦌), (B.δ 1).hom v = 0 ∧ (B.δ 0).hom v = (f.app _).hom a - b

lemma cyc_map {n : ℕ} {y : A _⦋n + 1⦌} (hy : ∀ i : Fin (n + 2), (A.δ i).hom y = 0) :
    ∀ i : Fin (n + 2), (B.δ i).hom ((f.app _).hom y) = 0 := fun i => by
  rw [app_δ_apply, hy, map_zero]

lemma zero_cyc (G : SimplicialObject (ModuleCat.{w} R)) (n : ℕ) :
    ∀ i : Fin (n + 2), (G.δ i).hom (0 : G _⦋n + 1⦌) = 0 := fun _ => map_zero _

/-- **The fibre criterion.** -/
theorem homology_isIso_iff_fibre [Fibration (Umap f)] :
    (∀ n, IsIso (HomologicalComplex.homologyMap
      ((normalizedMooreComplex (ModuleCat.{w} R)).map f) n)) ↔ FibreAcyclic f ∧ H0Surj f := by
  constructor
  · intro h
    have hb : ∀ n, Function.Bijective (HomologicalComplex.homologyMap
        ((normalizedMooreComplex (ModuleCat.{w} R)).map f) n).hom := fun n =>
      (ConcreteCategory.isIso_iff_bijective _).1 (h n)
    -- injectivity in degree `m + 1` and surjectivity in degree `m + 2` kill the fibre in degree `m + 1`
    have key : ∀ (m : ℕ) (v : A _⦋m + 1⦌) (hv : ∀ i : Fin (m + 1), (A.δ i.succ).hom v = 0)
        (hfv : ∀ i : Fin (m + 2), (B.δ i).hom ((f.app _).hom v) = 0),
        ∃ v' : A _⦋m + 1⦌, (∀ i : Fin (m + 1), (A.δ i.succ).hom v' = 0) ∧
          (f.app _).hom v' = 0 ∧ (A.δ 0).hom v' = (A.δ 0).hom v := by
      intro m v hv hfv
      obtain ⟨c, hc⟩ := (hb (m + 1)).2 (clsOf B ((f.app _).hom v) hfv)
      obtain ⟨z, hz, rfl⟩ := clsOf_surjective c
      rw [homologyMap_clsOf f z hz (cyc_map f hz)] at hc
      obtain ⟨w, hw, hw0⟩ := (clsOf_eq_iff _ _ _ _).1 hc
      obtain ⟨w', hw', rfl⟩ := lift_normalized f (m + 1) w hw
      refine ⟨v - z + (A.δ 0).hom w', fun i => ?_, ?_, ?_⟩
      · rw [map_add, map_sub, hv, hz, δ_succ_δ_zero, hw', map_zero, sub_zero, add_zero]
      · rw [map_add, map_sub, ← app_δ_apply, hw0]; abel
      · rw [map_add, map_sub, hz 0, δ_zero_δ_zero, show (A.δ 1).hom w' = 0 from hw' 0, map_zero, sub_zero, add_zero]
    refine ⟨⟨fun x hx => ?_, fun n x hx hfx => ?_⟩, fun b => ?_⟩
    · have e : clsOf₀ A x = clsOf₀ A 0 := (hb 0).1 (by
        rw [homologyMap_clsOf₀, homologyMap_clsOf₀, hx, map_zero])
      obtain ⟨v, hv1, hv0⟩ := (clsOf₀_eq_iff _ _).1 e
      have hv : ∀ i : Fin 1, (A.δ i.succ).hom v = 0 := fun i => by
        rw [Fin.fin_one_eq_zero i]; exact hv1
      obtain ⟨v', hv', hfv', h0⟩ := key 0 v hv (fun i => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rw [app_δ_apply, hv0, sub_zero, hx]
        · rw [app_δ_apply, hv i, map_zero])
      exact ⟨v', hv' 0, hfv', by rw [h0, hv0, sub_zero]⟩
    · have e : clsOf A x hx = clsOf A 0 (zero_cyc A n) := (hb (n + 1)).1 (by
        rw [homologyMap_clsOf f x hx (cyc_map f hx), homologyMap_clsOf f 0 (zero_cyc A n)
          (cyc_map f (zero_cyc A n))]
        exact clsOf_congr (by rw [hfx, map_zero]) _ _)
      obtain ⟨v, hv, hv0⟩ := (clsOf_eq_iff _ _ _ _).1 e
      obtain ⟨v', hv', hfv', h0⟩ := key (n + 1) v hv (fun i => by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rw [app_δ_apply, hv0, sub_zero, hfx]
        · rw [app_δ_apply, hv i, map_zero])
      exact ⟨v', hv', hfv', by rw [h0, hv0, sub_zero]⟩
    · obtain ⟨c, hc⟩ := (hb 0).2 (clsOf₀ B b)
      obtain ⟨a, rfl⟩ := clsOf₀_surjective c
      rw [homologyMap_clsOf₀] at hc
      obtain ⟨v, hv1, hv0⟩ := (clsOf₀_eq_iff _ _).1 hc
      exact ⟨a, v, hv1, hv0⟩
  · rintro ⟨⟨hF0, hF⟩, hS⟩ n
    rw [ConcreteCategory.isIso_iff_bijective]
    cases n with
    | zero =>
      refine ⟨fun c c' hcc => ?_, fun c => ?_⟩
      · obtain ⟨a, rfl⟩ := clsOf₀_surjective c
        obtain ⟨a', rfl⟩ := clsOf₀_surjective c'
        rw [homologyMap_clsOf₀, homologyMap_clsOf₀] at hcc
        obtain ⟨v, hv1, hv0⟩ := (clsOf₀_eq_iff _ _).1 hcc
        obtain ⟨v', hv', rfl⟩ := lift_normalized f 0 v (fun i => by
          rw [Fin.fin_one_eq_zero i]; exact hv1)
        obtain ⟨u, hu1, hfu, hu0⟩ := hF0 (a - a' - (A.δ 0).hom v') (by
          rw [map_sub, map_sub, ← app_δ_apply, hv0, sub_self])
        refine (clsOf₀_eq_iff _ _).2 ⟨v' + u, ?_, ?_⟩
        · rw [map_add, hu1, add_zero]; exact hv' 0
        · rw [map_add, hu0]; abel
      · obtain ⟨b, rfl⟩ := clsOf₀_surjective c
        obtain ⟨a, v, hv1, hv0⟩ := hS b
        exact ⟨clsOf₀ A a, by rw [homologyMap_clsOf₀]; exact (clsOf₀_eq_iff _ _).2 ⟨v, hv1, hv0⟩⟩
    | succ n =>
      refine ⟨fun c c' hcc => ?_, fun c => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := clsOf_surjective c
        obtain ⟨y', hy', rfl⟩ := clsOf_surjective c'
        rw [homologyMap_clsOf f y hy (cyc_map f hy), homologyMap_clsOf f y' hy' (cyc_map f hy')]
          at hcc
        obtain ⟨w, hw, hw0⟩ := (clsOf_eq_iff _ _ _ _).1 hcc
        obtain ⟨w', hw', rfl⟩ := lift_normalized f (n + 1) w hw
        obtain ⟨u, hu, hfu, hu0⟩ := hF n (y - y' - (A.δ 0).hom w') (fun i => by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
          · rw [map_sub, map_sub, hy, hy', δ_zero_δ_zero, show (A.δ 1).hom w' = 0 from hw' 0, map_zero, sub_zero, sub_zero]
          · rw [map_sub, map_sub, hy, hy', δ_succ_δ_zero, hw', map_zero, sub_zero, sub_zero])
          (by rw [map_sub, map_sub, ← app_δ_apply, hw0, sub_self])
        refine (clsOf_eq_iff _ _ _ _).2 ⟨w' + u, fun i => ?_, ?_⟩
        · rw [map_add, hw', hu, add_zero]
        · rw [map_add, hu0]; abel
      · obtain ⟨b, hb, rfl⟩ := clsOf_surjective c
        obtain ⟨a, ha, rfl⟩ := lift_normalized f n b (fun i => hb i.succ)
        have hfa : (f.app _).hom ((A.δ 0).hom a) = 0 := by rw [← app_δ_apply, hb 0]
        obtain ⟨u, hu, hfu, hu0⟩ : ∃ u : A _⦋n + 1⦌, (∀ i : Fin (n + 1), (A.δ i.succ).hom u = 0) ∧
            (f.app _).hom u = 0 ∧ (A.δ 0).hom u = (A.δ 0).hom a := by
          cases n with
          | zero =>
            obtain ⟨u, hu1, hfu, hu0⟩ := hF0 _ hfa
            exact ⟨u, fun i => by rw [Fin.fin_one_eq_zero i]; exact hu1, hfu, hu0⟩
          | succ m =>
            exact hF m _ (fun i => by
              rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
              · rw [δ_zero_δ_zero, show (A.δ 1).hom a = 0 from ha 0, map_zero]
              · rw [δ_succ_δ_zero, ha, map_zero]) hfa
        have hc : ∀ i : Fin (n + 2), (A.δ i).hom (a - u) = 0 := fun i => by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
          · rw [map_sub, hu0, sub_self]
          · rw [map_sub, ha, hu, sub_zero]
        refine ⟨clsOf A (a - u) hc, ?_⟩
        rw [homologyMap_clsOf f _ hc (cyc_map f hc)]
        exact clsOf_congr (by rw [map_sub, hfu, sub_zero]) _ _

end fibre

section holim

variable {R : Type u} [Ring R] {J : Type u₁} [Category.{v₁} J]
  {F G : J ⥤ SimplicialObject (ModuleCat.{w} R)}

/-- **`holimM` of an objectwise Kan fibration is a Kan fibration.** -/
theorem holimM_fibration (α : F ⟶ G) (hα : ∀ j, Fibration (Umap (α.app j))) :
    Fibration (Umap ((holimM R J).map α)) := by
  have : ∀ j, Fibration ((Functor.whiskerRight α
      ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R)))).app j) := hα
  have h := holim_fibration (J := J) (Functor.whiskerRight α
    ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))))
  rw [fibration_iff] at h ⊢
  exact ((SSet.modelCategoryQuillen.J.{max u₁ v₁ w}.rlp).arrow_mk_iso_iff (Arrow.isoMk (holimMIso F) (holimMIso G)
    (holimMIso_naturality α).symm)).2 h

/-- **The fibre criterion for the homotopy limit of an objectwise Kan fibration.** -/
theorem holim_isWeak_iff_fibre (α : F ⟶ G) (hα : ∀ j, Fibration (Umap (α.app j))) :
    SSetW.IsWeakEquivalence ((holim J).map (Functor.whiskerRight α
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))))) ↔
      FibreAcyclic ((holimM R J).map α) ∧ H0Surj ((holimM R J).map α) := by
  have := holimM_fibration α hα
  rw [holim_isWeak_iff_homology, homology_isIso_iff_fibre]

end holim

end HolimTot

end StableAdams.EtaleHomotopyType
