module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.MooreFibration
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.MooreHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre of the homotopy limit is the homotopy limit of the fibres

* `MooreAcyclic G`: every Moore cycle of the simplicial module `G` bounds, on elements;
  `mooreAcyclic_iff_subsingleton`: equivalently every homology module of the normalized Moore
  complex is trivial.
* `fibreAcyclic_iff_of_kernel`: for `ι : K ⟶ A` levelwise injective with image `ker f`,
  `FibreAcyclic f ↔ MooreAcyclic K`.
* `kerDiag β`, `kerDiagι β`: the objectwise kernel diagram of `β : F ⟶ G` and its inclusion.
* **`holimM_fibreAcyclic_iff`**: `FibreAcyclic (holimM β) ↔ MooreAcyclic (holimM (kerDiag β))`
  (`holimM` of the kernel diagram is the kernel of `holimM β`).
* **`holim_isWeak_iff_kernel`**: for objectwise surjective `β`, `holim` of the underlying map is weak
  iff `holimM (kerDiag β)` is Moore-acyclic and `H₀(holimM β)` is surjective.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra
  StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim ModuleHomology

section acyclic

variable {R : Type u} [Ring R]

/-- **Moore-acyclicity** of a simplicial module, on elements. -/
def MooreAcyclic (G : SimplicialObject (ModuleCat.{w} R)) : Prop :=
  (∀ x : G _⦋0⦌, ∃ v : G _⦋1⦌, (G.δ 1).hom v = 0 ∧ (G.δ 0).hom v = x) ∧
  ∀ (n : ℕ) (x : G _⦋n + 1⦌), (∀ i : Fin (n + 2), (G.δ i).hom x = 0) →
    ∃ v : G _⦋n + 2⦌, (∀ i : Fin (n + 2), (G.δ i.succ).hom v = 0) ∧ (G.δ 0).hom v = x

/-- Moore-acyclicity is the vanishing of all homology modules of the normalized Moore complex. -/
theorem mooreAcyclic_iff_subsingleton (G : SimplicialObject (ModuleCat.{w} R)) :
    MooreAcyclic G ↔ ∀ n, Subsingleton ((moore G).homology n) := by
  constructor
  · rintro ⟨h0, h⟩ n
    refine ⟨fun c c' => ?_⟩
    cases n with
    | zero =>
      obtain ⟨a, rfl⟩ := clsOf₀_surjective c
      obtain ⟨a', rfl⟩ := clsOf₀_surjective c'
      obtain ⟨v, hv1, hv0⟩ := h0 (a - a')
      exact (clsOf₀_eq_iff _ _).2 ⟨v, hv1, hv0⟩
    | succ n =>
      obtain ⟨y, hy, rfl⟩ := clsOf_surjective c
      obtain ⟨y', hy', rfl⟩ := clsOf_surjective c'
      obtain ⟨v, hv, hv0⟩ := h n (y - y') fun i => by rw [map_sub, hy, hy', sub_zero]
      exact (clsOf_eq_iff _ _ _ _).2 ⟨v, hv, hv0⟩
  · intro h
    refine ⟨fun x => ?_, fun n x hx => ?_⟩
    · obtain ⟨v, hv1, hv0⟩ := (clsOf₀_eq_iff x 0).1 ((h 0).elim _ _)
      exact ⟨v, hv1, by rw [hv0, sub_zero]⟩
    · obtain ⟨v, hv, hv0⟩ := (clsOf_eq_iff x 0 hx (zero_cyc G n)).1 ((h (n + 1)).elim _ _)
      exact ⟨v, hv, by rw [hv0, sub_zero]⟩

/-- **The fibre is acyclic iff a kernel is.** -/
theorem fibreAcyclic_iff_of_kernel {K A B : SimplicialObject (ModuleCat.{w} R)} (ι : K ⟶ A)
    (f : A ⟶ B) (hinj : ∀ m, Function.Injective (ι.app m).hom)
    (hker : ∀ m (a : A.obj m), (f.app m).hom a = 0 ↔ ∃ k, (ι.app m).hom k = a) :
    FibreAcyclic f ↔ MooreAcyclic K := by
  have hz : ∀ {m} (k : K.obj m), (ι.app m).hom k = 0 → k = 0 := fun k hk =>
    hinj _ (by rw [hk, map_zero])
  have hf0 : ∀ {m} (k : K.obj m), (f.app m).hom ((ι.app m).hom k) = 0 := fun k =>
    (hker _ _).2 ⟨k, rfl⟩
  constructor
  · rintro ⟨hF0, hF⟩
    refine ⟨fun k => ?_, fun n k hk => ?_⟩
    · obtain ⟨v, hv1, hfv, hv0⟩ := hF0 _ (hf0 k)
      obtain ⟨w', rfl⟩ := (hker _ _).1 hfv
      refine ⟨w', hz _ ?_, hinj _ ?_⟩
      · rw [← app_δ_apply]; exact hv1
      · rw [← app_δ_apply]; exact hv0
    · obtain ⟨v, hv, hfv, hv0⟩ := hF n _ (fun i => by rw [app_δ_apply, hk, map_zero]) (hf0 k)
      obtain ⟨w', rfl⟩ := (hker _ _).1 hfv
      refine ⟨w', fun i => hz _ ?_, hinj _ ?_⟩
      · rw [← app_δ_apply]; exact hv i
      · rw [← app_δ_apply]; exact hv0
  · rintro ⟨hK0, hK⟩
    refine ⟨fun x hx => ?_, fun n x hx hfx => ?_⟩
    · obtain ⟨k, rfl⟩ := (hker _ _).1 hx
      obtain ⟨v, hv1, hv0⟩ := hK0 k
      exact ⟨(ι.app _).hom v, by rw [app_δ_apply, hv1, map_zero], hf0 v, by rw [app_δ_apply, hv0]⟩
    · obtain ⟨k, rfl⟩ := (hker _ _).1 hfx
      obtain ⟨v, hv, hv0⟩ := hK n k (fun i => hz _ (by rw [← app_δ_apply]; exact hx i))
      exact ⟨(ι.app _).hom v, fun i => by rw [app_δ_apply, hv, map_zero], hf0 v,
        by rw [app_δ_apply, hv0]⟩

end acyclic

section diagram

variable {R : Type u} [Ring R] {J : Type u₁} [Category.{v₁} J]
  {F G : J ⥤ SimplicialObject (ModuleCat.{w} R)} (β : F ⟶ G)

lemma β_map_apply {j j' : J} (g : j ⟶ j') (m : SimplexCategoryᵒᵖ) (a : (F.obj j).obj m) :
    ((β.app j').app m).hom (((F.map g).app m).hom a) =
      ((G.map g).app m).hom (((β.app j).app m).hom a) := by
  change ((F.map g ≫ β.app j').app m).hom a = ((β.app j ≫ G.map g).app m).hom a
  rw [β.naturality]

/-- The kernel map along an arrow of the diagram. -/
def kerDiagMap {j j' : J} (g : j ⟶ j') : kerS (β.app j) ⟶ kerS (β.app j') where
  app m := ModuleCat.ofHom (((F.map g).app m).hom.restrict fun a ha => by
    rw [LinearMap.mem_ker] at ha ⊢
    rw [β_map_apply, ha, map_zero])
  naturality m m' θ := by
    ext x : 2
    apply Subtype.ext
    exact app_map_apply (F.map g) θ x.1

/-- **The objectwise kernel diagram.** -/
def kerDiag : J ⥤ SimplicialObject (ModuleCat.{w} R) where
  obj j := kerS (β.app j)
  map g := kerDiagMap β g
  map_id j := by
    ext m x : 3
    apply Subtype.ext
    change ((F.map (𝟙 j)).app m).hom x.1 = x.1
    rw [F.map_id]; rfl
  map_comp g g' := by
    ext m x : 3
    apply Subtype.ext
    change ((F.map (g ≫ g')).app m).hom x.1 = ((F.map g').app m).hom (((F.map g).app m).hom x.1)
    rw [F.map_comp]; rfl

/-- The inclusion of the kernel diagram. -/
def kerDiagι : kerDiag β ⟶ F where
  app j := kerι (β.app j)

/-- **`holimM` of the kernel diagram is the kernel of `holimM β`.** -/
theorem holimM_fibreAcyclic_iff :
    FibreAcyclic ((holimM R J).map β) ↔ MooreAcyclic ((holimM R J).obj (kerDiag β)) := by
  refine fibreAcyclic_iff_of_kernel ((holimM R J).map (kerDiagι β)) _ (fun m s t hst => ?_)
    (fun m a => ⟨fun ha => ?_, ?_⟩)
  · apply Subtype.ext
    funext j l x
    have := congrArg (fun r : famSub F m.unop => (r.1 j l x).down) hst
    exact ULift.ext (Subtype.ext this)
  · have hv : ∀ j l x, ((β.app j).app l).hom (a.1 j l x).down = 0 := fun j l x =>
      congrArg (fun r : famSub G m.unop => (r.1 j l x).down) ha
    refine ⟨⟨fun j l x => ⟨⟨(a.1 j l x).down, hv j l x⟩⟩, fun j _ _ g x => Subtype.ext (a.2.1 j g x),
      fun g l x => Subtype.ext (a.2.2 g l x)⟩, ?_⟩
    rfl
  · rintro ⟨k, rfl⟩
    apply Subtype.ext
    funext j l x
    exact ULift.ext (k.1 j l x).down.2

/-- **The fibre criterion in kernel form** for objectwise surjective maps of diagrams. -/
theorem holim_isWeak_iff_kernel (hβ : ∀ j m, Function.Surjective ((β.app j).app m).hom) :
    SSetW.IsWeakEquivalence ((holim J).map (Functor.whiskerRight β
        ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{w} R))))) ↔
      MooreAcyclic ((holimM R J).obj (kerDiag β)) ∧ H0Surj ((holimM R J).map β) := by
  rw [holim_isWeak_iff_fibre_of_surjective β hβ, holimM_fibreAcyclic_iff]

end diagram

end HolimTot

end StableAdams.EtaleHomotopyType
