module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.PiBijectiveFibration
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Contractible Kan complexes and boundary gluing

* `boundary_exists_desc'`, `boundary_exists_desc`: gluing compatible faces into a map out of
  `∂Δ[n]` (after J. Riou, `TopCatModelCategory/SSet/Boundary.lean`, via Mathlib's
  multicoequalizer description of subcomplex unions).
* `subsingleton_π_of_rlp_I`: if `G ⟶ Δ[0]` is a trivial fibration, every simplicial homotopy
  set of `G` is a singleton (after Riou, `KanComplexKeyLemma.lean`).
* `π0Equiv`: `KanCx.π X 0 x ≃ π₀ X`, naturally.
* transport lemmas for `KanCx.mapπ` (isomorphisms, base point equalities).
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

namespace Milnor

/-! ### Maps out of the boundary -/

lemma boundary_multicoequalizerDiagram (n : ℕ) :
    Subcomplex.MulticoequalizerDiagram (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
      (fun j : Fin (n + 1) ↦ stdSimplex.face {j}ᶜ) (fun j k ↦ stdSimplex.face {j, k}ᶜ) where
  iSup_eq := by rw [boundary_eq_iSup]
  eq_inf j k := by
    rw [stdSimplex.face_inter_face]
    congr
    aesop

/-- `∂Δ[n]` is the multicoequalizer of its codimension-one faces. -/
noncomputable def boundaryIsColimit (n : ℕ) :=
  (boundary_multicoequalizerDiagram.{u} n).isColimit'

lemma boundary_exists_desc' {X : SSet.{u}} {n : ℕ}
    (f : ∀ (j : Fin (n + 1)), (stdSimplex.face {j}ᶜ : SSet.{u}) ⟶ X)
    (hf : ∀ (j k : Fin (n + 1)) (_ : j < k),
      Subcomplex.homOfLE (show stdSimplex.face {j, k}ᶜ ≤ _ by
        simp [stdSimplex.face_le_face_iff]) ≫ f j =
      Subcomplex.homOfLE (show stdSimplex.face {j, k}ᶜ ≤ _ by
        simp [stdSimplex.face_le_face_iff]) ≫ f k) :
    ∃ (φ : (∂Δ[n] : SSet.{u}) ⟶ X), ∀ j, boundary.faceι j ≫ φ = f j :=
  ⟨(boundaryIsColimit n).desc (Multicofork.ofπ _ _ f (fun s ↦ hf _ _ s.2)), fun j ↦
    (boundaryIsColimit n).fac _ (.right j)⟩

lemma boundary_exists_desc {X : SSet.{u}} {n : ℕ} (f : Fin (n + 3) → ((Δ[n + 1] : SSet.{u}) ⟶ X))
    (hf : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ f j =
        stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ f k) :
    ∃ (φ : (∂Δ[n + 2] : SSet.{u}) ⟶ X), ∀ j, boundary.ι j ≫ φ = f j := by
  obtain ⟨φ, hφ⟩ := boundary_exists_desc' (n := n + 2)
    (f := fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫ f j) (fun j k hjk ↦ by
      rw [stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_pred_assoc _ _ hjk,
        stdSimplex.homOfLE_faceSingletonComplIso_inv_eq_facePairComplIso_inv_δ_castPred_assoc _ _ hjk,
        hf _ _ hjk])
  exact ⟨φ, fun j ↦ by
    rw [← cancel_epi (stdSimplex.faceSingletonComplIso j).inv, ← hφ,
      boundary.faceSingletonComplIso_inv_ι_assoc]⟩

/-- A map `∂Δ[1] ⟶ X` from two vertices. -/
lemma boundary₁_exists_desc {X : SSet.{u}} (x₀ x₁ : X _⦋0⦌) :
    ∃ (φ : (∂Δ[1] : SSet.{u}) ⟶ X), boundary.ι 1 ≫ φ = SSet.const x₀ ∧
      boundary.ι 0 ≫ φ = SSet.const x₁ := by
  obtain ⟨φ, hφ⟩ := boundary_exists_desc' (n := 1)
    (f := fun j ↦ (stdSimplex.faceSingletonComplIso j).inv ≫
      SSet.const (if j = 0 then x₁ else x₀)) (fun j k hjk ↦ by
      ext m ⟨z, hz⟩
      exfalso
      induction m using Opposite.rec with | op m => ?_
      induction m using SimplexCategory.rec with | _ m => ?_
      have h0 := hz (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin (m + 1))))
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at h0
      apply h0
      have : j = 0 ∧ k = 1 := by omega
      obtain ⟨rfl, rfl⟩ := this
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (stdSimplex.asOrderHom z 0) with h | h
      · exact Or.inl h
      · exact Or.inr h)
  refine ⟨φ, ?_, ?_⟩
  · rw [← cancel_epi (stdSimplex.faceSingletonComplIso 1).inv,
      boundary.faceSingletonComplIso_inv_ι_assoc, hφ, comp_const, comp_const]
    rfl
  · rw [← cancel_epi (stdSimplex.faceSingletonComplIso 0).inv,
      boundary.faceSingletonComplIso_inv_ι_assoc, hφ, comp_const, comp_const]
    rfl

/-! ### Degree zero -/

section Zero

variable {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]

/-- `π X 0 x ≃ π₀ X`. -/
noncomputable def π0Equiv (x : X _⦋0⦌) : KanCx.π X 0 x ≃ X.π₀ :=
  Equiv.ofBijective
    (Quotient.lift (s := KanCx.relSetoid X 0 x) (fun f => π₀.mk (yonedaEquiv f.map))
      fun _ _ ⟨r⟩ => π₀_eq_of_relStruct₀ r)
    ⟨fun a b h => by
      obtain ⟨f, rfl⟩ := KanCx.π.mk_surjective a
      obtain ⟨g, rfl⟩ := KanCx.π.mk_surjective b
      exact KanCx.π.mk_eq_mk_iff.2 ((nonempty_relStruct₀_iff_π₀ f g).2 h),
     fun c => by
      obtain ⟨a, rfl⟩ := π₀.mk_surjective c
      refine ⟨KanCx.π.mk (pt0 x a), ?_⟩
      change π₀.mk (yonedaEquiv (yonedaEquiv.symm a)) = _
      rw [Equiv.apply_symm_apply]⟩

lemma π0Equiv_mk (x : X _⦋0⦌) (f : X.PtSimplex 0 x) :
    π0Equiv x (KanCx.π.mk f) = π₀.mk (yonedaEquiv f.map) := rfl

lemma π0Equiv_naturality (g : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : g.app _ x = y)
    (a : KanCx.π X 0 x) :
    π0Equiv y (KanCx.mapπ g h a) = SSet.mapπ₀ g (π0Equiv x a) := by
  obtain ⟨f, rfl⟩ := KanCx.π.mk_surjective a
  rw [KanCx.mapπ_mk, π0Equiv_mk, π0Equiv_mk, KanCx.push_map, yonedaEquiv_comp, SSet.mapπ₀_mk]

lemma bijective_mapπ_zero_iff (g : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : g.app _ x = y) :
    Function.Bijective (KanCx.mapπ (n := 0) g h) ↔ Function.Bijective (SSet.mapπ₀ g) :=
  bijective_iff_of_conj (π0Equiv x) (π0Equiv y) (π0Equiv_naturality g h)

end Zero

/-! ### Transport of `mapπ` -/

section Transport

variable {X Y Z : SSet.{u}} [KanComplex X] [KanComplex Y] [KanComplex Z] {n : ℕ}

lemma bijective_mapπ_of_eq_id (f : X ⟶ X) (hf : f = 𝟙 X) {x y : X _⦋0⦌} (h : f.app _ x = y) :
    Function.Bijective (KanCx.mapπ (n := n) f h) := by
  subst hf; subst h
  exact ⟨fun a b hab => by rwa [KanCx.mapπ_id, KanCx.mapπ_id] at hab,
    fun a => ⟨a, KanCx.mapπ_id a⟩⟩

lemma bijective_mapπ_iff_of_eq (f : X ⟶ Y) {x : X _⦋0⦌} {y y' : Y _⦋0⦌} (h : f.app _ x = y)
    (h' : f.app _ x = y') :
    Function.Bijective (KanCx.mapπ (n := n) f h) ↔ Function.Bijective (KanCx.mapπ (n := n) f h') := by
  subst h; subst h'; rfl

lemma bijective_mapπ_of_basepoint (f : X ⟶ Y) {x x' : X _⦋0⦌} (hx : x = x')
    (h : Function.Bijective (KanCx.mapπ (n := n) f (rfl : f.app _ x = f.app _ x))) :
    Function.Bijective (KanCx.mapπ (n := n) f (rfl : f.app _ x' = f.app _ x')) := by
  subst hx; exact h

lemma mapπ_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (h : f.app _ x = y) (h' : g.app _ y = z) (hfg : (f ≫ g).app _ x = z) (a : KanCx.π X n x) :
    KanCx.mapπ g h' (KanCx.mapπ f h a) = KanCx.mapπ (f ≫ g) hfg a :=
  KanCx.mapπ_comp f g h h' a

/-- An isomorphism of Kan complexes is bijective on `π`. -/
lemma bijective_mapπ_of_iso (e : X ≅ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : e.hom.app _ x = y) :
    Function.Bijective (KanCx.mapπ (n := n) e.hom h) := by
  have h' : e.inv.app _ y = x := by
    rw [← h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id _) x
  have h1 := bijective_mapπ_of_eq_id (n := n) (e.hom ≫ e.inv) e.hom_inv_id
    (x := x) (y := x) (by rw [comp_app, ConcreteCategory.comp_apply, h, h'])
  have h2 := bijective_mapπ_of_eq_id (n := n) (e.inv ≫ e.hom) e.inv_hom_id
    (x := y) (y := y) (by rw [comp_app, ConcreteCategory.comp_apply, h', h])
  refine ⟨fun a b hab => h1.1 ?_, fun c => ?_⟩
  · rw [← mapπ_comp_apply e.hom e.inv h h', ← mapπ_comp_apply e.hom e.inv h h', hab]
  · obtain ⟨d, hd⟩ := h2.2 c
    exact ⟨KanCx.mapπ e.inv h' d, by
      rw [mapπ_comp_apply e.inv e.hom h' h (by rw [comp_app, ConcreteCategory.comp_apply, h', h]), hd]⟩

/-- Bijectivity from a commutative square with bijective sides. -/
lemma bijective_of_square {A B C D : Type*} {g : A → B} {c : A → C} {c' : B → D} {k : C → D}
    (w : ∀ a, c' (g a) = k (c a)) (hc : Function.Bijective c) (hc' : Function.Bijective c')
    (hk : Function.Bijective k) : Function.Bijective g := by
  refine ⟨fun a b hab => hc.1 (hk.1 ?_), fun z => ?_⟩
  · rw [← w, ← w, hab]
  · obtain ⟨a, ha⟩ := (hk.comp hc).2 (c' z)
    exact ⟨a, hc'.1 (by rw [w]; exact ha)⟩

end Transport

/-! ### Trivial fibrations to the point -/

/-- A fibre of a trivial fibration is trivial. -/
lemma rlp_I_fibre {E B : SSet.{u}} {p : E ⟶ B} (hp : I.rlp p) (y : B _⦋0⦌)
    (q : (fibre p y : SSet.{u}) ⟶ Δ[0]) : I.rlp q := by
  rintro _ _ _ ⟨n⟩
  have := hp _ (boundary_ι_mem_I n)
  refine ⟨fun {t b} sq => ?_⟩
  have sq' : CommSq (t ≫ (fibre p y).ι) (∂Δ[n]).ι p (SSet.const y) :=
    ⟨by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]⟩
  exact ⟨⟨{ l := liftFibre y sq'.lift (by rw [sq'.fac_right])
            fac_left := by
              rw [← cancel_mono (fibre p y).ι, Category.assoc, liftFibre_ι, sq'.fac_left]
            fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩

section Contractible

variable {G : SSet.{u}} {p : G ⟶ Δ[0]} (hp : I.rlp p)

include hp

lemma kanComplex_of_rlp_I : KanComplex G := by
  have : Fibration p := by
    rw [modelCategoryQuillen.fibration_iff]
    exact rlp_I_le_rlp_J _ hp
  exact (isFibrant_iff_of_isTerminal p stdSimplex.isTerminalObj₀).2 inferInstance

lemma nonempty_of_rlp_I : Nonempty (G _⦋0⦌) := by
  have := hp _ (boundary_ι_mem_I 0)
  have sq : CommSq (Subcomplex.homOfLE boundary_zero.le ≫ Subcomplex.isInitialBot.to G)
      (∂Δ[0]).ι p (𝟙 _) := ⟨boundary.hom_ext₀⟩
  exact ⟨yonedaEquiv sq.lift⟩

lemma subsingleton_π₀_of_rlp_I : Subsingleton G.π₀ where
  allEq a b := by
    obtain ⟨x₀, rfl⟩ := π₀.mk_surjective a
    obtain ⟨x₁, rfl⟩ := π₀.mk_surjective b
    obtain ⟨φ, h₁, h₀⟩ := boundary₁_exists_desc x₀ x₁
    have := hp _ (boundary_ι_mem_I 1)
    have sq : CommSq φ (∂Δ[1]).ι p (stdSimplex.isTerminalObj₀.from _) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have e := Edge.mk' (yonedaEquiv sq.lift)
    rw [← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp, ← boundary.ι_ι_assoc, ← boundary.ι_ι_assoc,
      sq.fac_left, h₁, h₀] at e
    rw [yonedaEquiv_const, yonedaEquiv_const] at e
    exact π₀.sound e

lemma subsingleton_π_of_rlp_I [KanComplex G] (n : ℕ) (x : G _⦋0⦌) :
    Subsingleton (KanCx.π G n x) := by
  obtain _ | n := n
  · have := subsingleton_π₀_of_rlp_I hp
    exact (π0Equiv x).subsingleton
  suffices ∀ (s : KanCx.π G (n + 1) x), s = 1 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro s
  obtain ⟨s, rfl⟩ := KanCx.π.mk_surjective s
  rw [KanCx.π.one_def, KanCx.π.mk_eq_mk_iff]
  obtain ⟨φ, hφ⟩ := boundary_exists_desc (n := n)
    (fun i => if i = 0 then s.map else SSet.const x) (fun j k hjk => by
      have hk : k ≠ 0 := Fin.ne_zero_of_lt hjk
      rw [ite_eq_right hk, comp_const]
      split_ifs
      · exact PtSimplex.δ_map _ _
      · exact comp_const _ _)
  have := hp _ (boundary_ι_mem_I (n + 2))
  have sq : CommSq φ (∂Δ[n + 2]).ι p (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hδ (i : Fin (n + 3)) : stdSimplex.δ i ≫ sq.lift = if i = 0 then s.map else SSet.const x := by
    rw [← boundary.ι_ι_assoc, sq.fac_left, hφ]
  exact ⟨{ map := sq.lift
           δ_castSucc_map := by simpa using hδ 0
           δ_succ_map := by
             refine (hδ 1).trans ?_
             rw [ite_eq_right (by simp)]
             rfl
           δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
           δ_map_of_gt := fun j hj => by
             rw [hδ j, ite_eq_right]
             rintro rfl
             exact absurd hj (Fin.not_lt_zero _) }⟩

end Contractible

lemma rlp_I_id_stdSimplex_zero : I.rlp (𝟙 (Δ[0] : SSet.{u})) :=
  fun _ _ _ _ => inferInstance

instance subsingleton_π_stdSimplex_zero (n : ℕ) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    Subsingleton (KanCx.π (Δ[0] : SSet.{u}) n x) :=
  subsingleton_π_of_rlp_I rlp_I_id_stdSimplex_zero n x

instance subsingleton_π₀_stdSimplex_zero : Subsingleton (Δ[0] : SSet.{u}).π₀ :=
  subsingleton_π₀_of_rlp_I rlp_I_id_stdSimplex_zero

/-- Criterion: a Kan complex with a single component and all homotopy sets trivial is
`KanW`-contractible. -/
lemma kanW_toPt {G : SSet.{u}} [KanComplex G] (x₀ : G _⦋0⦌) (h₀ : Subsingleton G.π₀)
    (h : ∀ (n : ℕ) (x : G _⦋0⦌), Subsingleton (KanCx.π G (n + 1) x)) :
    KanW (stdSimplex.isTerminalObj₀.from G) := by
  refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨π₀.mk x₀, Subsingleton.elim _ _⟩⟩,
    fun n x => ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨1, Subsingleton.elim _ _⟩⟩⟩

end Milnor

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
