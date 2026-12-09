module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.LiftingConnectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of a limit of a tower of degreewise finite Kan complexes

For a tower `⋯ → T_{s+1} → T_s → ⋯ → T_0` of Kan complexes with a limit `L` (in the form of the
lifting and extensionality properties `TowerLim`), and a vertex `x` of `L`:

* `konig_seq`: König's lemma for sequences of finite nonempty types;
* **`exists_mapπ_eq_of_finite`**: if every `T_s` has finitely many `n`-simplices, every compatible
  family of classes in `π_n(T_s)` comes from `π_n(L)`;
* **`mapπ_injective_of_finite`**: if every `T_s` has finitely many `(n+1)`-simplices, two classes of
  `π_n(L)` with the same images in every `π_n(T_s)` are equal;
* `TowerLim.ofTot`: the Tot tower `Tot Z → Tot_s Z` satisfies `TowerLim`.

No `lim¹` term appears: the finiteness makes the set of witnesses at each stage finite, and
König's lemma picks a compatible family of witnesses.
-/

open CategoryTheory Limits Opposite Simplicial

universe u v

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet SSet.PtSimplex StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-- **König's lemma** for sequences of finite nonempty types. -/
theorem konig_seq {A : ℕ → Type v} [∀ n, Finite (A n)] [∀ n, Nonempty (A n)]
    (g : ∀ n, A (n + 1) → A n) : ∃ a : ∀ n, A n, ∀ n, g n (a (n + 1)) = a n := by
  let F : ℕᵒᵖ ⥤ Type v := Functor.ofOpSequence (X := A) (fun n => TypeCat.ofHom (g n))
  have : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => (inferInstance : Finite (A j.unop))
  have : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => (inferInstance : Nonempty (A j.unop))
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => s (Opposite.op n), fun n => ?_⟩
  have := hs (homOfLE (Nat.le_add_right n 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

/-- A limit of a tower of simplicial sets, as lifting and extensionality properties. -/
structure TowerLim (T : ℕ → SSet.{u}) (f : ∀ s, T (s + 1) ⟶ T s) (L : SSet.{u})
    (π : ∀ s, L ⟶ T s) : Prop where
  w : ∀ s, π (s + 1) ≫ f s = π s
  lift : ∀ (K : SSet.{u}) (g : ∀ s, K ⟶ T s), (∀ s, g (s + 1) ≫ f s = g s) →
    ∃ l : K ⟶ L, ∀ s, l ≫ π s = g s
  ext : ∀ {K : SSet.{u}} (l l' : K ⟶ L), (∀ s, l ≫ π s = l' ≫ π s) → l = l'

lemma finite_hom_stdSimplex (X : SSet.{u}) (n : ℕ) [Finite (X _⦋n⦌)] : Finite (Δ[n] ⟶ X) :=
  Finite.of_equiv _ SSet.yonedaEquiv.symm

section Tower

variable {T : ℕ → SSet.{u}} [∀ s, KanComplex (T s)] {f : ∀ s, T (s + 1) ⟶ T s}
  {L : SSet.{u}} [KanComplex L] {π : ∀ s, L ⟶ T s} (hT : TowerLim T f L π) (x : L _⦋0⦌)

omit [∀ s, KanComplex (T s)] [KanComplex L] in
include hT in
lemma TowerLim.vertex (s : ℕ) : (f s).app _ ((π (s + 1)).app _ x) = (π s).app _ x := by
  have := congrArg (fun φ => φ.app (op ⦋0⦌) x) (hT.w s)
  exact this

variable (π) in
/-- The representatives of a class at stage `s`. -/
abbrev RepAt (n : ℕ) (a : ∀ s, KanCx.π (T s) n ((π s).app _ x)) (s : ℕ) : Type u :=
  {g : Δ[n] ⟶ T s // ∃ hg : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ g =
    SSet.const ((π s).app _ x), KanCx.π.mk (mkPt _ g hg) = a s}

include hT in
/-- **Compatible families of classes come from the limit** (degreewise finite tower). -/
theorem exists_mapπ_eq_of_finite (n : ℕ) [∀ s, Finite ((T s) _⦋n⦌)]
    (a : ∀ s, KanCx.π (T s) n ((π s).app _ x))
    (ha : ∀ s, KanCx.mapπ (f s) (hT.vertex x s) (a (s + 1)) = a s) :
    ∃ b : KanCx.π L n x, ∀ s, KanCx.mapπ (π s) rfl b = a s := by
  have hne : ∀ s, Nonempty (RepAt π x n a s) := fun s => by
    obtain ⟨σ, hσ⟩ := KanCx.π.mk_surjective (a s)
    exact ⟨⟨σ.map, StableAdams.ArithmeticFractureSquare.BKCompleteness.boundary_ι_comp_ptSimplex σ, by rw [← hσ]; rfl⟩⟩
  have hfin : ∀ s, Finite (RepAt π x n a s) := fun s => by
    have := finite_hom_stdSimplex (T s) n
    exact Subtype.finite
  let g : ∀ s, RepAt π x n a (s + 1) → RepAt π x n a s := fun s r =>
    ⟨r.1 ≫ f s, by
      obtain ⟨hg, hr⟩ := r.2
      refine ⟨by rw [← Category.assoc, hg, SSet.const_comp, hT.vertex x s], ?_⟩
      refine Eq.trans ?_ ((congrArg (KanCx.mapπ (f s) (hT.vertex x s)) hr).trans (ha s))
      rw [KanCx.mapπ_mk]
      rfl⟩
  obtain ⟨r, hr⟩ := konig_seq g
  obtain ⟨l, hl⟩ := hT.lift _ (fun s => (r s).1) (fun s => congrArg Subtype.val (hr s))
  have hb : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ l = SSet.const x :=
    hT.ext _ _ fun s => by
      rw [Category.assoc, hl, SSet.const_comp]
      exact (r s).2.1
  refine ⟨KanCx.π.mk (mkPt x l hb), fun s => ?_⟩
  obtain ⟨hg, hrs⟩ := (r s).2
  rw [KanCx.mapπ_mk, ← hrs]
  congr 1
  ext : 1
  exact hl s

variable (π) in
/-- The homotopies between two classes at stage `s`. -/
abbrev RelAt (n : ℕ) (σ σ' : L.PtSimplex n x) (s : ℕ) : Type u :=
  {h : Δ[n + 1] ⟶ T s // stdSimplex.δ 0 ≫ h = σ.map ≫ π s ∧ stdSimplex.δ 1 ≫ h = σ'.map ≫ π s ∧
    ∀ j : Fin (n + 2), 1 < j.val → stdSimplex.δ j ≫ h = SSet.const ((π s).app _ x)}

include hT in
/-- **Classes with equal images at every stage are equal** (degreewise finite tower). -/
theorem mapπ_injective_of_finite (n : ℕ) [∀ s, Finite ((T s) _⦋n + 1⦌)]
    (b b' : KanCx.π L n x) (h : ∀ s, KanCx.mapπ (π s) rfl b = KanCx.mapπ (π s) rfl b') :
    b = b' := by
  obtain ⟨σ, rfl⟩ := KanCx.π.mk_surjective b
  obtain ⟨σ', rfl⟩ := KanCx.π.mk_surjective b'
  have hne : ∀ s, Nonempty (RelAt π x n σ σ' s) := fun s => by
    have := h s
    rw [KanCx.mapπ_mk, KanCx.mapπ_mk, KanCx.π.mk_eq_mk_iff] at this
    obtain ⟨H⟩ := this
    exact ⟨⟨H.map, RelStruct₀.δ_zero H, RelStruct₀.δ_one H, fun j hj => RelStruct₀.δ_of_gt H j hj⟩⟩
  have hfin : ∀ s, Finite (RelAt π x n σ σ' s) := fun s => by
    have h1 : Finite ((T s) _⦋n + 1⦌) := inferInstance
    have := @finite_hom_stdSimplex (T s) (n + 1) h1
    exact Finite.of_injective (fun r : RelAt π x n σ σ' s => r.1) Subtype.val_injective
  let g : ∀ s, RelAt π x n σ σ' (s + 1) → RelAt π x n σ σ' s := fun s r =>
    ⟨r.1 ≫ f s, by rw [← Category.assoc, r.2.1, Category.assoc, hT.w],
      by rw [← Category.assoc, r.2.2.1, Category.assoc, hT.w],
      fun j hj => by rw [← Category.assoc, r.2.2.2 j hj, SSet.const_comp, hT.vertex x s]⟩
  obtain ⟨r, hr⟩ := konig_seq g
  obtain ⟨l, hl⟩ := hT.lift _ (fun s => (r s).1) (fun s => congrArg Subtype.val (hr s))
  rw [KanCx.π.mk_eq_mk_iff]
  refine ⟨{
    map := l
    δ_castSucc_map := hT.ext _ _ fun s => ?_
    δ_succ_map := hT.ext _ _ fun s => ?_
    δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj => hT.ext _ _ fun s => ?_ }⟩
  · rw [Category.assoc, hl]
    exact (r s).2.1
  · rw [Category.assoc, hl]
    exact (r s).2.2.1
  · rw [Category.assoc, hl, SSet.const_comp]
    exact (r s).2.2.2 j (by simpa using Fin.lt_def.1 hj)

end Tower

/-! ### The Tot tower -/

section Tot

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness

variable (Z : CosimplicialObject SSet.{u})

lemma restr_eq_of_compat {K : SSet.{u}} (g : ∀ s, K ⟶ (TotS s).obj Z)
    (hg : ∀ s, g (s + 1) ≫ (totSSucc s).app Z = g s) (s t : ℕ) (hst : s ≤ t) :
    g t ≫ (totSRestr hst).app Z = g s := by
  induction t, hst using Nat.le_induction with
  | base => exact Category.comp_id _
  | succ t hst ih =>
    have e : (totSRestr (hst.trans (Nat.le_succ t))).app Z =
        (totSSucc t).app Z ≫ (totSRestr hst).app Z := rfl
    rw [e, ← Category.assoc, hg, ih]

/-- **The Tot tower is a limit tower.** -/
theorem TowerLim.ofTot :
    TowerLim (fun s => (TotS s).obj Z) (fun s => (totSSucc s).app Z) (Tot.obj Z)
      (fun s => (totToTotS s).app Z) where
  w _ := rfl
  lift K g hg := by
    let c : Cone (totTower Z) :=
      { pt := K
        π :=
          { app s := g s.unop
            naturality s t φ := by
              change 𝟙 K ≫ g t.unop = g s.unop ≫ (totSRestr (leOfHom φ.unop)).app Z
              rw [Category.id_comp, restr_eq_of_compat Z g hg] } }
    exact ⟨(totTowerIsLimit Z).lift c, fun s => (totTowerIsLimit Z).fac c (op s)⟩
  ext l l' h := (totTowerIsLimit Z).hom_ext fun s => h s.unop

end Tot

end StableAdams.ArithmeticFractureSquare.ModP
