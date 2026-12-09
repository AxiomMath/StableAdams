module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.ClassifyingSpaceTransfer
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CellularComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizationUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classifying spaces of simplicial categories are invariant under DK equivalences bijective on
objects

Generic, for simplicial categories `C, D` (`Type u`, `Category.{u}`, `SSet.{u}`-enriched).

* `PiS P`: the levelwise product of a finite family `P : Fin n → SSet.{u}`; `piMap`;
  **`piMap_weak`**: finite products of weak maps are weak (induction,
  `isWeakEquivalence_tensorHom`);
* `sigRe e P`: reindexing of a levelwise sigma type along `e : I → I'`; an isomorphism for `e`
  bijective;
* `TupS C k = Σ_{x : Fin (k+1) → C} Π_i C(x_i, x_{i+1})`, `rowInv C k`: the `k`-th row
  `q ↦ N_k(C_q)` of the bar construction `nerveB C` is isomorphic to `TupS C k`
  (`isIso_rowInv`, through `ComposableArrows.mkOfObjOfMapSucc`);
* **`bS_weak_of_DK`**: if `F : C ⥤ D` is bijective on objects and homwise weak, then
  `B F = diag N(F_•) : diag N(C_•) ⟶ diag N(D_•)` is weak (each row is a sigma of finite products
  of hom maps; diagonal of a levelwise weak map, `Diagonal.diag_weakEquivalence_of_levelwise`).

The argument fixes the NERVE degree `k` and varies the simplicial degree `q`; it never claims a
fixed-`q` map of nerves is weak.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-! ### Finite levelwise products -/

section Pi

/-- **The levelwise product** of a finite family of simplicial sets. -/
def PiS {n : ℕ} (P : Fin n → SSet.{u}) : SSet.{u} where
  obj U := ∀ i, (P i).obj U
  map f := ↾fun x i => (P i).map f (x i)
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    exact Functor.map_id_apply (P i) _ (x i)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => ?_
    exact Functor.map_comp_apply (P i) f g (x i)

/-- The product of a family of maps. -/
def piMap {n : ℕ} {P P' : Fin n → SSet.{u}} (f : ∀ i, P i ⟶ P' i) : PiS P ⟶ PiS P' where
  app U := ↾fun x i => (f i).app U (x i)
  naturality _ _ θ := by
    ext x
    funext i
    exact NatTrans.naturality_apply (f i) θ (x i)

lemma isIso_of_bij {A B : SSet.{u}} (f : A ⟶ B) (h : ∀ U, Function.Bijective (f.app U)) :
    IsIso f := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  rw [isIso_iff_bijective]
  exact h U

/-- Splitting off the first factor. -/
def consHom {n : ℕ} (P : Fin (n + 1) → SSet.{u}) :
    PiS P ⟶ P 0 ⊗ PiS (fun i : Fin n => P i.succ) where
  app _ := ↾fun x => (x 0, fun i => x i.succ)
  naturality _ _ _ := rfl

instance isIso_consHom {n : ℕ} (P : Fin (n + 1) → SSet.{u}) : IsIso (consHom P) := by
  refine isIso_of_bij _ fun _ => ⟨fun x y h => ?_, fun z => ⟨Fin.cons z.1 z.2, rfl⟩⟩
  have h1 : x 0 = y 0 := congrArg Prod.fst h
  have h2 : ∀ i : Fin n, x i.succ = y i.succ := fun i => congrFun (congrArg Prod.snd h) i
  funext i
  exact Fin.cases h1 h2 i

lemma consHom_nat {n : ℕ} {P P' : Fin (n + 1) → SSet.{u}} (f : ∀ i, P i ⟶ P' i) :
    piMap f ≫ consHom P' = consHom P ≫ (f 0 ⊗ₘ piMap (fun i : Fin n => f i.succ)) := rfl

/-- **Finite products of weak maps are weak.** -/
theorem piMap_weak {n : ℕ} {P P' : Fin n → SSet.{u}} (f : ∀ i, P i ⟶ P' i)
    (hf : ∀ i, SSetW.IsWeakEquivalence (f i)) : SSetW.IsWeakEquivalence (piMap f) := by
  induction n with
  | zero =>
    have : IsIso (piMap f) := isIso_of_bij _ fun U =>
      ⟨fun x y _ => funext fun i => i.elim0, fun z => ⟨fun i => i.elim0, funext fun i => i.elim0⟩⟩
    exact SSetW.isWeakEquivalence_of_isIso _
  | succ n ih =>
    have h1 : SSetW.IsWeakEquivalence (f 0 ⊗ₘ piMap (fun i : Fin n => f i.succ)) :=
      SSetW.isWeakEquivalence_tensorHom (hf 0) (ih _ fun i => hf i.succ)
    have h2 : SSetW.IsWeakEquivalence (piMap f ≫ consHom P') := by
      rw [consHom_nat]
      exact (SSetW.isWeakEquivalence_of_isIso _).comp h1
    exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) h2

end Pi

/-! ### Reindexing sigma types -/

section Re

variable {I I' : Type u} (e : I → I') (P : I' → SSet.{u})

/-- Reindexing a levelwise sigma type. -/
def sigRe : SigS (fun i => P (e i)) ⟶ SigS P where
  app _ := ↾fun x => ⟨e x.1, x.2⟩
  naturality _ _ _ := rfl

lemma isIso_sigRe (he : Function.Bijective e) : IsIso (sigRe e P) := by
  refine isIso_of_bij _ fun _ => ⟨fun x y h => ?_, fun z => ?_⟩
  · obtain ⟨i, a⟩ := x
    obtain ⟨j, b⟩ := y
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    obtain rfl := he.1 h1
    exact Sigma.ext rfl h2
  · obtain ⟨i', a⟩ := z
    obtain ⟨i, rfl⟩ := he.2 i'
    exact ⟨⟨i, a⟩, rfl⟩

end Re

/-! ### Rows of the bar construction -/

section Rows

variable (C : Type u) [Category.{u} C] [SimplicialCategory C]

/-- **`Σ_{x : Fin (k+1) → C} Π_i C(x_i, x_{i+1})`.** -/
abbrev TupS (k : ℕ) : SSet.{u} :=
  SigS (fun x : Fin (k + 1) → C => PiS (fun i : Fin k => sHom (x i.castSucc) (x i.succ)))

/-- The `k`-th row of `nerveB C` read as tuples. -/
def rowInv (k : ℕ) : (nerveB C).obj (op ⦋k⦌) ⟶ TupS C k where
  app U := ↾fun σ => ⟨fun j => (σ.obj j : C), fun i => σ.map' i.1 (i.1 + 1) (Nat.le_succ _) (by exact i.2)⟩
  naturality _ _ _ := rfl

instance isIso_rowInv (k : ℕ) : IsIso (rowInv C k) := by
  refine isIso_of_bij _ fun U => ⟨fun σ τ h => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    change (fun j => (σ.obj j : C)) = fun j => (τ.obj j : C) at h1
    have ho : ∀ j, σ.obj j = τ.obj j := fun j => congrFun h1 j
    refine ComposableArrows.ext ho fun i hi => ?_
    have h3 : ∀ (a b : Fin (k + 1) → C) (ha : a = b)
        (fa : ∀ i : Fin k, (sHom (a i.castSucc) (a i.succ)).obj U)
        (fb : ∀ i : Fin k, (sHom (b i.castSucc) (b i.succ)).obj U), HEq fa fb →
        ∀ i : Fin k, HEq (fa i) (fb i) := by
      rintro a b rfl fa fb h i
      rw [eq_of_heq h]
    have h4 := h3 _ _ h1 _ _ h2 ⟨i, hi⟩
    exact (conj_eqToHom_iff_heq _ _ (ho _) (ho _)).2 h4
  · obtain ⟨x, a⟩ := z
    refine ⟨ComposableArrows.mkOfObjOfMapSucc (C := Deg C U.unop.len) x a, ?_⟩
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    exact ComposableArrows.mkOfObjOfMapSucc_map_succ (C := Deg C U.unop.len) x a i.1 i.2

variable {C} {D : Type u} [Category.{u} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{u} C D)

/-- The map of tuples induced by `F`. -/
def tupMap (k : ℕ) : TupS C k ⟶ TupS D k :=
  sigMap (fun x : Fin (k + 1) → C => piMap (fun i : Fin k => F.map (x i.castSucc) (x i.succ))) ≫
    sigRe (fun x : Fin (k + 1) → C => fun j => F.obj (x j))
      (fun y : Fin (k + 1) → D => PiS (fun i : Fin k => sHom (y i.castSucc) (y i.succ)))

lemma rowInv_nat (k : ℕ) :
    rowInv C k ≫ tupMap F k = (nerveMapB F).app (op ⦋k⦌) ≫ rowInv D k := rfl

lemma bij_comp_obj (hobj : Function.Bijective F.obj) (k : ℕ) :
    Function.Bijective (fun x : Fin (k + 1) → C => fun j => F.obj (x j)) := by
  refine ⟨fun x y h => funext fun j => hobj.1 (congrFun h j), fun y => ?_⟩
  choose g hg using hobj.2
  exact ⟨fun j => g (y j), funext fun j => hg (y j)⟩

lemma tupMap_weak (hobj : Function.Bijective F.obj)
    (hF : ∀ a b : C, SSetW.IsWeakEquivalence (F.map a b)) (k : ℕ) :
    SSetW.IsWeakEquivalence (tupMap F k) := by
  have := isIso_sigRe (fun x : Fin (k + 1) → C => fun j => F.obj (x j))
    (fun y : Fin (k + 1) → D => PiS (fun i : Fin k => sHom (y i.castSucc) (y i.succ)))
    (bij_comp_obj F hobj k)
  exact (sigMap_weak _ fun x => piMap_weak _ fun i => hF _ _).comp
    (SSetW.isWeakEquivalence_of_isIso _)

/-- **Rows**: `N_k(F_•)` is weak for `F` bijective on objects and homwise weak. -/
theorem row_weak (hobj : Function.Bijective F.obj)
    (hF : ∀ a b : C, SSetW.IsWeakEquivalence (F.map a b)) (k : ℕ) :
    SSetW.IsWeakEquivalence ((nerveMapB F).app (op ⦋k⦌)) := by
  have h : SSetW.IsWeakEquivalence ((nerveMapB F).app (op ⦋k⦌) ≫ rowInv D k) := by
    rw [← rowInv_nat]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp (tupMap_weak F hobj hF k)
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) h

/-- **Classifying-space invariance**: a simplicial functor bijective on objects and homwise weak
induces a weak equivalence `diag N(C_•) ⟶ diag N(D_•)`. -/
theorem bS_weak_of_DK (hobj : Function.Bijective F.obj)
    (hF : ∀ a b : C, SSetW.IsWeakEquivalence (F.map a b)) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (nerveMapB F)) :=
  Diagonal.diag_weakEquivalence_of_levelwise _ fun m => by
    obtain ⟨k, rfl⟩ := RigidificationCubeFiltration.simplex_op m
    exact row_weak F hobj hF k

end Rows

end StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout
