module

public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.Degreewise
public import Mathlib.CategoryTheory.Monad.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced free `ℰ`-algebra monad `T` on pointed simplicial sets

The reduced free `ℰ`-algebra monad
`T Z = (∐_{r ≥ 0} ℰ(r) ×_{Σ_r} Z^r) / ∼_*`, computed degreewise (`Degreewise.lean`), with

* simplicial operators acting on operations and inputs (`Tobj Z : PtSSet`);
* basepoint the nullary operation (`TPt`, `Tobj_point`);
* unit `z ↦ [1; z]` and multiplication by operadic substitution
  `[x; [y₁; w₁], …, [y_r; w_r]] ↦ [γ(x; y₁, …, y_r); w₁, …, w_r]`;
* `Tmonad : Monad PtSSet`.

Universe-general version of the construction `StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.FreeE`, with
the labels in `Pointed.{u}` / `PtSSet.{u}` (the operations stay those of `RelativeCategoryHammocks.barrattEccles`).
At `u = 0` it agrees with that construction.
-/

open CategoryTheory Opposite Simplicial Equiv

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.PermList StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.BarrattEccles StableAdams.GammaSpaceHomotopyTheory.PtSSet

variable {S S' S'' : Pointed.{u}} {k l m : SimplexCategoryᵒᵖ}

/-! ### Simplicial operators and functoriality, degreewise -/

/-- Simplicial operators on operations together with a map of labels. -/
def tmapRep (θ : k ⟶ l) (f : S → S') (a : Rep S k) : Rep S' l :=
  ⟨a.1, (barrattEccles.O a.1).map θ a.2.1, f ∘ a.2.2⟩

lemma tmapRep_rel (θ : k ⟶ l) (f : S → S') (hf : f S.point = S'.point) {a b : Rep S k}
    (h : Rel S k a b) : mk (tmapRep θ f a) = mk (tmapRep θ f b) := by
  cases h with
  | sym x τ z => exact Quot.sound (Rel.sym _ τ _)
  | del x z i hi =>
    exact Quot.sound (Rel.del ((barrattEccles.O _).map θ x) (f ∘ z) i (by simp [hi, hf]))

/-- `T` on simplicial operators and maps of labels. -/
def tmap (θ : k ⟶ l) (f : S → S') (hf : f S.point = S'.point) : TSet S k → TSet S' l :=
  Quot.lift (fun a => mk (tmapRep θ f a)) fun _ _ h => tmapRep_rel θ f hf h

@[simp] lemma tmap_mk (θ : k ⟶ l) (f : S → S') (hf : f S.point = S'.point) (a : Rep S k) :
    tmap θ f hf (mk a) = mk (tmapRep θ f a) := rfl

lemma tmap_pt (θ : k ⟶ l) (f : S → S') (hf : f S.point = S'.point) :
    tmap θ f hf (TPt S k).point = (TPt S' l).point := by
  change mk ⟨0, _, f ∘ Fin.elim0⟩ = mk ⟨0, _, Fin.elim0⟩
  congr 3
  funext i
  exact i.elim0

lemma mk_tmapRep_canT (θ : k ⟶ l) (f : S → S') (hf : f S.point = S'.point) (u : TSet S k) :
    mk (tmapRep θ f (canT u)) = mk (canT (tmap θ f hf u)) := by
  rw [mk_canT]
  conv_rhs => rw [← mk_canT u]
  rfl

/-! ### Unit and multiplication, degreewise -/

/-- The unit `z ↦ [1; z]`. -/
def etaSet (z : S) : TSet S k := mk (etaRep z)

lemma etaSet_point : etaSet (k := k) S.point = (TPt S k).point := by
  refine mk_eq_of_emb (Y := Fin 1) (fun _ => S.point) id Fin.elim0 Function.injective_id
    (fun i => i.elim0) rfl (funext fun i => i.elim0) fun t => ?_
  rw [Ml_etaRep, Ml_zero _ rfl]
  simp only [nb_point, Bool.false_eq_true, ite_false]
  rfl

/-- The multiplication on representatives: substitution into canonical representatives. -/
def muRep (A : Rep (TPt S k) k) : Rep S k := compRep A.2.1 fun a => canT (A.2.2 a)

lemma muRep_rel {A B : Rep (TPt S k) k} (h : Rel (TPt S k) k A B) :
    mk (muRep A) = mk (muRep B) := by
  cases h with
  | sym x τ t => exact mk_compRep_act x τ _
  | del x t i hi =>
    refine mk_compRep_del x _ i fun s => ?_
    change Ml (canT (t i)) s = []
    rw [hi]
    exact Ml_canT_pt s

/-- **The multiplication** `T T S → T S`, by operadic substitution. -/
def muSet : TSet (TPt S k) k → TSet S k :=
  Quot.lift (fun A => mk (muRep A)) fun _ _ h => muRep_rel h

@[simp] lemma muSet_mk (A : Rep (TPt S k) k) : muSet (mk A) = mk (muRep A) := rfl

/-- On classes of representatives, the multiplication substitutes those representatives. -/
lemma muSet_mk_mk {r : ℕ} (x : Op k r) (b : Fin r → Rep S k) :
    muSet (S := S) (mk ⟨r, x, fun a => mk (b a)⟩) = mk (compRep x b) :=
  mk_compRep_congr x fun a => mk_canT _

lemma compRep_zero_len {x : Op k 0} (b : Fin 0 → Rep S k) : (compRep x b).1 = 0 := by
  simp [compRep]

lemma muSet_pt : muSet ((TPt (TPt S k) k).point) = (TPt S k).point := by
  change mk (compRep (identityList 0 k) fun a => canT (Fin.elim0 a)) = mk (ptRep S k)
  have h0 := compRep_zero_len (x := identityList 0 k) fun a => canT (S := S) (Fin.elim0 a)
  refine mk_eq_of_emb (Y := Fin 1) (fun _ => S.point) (fun c => (Fin.cast h0 c).elim0)
    Fin.elim0 (fun c => (Fin.cast h0 c).elim0) (fun i => i.elim0)
    (funext fun c => (Fin.cast h0 c).elim0) (funext fun i => i.elim0) fun t => ?_
  rw [Ml_zero _ h0, Ml_zero _ rfl]
  rfl

/-- `T` applied to a pointed map. -/
abbrev tmapZ (f : S ⟶ S') : TSet S k → TSet S' k := tmap (𝟙 k) f.toFun f.map_point

/-- **Left unit law**: `μ ∘ T η = 1`. -/
theorem muSet_tmap_eta (u : TSet S k) :
    muSet (tmap (𝟙 k) (etaSet (S := S) (k := k)) etaSet_point u) = u := by
  induction u using Quot.ind with
  | mk a =>
    obtain ⟨r, x, z⟩ := a
    exact (muSet_mk_mk x fun a => etaRep (z a)).trans (mk_compRep_eta x z)

/-- **Right unit law**: `μ ∘ η_T = 1`. -/
theorem muSet_eta (u : TSet S k) : muSet (etaSet (S := TPt S k) u) = u := by
  change mk (compRep (barrattEccles.str k).unit fun _ => canT u) = u
  rw [mk_compRep_unit, mk_canT]

/-- **Associativity**: `μ ∘ T μ = μ ∘ μ_T`. -/
theorem muSet_assoc (U : TSet (TPt (TPt S k) k) k) :
    muSet (tmap (𝟙 k) muSet muSet_pt U) = muSet (muSet U) := by
  induction U using Quot.ind with
  | mk A =>
    obtain ⟨r, x, u⟩ := A
    have hu : ∀ a, u a = mk (canT (u a)) := fun a => (mk_canT _).symm
    let n : Fin r → ℕ := fun a => (canT (u a)).1
    let y : ∀ a, Op k (n a) := fun a => (canT (u a)).2.1
    let b : ∀ a, Fin (n a) → Rep S k := fun a i => canT ((canT (u a)).2.2 i)
    have lhs : muSet (tmap (𝟙 k) muSet muSet_pt (mk ⟨r, x, u⟩)) =
        mk (compRep x fun a => compRep (y a) (b a)) := by
      change muSet (mk ⟨r, x, fun a => muSet (u a)⟩) = _
      have e : ∀ a, muSet (u a) = mk (compRep (y a) (b a)) := fun a => by
        conv_lhs => rw [hu a]
        rfl
      simp only [e]
      exact muSet_mk_mk x _
    have rhs : muSet (muSet (S := TPt S k) (mk ⟨r, x, u⟩)) =
        mk (compRep ((barrattEccles.str k).comp n x y)
          fun c => b (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) := by
      change muSet (mk (compRep x fun a => canT (u a))) = _
      rfl
    rw [lhs, rhs, mk_compRep_assoc]

/-- Naturality of the multiplication. -/
theorem muSet_tmap (θ : k ⟶ l) (f : S → S') (hf : f S.point = S'.point) (U : TSet (TPt S k) k) :
    tmap θ f hf (muSet U) = muSet (tmap θ (tmap θ f hf) (tmap_pt θ f hf) U) := by
  induction U using Quot.ind with
  | mk A =>
    obtain ⟨r, x, u⟩ := A
    change mk (tmapRep θ f (compRep x fun a => canT (u a))) =
      mk (compRep ((barrattEccles.O r).map θ x) fun a => canT (tmap θ f hf (u a)))
    exact mk_compRep_congr _ fun a => mk_tmapRep_canT θ f hf (u a)

/-! ### The functor `T` -/

/-- **`T Z`**, the reduced free `ℰ`-algebra on a pointed simplicial set. -/
def Tobj (Z : PtSSet.{u}) : PtSSet.{u} where
  obj k := TPt (Z.obj k) k
  map θ := ⟨tmap θ (Z.map θ).toFun (Z.map θ).map_point, tmap_pt _ _ _⟩
  map_id k := Pointed.Hom.ext <| funext fun u => by
    induction u using Quot.ind with
    | mk a =>
      obtain ⟨r, x, z⟩ := a
      change mk ⟨r, x, (Z.map (𝟙 k)).toFun ∘ z⟩ = mk ⟨r, x, z⟩
      rw [show (Z.map (𝟙 k)).toFun ∘ z = z from funext fun i => map_id_toFun Z _]
  map_comp θ θ' := Pointed.Hom.ext <| funext fun u => by
    induction u using Quot.ind with
    | mk a =>
      obtain ⟨r, x, z⟩ := a
      change mk ⟨r, (barrattEccles.O r).map (θ ≫ θ') x, (Z.map (θ ≫ θ')).toFun ∘ z⟩ =
        mk ⟨r, (barrattEccles.O r).map θ' ((barrattEccles.O r).map θ x),
          (Z.map θ').toFun ∘ (Z.map θ).toFun ∘ z⟩
      rw [show (Z.map (θ ≫ θ')).toFun ∘ z = (Z.map θ').toFun ∘ (Z.map θ).toFun ∘ z from
        funext fun i => map_comp_toFun Z θ θ' _]
      rfl

/-- **The basepoint of `T Z` is the nullary operation.** -/
lemma Tobj_point (Z : PtSSet.{u}) (k : SimplexCategoryᵒᵖ) :
    ((Tobj Z).obj k).point = mk ⟨0, identityList 0 k, Fin.elim0⟩ := rfl

/-- `T φ`. -/
def Tmap {Z Z' : PtSSet.{u}} (φ : Z ⟶ Z') : Tobj Z ⟶ Tobj Z' where
  app k := ⟨tmapZ (φ.app k), tmap_pt _ _ _⟩
  naturality k l θ := Pointed.Hom.ext <| funext fun u => by
    induction u using Quot.ind with
    | mk a =>
      obtain ⟨r, x, z⟩ := a
      change mk ⟨r, (barrattEccles.O r).map (𝟙 l) ((barrattEccles.O r).map θ x),
          (φ.app l).toFun ∘ (Z.map θ).toFun ∘ z⟩ =
        mk ⟨r, (barrattEccles.O r).map θ ((barrattEccles.O r).map (𝟙 k) x),
          (Z'.map θ).toFun ∘ (φ.app k).toFun ∘ z⟩
      rw [show (φ.app l).toFun ∘ (Z.map θ).toFun ∘ z = (Z'.map θ).toFun ∘ (φ.app k).toFun ∘ z from
        funext fun i => app_naturality_toFun φ θ _]
      rfl

/-- **The functor `T`.** -/
def Tfun : PtSSet.{u} ⥤ PtSSet.{u} where
  obj := Tobj
  map := Tmap
  map_id _ := NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext fun u => by
    induction u using Quot.ind with
    | mk a => rfl
  map_comp _ _ := NatTrans.ext <| funext fun _ => Pointed.Hom.ext <| funext fun u => by
    induction u using Quot.ind with
    | mk a => rfl

/-- The unit `η : Z → T Z`, `z ↦ [1; z]`. -/
def Teta : 𝟭 PtSSet.{u} ⟶ Tfun where
  app Z :=
    { app := fun k => ⟨etaSet, etaSet_point⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The multiplication `μ : T T Z → T Z`. -/
def Tmu : Tfun ⋙ Tfun ⟶ Tfun where
  app Z :=
    { app := fun k => ⟨muSet, muSet_pt⟩
      naturality := fun k l θ => Pointed.Hom.ext <| funext fun U =>
        (muSet_tmap θ (Z.map θ).toFun (Z.map θ).map_point U).symm }
  naturality Z Z' φ := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun U =>
    (muSet_tmap (𝟙 k) (φ.app k).toFun (φ.app k).map_point U).symm

/-- **The reduced free `ℰ`-algebra monad `T` on pointed simplicial sets.** -/
def Tmonad : Monad PtSSet.{u} where
  toFunctor := Tfun
  η := Teta
  μ := Tmu
  assoc Z := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun U =>
    muSet_assoc U
  left_unit Z := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun u =>
    muSet_eta u
  right_unit Z := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun u =>
    muSet_tmap_eta u

@[simp] lemma Tmonad_obj (Z : PtSSet.{u}) : Tmonad.obj Z = Tobj Z := rfl

lemma Tmonad_eta_app (Z : PtSSet.{u}) (k : SimplexCategoryᵒᵖ) (z : Z.obj k) :
    ((Tmonad.η.app Z).app k).toFun z = mk ⟨1, (barrattEccles.str k).unit, fun _ => z⟩ := rfl

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU

end
