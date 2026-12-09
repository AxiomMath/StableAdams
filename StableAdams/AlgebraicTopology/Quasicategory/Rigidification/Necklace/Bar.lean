module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlaggedNerve
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The necklace bar and its augmentation to `𝔖K(x, y)`

The **necklace bar** `B_K(x, y)` is the bisimplicial set `[q] ↦ N ℱ_q(K; x, y)`: its
`(q, p)`-simplices are chains `T₀ → ⋯ → T_p` in `𝒩_K(x, y)` together with a `q`-simplex of
`𝔖T₀(α, ω)` (the bidegree `(p, q)` part of `b(𝒩_K(x, y), T ↦ 𝔖T(α, ω))`). The simplicial
operators in `q` act on the flags (`fnRe`).

* `fnAug : B_K(x, y) ⟶ 𝔖K(x, y)` (constant in `p`): the value of the first flagged necklace;
  in each degree `q` it is `N fnComp` followed by the iso `N(Discrete D) ≅ D` (`nDiscIso`);
* **`necklace_bar_aug_weak`**: `barAug : diag B_K(x, y) ⟶ 𝔖K(x, y)` is a weak equivalence
  (degreewise `fnComp_weak`, then diagonal invariance).
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable (K : SSet.{u}) (x y : K _⦋0⦌)

/-! ### Simplicial operators on flagged necklaces -/

/-- The flag hom simplicial set of a necklace. -/
abbrev NH (A : NecO K x y) : SSet.{u} :=
  EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (nα A.S) : Rig (neck.{u} A.S)) (Rig.mk (nω A.S))

/-- **Simplicial operators act on flagged necklaces.** -/
noncomputable def fnRe {k q : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) : FN K q x y ⥤ FN K k x y where
  obj P := ⟨P.A, (NH K x y P.A).map φ.op P.z⟩
  map f := ⟨f.1, (NatTrans.naturality_apply (necRH f.1) φ.op _).trans
    (congrArg ((NH K x y _).map φ.op) f.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {K x y}

lemma fn_eqToHom_val {q : ℕ} {P P' : FN K q x y} (h : P = P') :
    (eqToHom h).1.1 = eqToHom (congrArg (fun P : FN K q x y => neck.{u} P.A.S) h) := by
  subst h; rfl

lemma fn_comp_val {q : ℕ} {P P' P'' : FN K q x y} (f : P ⟶ P') (g : P' ⟶ P'') :
    (f ≫ g).1.1 = f.1.1 ≫ g.1.1 := rfl

lemma fn_ext {q : ℕ} {P P' : FN K q x y} (hA : P.A = P'.A) (hz : HEq P.z P'.z) : P = P' := by
  cases P; cases P'; cases hA; cases hz; rfl

lemma fn_hom_ext {q : ℕ} {P P' : FN K q x y} {f g : P ⟶ P'} (h : f.1.1 = g.1.1) : f = g :=
  Subtype.ext (necHom_ext h)

variable (K x y)

lemma fnRe_id (q : ℕ) : fnRe K x y (𝟙 ⦋q⦌) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun P => fn_ext rfl (heq_of_eq ?_)) (fun P P' f => ?_)
  · change (NH K x y P.A).map (𝟙 _) P.z = P.z
    rw [Functor.map_id_apply]
  · refine fn_hom_ext ?_
    rw [fn_comp_val, fn_comp_val, fn_eqToHom_val, fn_eqToHom_val]
    simp
    rfl

lemma fnRe_comp {l k q : ℕ} (ψ : ⦋l⦌ ⟶ ⦋k⦌) (φ : ⦋k⦌ ⟶ ⦋q⦌) :
    fnRe K x y (ψ ≫ φ) = fnRe K x y φ ⋙ fnRe K x y ψ := by
  refine CategoryTheory.Functor.ext (fun P => fn_ext rfl (heq_of_eq ?_)) (fun P P' f => ?_)
  · change (NH K x y P.A).map (ψ ≫ φ).op P.z = (NH K x y P.A).map ψ.op ((NH K x y P.A).map φ.op P.z)
    rw [op_comp, Functor.map_comp_apply]
  · refine fn_hom_ext ?_
    rw [fn_comp_val, fn_comp_val, fn_eqToHom_val, fn_eqToHom_val]
    simp
    rfl

/-! ### The necklace bar -/

/-- **The necklace bar** `B_K(x, y)`, with the flag degree outside. -/
noncomputable def fnBar : BisSet.{u} where
  obj U := nerve (FN K U.unop.len x y)
  map φ := nerveMap (fnRe K x y φ.unop)
  map_id U := by
    change nerveMap (fnRe K x y (𝟙 ⦋U.unop.len⦌)) = _
    rw [fnRe_id]; rfl
  map_comp φ ψ := by
    change nerveMap (fnRe K x y (ψ.unop ≫ φ.unop)) = _
    rw [fnRe_comp]; rfl

/-- The constant bisimplicial set on `𝔖K(x, y)` (constant in the nerve direction). -/
noncomputable abbrev hBis : BisSet.{u} :=
  (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y) : SSet.{u}) ⋙
    Functor.const SimplexCategoryᵒᵖ

lemma fnVal_fnRe {k q : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) (P : FN K q x y) :
    fnVal ((fnRe K x y φ).obj P) =
      (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).map φ.op (fnVal P) :=
  NatTrans.naturality_apply (rH P.A.t P.A.hx P.A.hy) φ.op P.z

/-- **The augmentation** `B_K(x, y) ⟶ 𝔖K(x, y)`: the value of the first flagged necklace. -/
noncomputable def fnAug : fnBar K x y ⟶ hBis K x y where
  app U :=
    { app := fun p => ↾fun c => fnVal (c.obj 0)
      naturality := fun p p' θ => by
        ext c
        change fnVal (c.obj (θ.unop.toOrderHom 0)) = fnVal (c.obj 0)
        exact (fnVal_hom (c.map (homOfLE (Fin.zero_le _)))).symm }
  naturality U V φ := by
    ext p c
    exact fnVal_fnRe K x y φ.unop (c.obj 0)

/-! ### The nerve of a discrete category -/

/-- **The nerve of a discrete category is constant.** -/
def nDiscIso (D : Type u) : nerve (Discrete D) ≅ (Functor.const SimplexCategoryᵒᵖ).obj D :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun e => (e.obj 0).as
      invFun := fun d => (Functor.const _).obj ⟨d⟩
      left_inv := fun e => CategoryTheory.Functor.ext (fun i => by
          change (⟨(e.obj 0).as⟩ : Discrete _) = e.obj i
          exact Discrete.ext (Discrete.eq_of_hom (e.map (homOfLE (Fin.zero_le i)))))
        fun _ _ _ => Subsingleton.elim _ _
      right_inv := fun _ => rfl }) fun {_ _} _ => ConcreteCategory.hom_ext _ _ fun e =>
    (Discrete.eq_of_hom (e.map (homOfLE (Fin.zero_le _)))).symm

lemma fnAug_app (U : SimplexCategoryᵒᵖ) :
    (fnAug K x y).app U = nerveMap (fnComp : FN K U.unop.len x y ⥤ Discrete _) ≫
      (nDiscIso ((EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).obj U)).hom := by
  ext p c
  rfl

/-- The augmentation is a weak equivalence in every flag degree. -/
theorem fnAug_app_weak (U : SimplexCategoryᵒᵖ) : SSetW.IsWeakEquivalence ((fnAug K x y).app U) := by
  rw [fnAug_app]
  exact (fnComp_weak K U.unop.len x y).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- The diagonal of the constant bisimplicial set is `𝔖K(x, y)`. -/
noncomputable def diagHBis : diag.obj (hBis K x y) ≅
    (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y) : SSet.{u}) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} θ => by
    change ((hBis K x y).map θ).app _ ≫ ((hBis K x y).obj _).map θ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    exact Category.comp_id _)

/-- **The augmentation of the necklace bar** `diag B_K(x, y) ⟶ 𝔖K(x, y)`. -/
noncomputable def barAug : diag.obj (fnBar K x y) ⟶
    (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y) : SSet.{u}) :=
  diag.map (fnAug K x y) ≫ (diagHBis K x y).hom

/-- **The necklace bar augments weakly to `𝔖K(x, y)`.** -/
theorem necklace_bar_aug_weak : SSetW.IsWeakEquivalence (barAug K x y) :=
  (Diagonal.diag_weakEquivalence_of_levelwise _ (fnAug_app_weak K x y)).comp
    (SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
