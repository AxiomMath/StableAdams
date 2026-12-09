module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Hammock
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.Normalization
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The restricted-end inclusion followed by word normalization is `r_q`

The composite of the restricted-end inclusion
with word normalization is literally the retained `r_q`.

For `C = 𝓜_cf`, the retained roof category is
`StrictSequentialSpectrumModel.RoofConv.Roof TF TC X Y q` and `r_q` is `StrictSequentialSpectrumModel.RoofConv.r`; the retained
`Z_q(X, Y) ⊆ 𝒲_q(- + -; X, Y)` is
`ReducedFreeAlgebraMonad.MixedConv.Zq` (`RestrictedEndRoofComparison.REnd.ZH`), with inclusion `ιH` and word normalization
`SignedWordHammockColimit.WordNorm.normMap`.

* `Phi13 : Z_q(X, Y) ⥤ Roof TF TC X Y q` reads a restricted `- + -` hammock as a retained roof
  (the same objects `U, V`, legs and middle simplex; vertical maps the underlying constant maps);
* `word_ι_eq_rawWord`: the word of a chain of hammocks is exactly the raw roof word of the chain of
  roofs, so
* **`normMap_ι_eq_r`**: `N(ι) ≫ normMap = N(Phi13) ≫ r_q`, an equality of simplicial maps.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

instance : (Wc M).HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg := (weakEquivalences M).of_postcomp f.hom g.hom hg hfg
  of_precomp f g hf hfg := (weakEquivalences M).of_precomp f.hom g.hom hf hfg

lemma hTF : TFc M ≤ Wc M := fun _ _ _ h => h.2

lemma hTC : TCc M ≤ Wc M := fun _ _ _ h => h.2

variable (q : ℕ) (X Y : McfS M)

/-! ### Reading a restricted hammock as a retained roof -/

variable {q X Y}

/-- The trivial fibration `U → X` of a restricted hammock. -/
def Uof (A : ZH q X Y) : SX (TFc M) X :=
  ⟨Over.mk (a0 A.obj ≫ eqToHom (srcE A.obj)), (Phi_restricted A).1⟩

/-- The trivial cofibration `Y → V` of a restricted hammock. -/
def Vof (A : ZH q X Y) : TY (TCc M) Y :=
  ⟨Under.mk (eqToHom (tgtE A.obj).symm ≫ b0 A.obj), (Phi_restricted A).2⟩

/-- **A restricted hammock as a retained roof.** -/
def PhiObj13 (A : ZH q X Y) : Roof (TFc M) (TCc M) X Y q where
  U := Uof A
  V := Vof A
  f := midF A.obj

lemma w13 {A B : ZH q X Y} (h : A ⟶ B) :
    (degF (C := McfS M) q).map (vv h.hom v1) ≫ midF B.obj =
      midF A.obj ≫ (degF (C := McfS M) q).map (vv h.hom v2) := by
  have e1 := (vv_spec h.hom v1).2
  have e2 := (vv_spec h.hom v2).2
  exact ((congrArg (· ≫ midF B.obj) e1).trans ((h.hom : HamHom _ _).nat _).symm).trans
    (congrArg (midF A.obj ≫ ·) e2.symm)

variable (q X Y) in
/-- **`Phi13 : Z_q(X, Y) ⥤ Roof`**, reading restricted hammocks as retained roofs. -/
def Phi13 : ZH q X Y ⥤ Roof (TFc M) (TCc M) X Y q where
  obj := PhiObj13
  map {A B} h :=
    { a := ObjectProperty.homMk (Over.homMk (vv h.hom v1) (Phi_wa h.hom))
      b := ObjectProperty.homMk (Under.homMk (vv h.hom v2) (Phi_wb h.hom))
      w := w13 h }
  map_id A := by
    ext
    · exact vv_id A.obj v1
    · exact vv_id A.obj v2
  map_comp h h' := by
    ext
    · exact vv_comp h.hom h'.hom v1
    · exact vv_comp h.hom h'.hom v2

/-! ### Words -/

variable {p : ℕ} (c : Fin (p + 1) ⥤ ZH q X Y)

/-- The chain of hammocks underlying a chain in `Z_q`. -/
abbrev cι : Fin (p + 1) ⥤ WH q X Y := c ⋙ ιH q X Y

/-- The chain of roofs. -/
abbrev cR : Fin (p + 1) ⥤ Roof (TFc M) (TCc M) X Y q := c ⋙ Phi13 q X Y

lemma e1 : vtx (cι c) (0 + 1) (by decide) = chainU (hTF (M := M)) (cR c) :=
  VChain.ext (CategoryTheory.Functor.ext (fun k => rfl) fun k l f =>
    ((vv_spec (c.map f).hom v1).2).symm.trans ((Category.id_comp _).symm.trans
      (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)))

lemma e2 : vtx (cι c) (0 + 2) (by decide) = chainV (hTC (M := M)) (cR c) :=
  VChain.ext (CategoryTheory.Functor.ext (fun k => rfl) fun k l f =>
    ((vv_spec (c.map f).hom v2).2).symm.trans ((Category.id_comp _).symm.trans
      (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)))

lemma degF_comp_eqToHom_heq {A B B' : McfS M} (f : A ⟶ B) (e : B = B') :
    HEq ((degF (C := McfS M) q).map (f ≫ eqToHom e)) ((degF (C := McfS M) q).map f) := by
  subst e; rw [eqToHom_refl, Category.comp_id]

lemma degF_eqToHom_comp_heq {A A' B : McfS M} (e : A' = A) (f : A ⟶ B) :
    HEq ((degF (C := McfS M) q).map (eqToHom e ≫ f)) ((degF (C := McfS M) q).map f) := by
  subst e; rw [eqToHom_refl, Category.id_comp]

/-- **The word of the chain of hammocks is the raw word of the chain of roofs.** -/
theorem word_ι_eq_rawWord :
    word (cι c) = rawWord (hTF (M := M)) (hTC (M := M)) (cR c) := by
  have h0 := vtx_zero (cι c)
  have h3 := vtx_last (cι c)
  unfold word
  apply eq_of_heq
  refine (Quiver.Path.cast_heq _ _ _).trans ?_
  change HEq ((((Quiver.Path.nil : Quiver.Path (vtx (cι c) 0 _) _).cons (col (cι c) ⟨0, _⟩)).cons
    (col (cι c) ⟨0 + 1, _⟩)).cons (col (cι c) ⟨0 + 2, _⟩)) _
  refine heq_cons' h0 (e2 c) h3 ?_ ?_
  · refine heq_cons' h0 (e1 c) (e2 c) ?_ ?_
    · refine heq_cons' h0 h0 (e1 c) (heq_nil' h0) ?_
      rw [col_bwd (cι c) ⟨0, _⟩ rfl]
      refine col_bwd_heq2 h0 (e1 c) _ _ _ _ fun k => ?_
      change HEq ((Paths.lift ((c.obj k).obj.G)).map (bwdGen mpm ⟨0, _⟩ rfl).toPath)
        ((degF (C := McfS M) q).map (a0 (c.obj k).obj ≫ eqToHom (srcE (c.obj k).obj)))
      refine (heq_of_eq (Paths.lift_toPath _ _)).trans ?_
      refine HEq.trans ?_ (degF_comp_eqToHom_heq (q := q) _ _).symm
      exact heq_of_eq (a0_spec (c.obj k).obj).2.symm
    · rw [col_fwd (cι c) ⟨0 + 1, _⟩ rfl]
      refine col_fwd_heq2 (e1 c) (e2 c) _ _ fun k => ?_
      change HEq ((Paths.lift ((c.obj k).obj.G)).map (fwdGen mpm ⟨1, _⟩ rfl).toPath)
        (midF (c.obj k).obj)
      exact heq_of_eq (Paths.lift_toPath _ _)
  · rw [col_bwd (cι c) ⟨0 + 2, _⟩ rfl]
    refine col_bwd_heq2 (e2 c) h3 _ _ _ _ fun k => ?_
    change HEq ((Paths.lift ((c.obj k).obj.G)).map (bwdGen mpm ⟨2, _⟩ rfl).toPath)
      ((degF (C := McfS M) q).map (eqToHom (tgtE (c.obj k).obj).symm ≫ b0 (c.obj k).obj))
    refine (heq_of_eq (Paths.lift_toPath _ _)).trans ?_
    refine HEq.trans ?_ (degF_eqToHom_comp_heq (q := q) _ _).symm
    exact heq_of_eq (b0_spec (c.obj k).obj).2.symm

variable (q X Y) in
/-- The actual
inclusion `Z_q(X, Y) ⟶ 𝒲_q(- + -; X, Y)` followed by word normalization is literally the retained
`r_q` (on the retained roofs read off the restricted hammocks). -/
theorem normMap_ι_eq_r :
    nerveMap (ιH q X Y) ≫ normMap (DegreewiseHammockComparison.Hammock.Wq (Wc M) q) mpm (toDeg q X) (toDeg q Y) =
      nerveMap (Phi13 q X Y) ≫ r (hTF (M := M)) (hTC (M := M)) q := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun c => Subtype.ext ?_)
  exact congrArg HammockColumnNormalization.Hammock.norm (word_ι_eq_rawWord c)

end StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm
