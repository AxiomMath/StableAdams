module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Bar
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.ListShape
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The necklace bar augments weakly to the nerve of the necklace category

`fnIdx : B_K(x, y) ⟶ N 𝒩_K(x, y)` forgets the flags. In a fixed nerve degree `p` the column
`[q] ↦ N ℱ_q(K; x, y)_p` is the disjoint union, over chains `T₀ → ⋯ → T_p` in `𝒩_K(x, y)`, of
`𝔖T₀(α, ω)` (`colIso`: a chain of flagged necklaces is the chain of necklaces and its first
flag), and the column map is the projection. Each summand is weakly contractible
(`neck_gadget`), so the column map is weak (`sig_proj_weak`), and diagonal invariance in the
inner direction gives **`necklace_bar_index_weak`**.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable {K : SSet.{u}} {x y : K _⦋0⦌}

/-! ### Chains of flagged necklaces -/

lemma nec_eqToHom_val {A A' : NecO K x y} (h : A = A') :
    (eqToHom h).1 = eqToHom (congrArg (fun A : NecO K x y => neck.{u} A.S) h) := by
  subst h; rfl

lemma necRH_heq {A₀ A₀' A A' : NecO K x y} (e₀ : A₀ = A₀') (e : A = A') (f : A₀ ⟶ A) (f' : A₀' ⟶ A')
    (hf : f = eqToHom e₀ ≫ f' ≫ eqToHom e.symm) {q : ℕ} (z : (NH K x y A₀).obj (op ⦋q⦌))
    (z' : (NH K x y A₀').obj (op ⦋q⦌)) (hz : HEq z z') :
    HEq ((necRH f).app _ z) ((necRH f').app _ z') := by
  subst e₀ e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  subst hf
  cases hz
  rfl

/-- **Chains of flagged necklaces are determined by their necklaces and first flag.** -/
lemma fnChain_ext {q n : ℕ} (G G' : Fin (n + 1) ⥤ FN K q x y)
    (hA : G ⋙ fnForget = G' ⋙ fnForget) (h0 : HEq (G.obj 0).z (G'.obj 0).z) : G = G' := by
  have hobjA : ∀ i, (G.obj i).A = (G'.obj i).A := fun i => Functor.congr_obj hA i
  have hmap : ∀ {i j : Fin (n + 1)} (f : i ⟶ j), (G.map f).1 =
      eqToHom (hobjA i) ≫ (G'.map f).1 ≫ eqToHom (hobjA j).symm := fun f =>
    Functor.congr_hom hA f
  have hz : ∀ i, HEq (G.obj i).z (G'.obj i).z := by
    intro i
    have e1 := (G.map (homOfLE (Fin.zero_le i))).2
    have e2 := (G'.map (homOfLE (Fin.zero_le i))).2
    rw [← e1, ← e2]
    exact necRH_heq (hobjA 0) (hobjA i) _ _ (hmap _) _ _ h0
  refine CategoryTheory.Functor.ext (fun i => fn_ext (hobjA i) (hz i)) (fun i j f => ?_)
  refine fn_hom_ext ?_
  rw [fn_comp_val, fn_comp_val, fn_eqToHom_val, fn_eqToHom_val]
  have := congrArg Subtype.val (hmap f)
  rw [nec_comp_val, nec_comp_val, nec_eqToHom_val, nec_eqToHom_val] at this
  exact this

/-- The flagged chain over a chain of necklaces with a first flag. -/
noncomputable def liftChain {q n : ℕ} (c : Fin (n + 1) ⥤ NecO K x y)
    (z : (NH K x y (c.obj 0)).obj (op ⦋q⦌)) : Fin (n + 1) ⥤ FN K q x y where
  obj i := ⟨c.obj i, (necRH (c.map (homOfLE (Fin.zero_le i)))).app _ z⟩
  map {i j} f := ⟨c.map f, by
    change (necRH (c.map f)).app _ ((necRH (c.map (homOfLE (Fin.zero_le i)))).app _ z) = _
    rw [← NatTrans.comp_app_apply, ← necRH_comp, ← c.map_comp]
    rfl⟩
  map_id i := fn_hom_ext (congrArg Subtype.val (c.map_id i))
  map_comp f g := fn_hom_ext (congrArg Subtype.val (c.map_comp f g))

lemma liftChain_forget {q n : ℕ} (c : Fin (n + 1) ⥤ NecO K x y)
    (z : (NH K x y (c.obj 0)).obj (op ⦋q⦌)) : liftChain c z ⋙ fnForget = c := rfl

lemma liftChain_z0 {q n : ℕ} (c : Fin (n + 1) ⥤ NecO K x y)
    (z : (NH K x y (c.obj 0)).obj (op ⦋q⦌)) : ((liftChain c z).obj 0).z = z := by
  change (necRH (c.map (homOfLE (Fin.zero_le 0)))).app _ z = z
  rw [show homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 0 from Subsingleton.elim _ _, c.map_id,
    necRH_id]
  rfl

/-! ### The columns of the necklace bar -/

variable (K x y)

/-- The constant bisimplicial set on `N 𝒩_K(x, y)`. -/
noncomputable abbrev nBis : BisSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (nerve (NecO K x y))

/-- **The index augmentation** `B_K(x, y) ⟶ N 𝒩_K(x, y)`. -/
noncomputable def fnIdx : fnBar K x y ⟶ nBis K x y where
  app U := nerveMap (fnForget : FN K U.unop.len x y ⥤ NecO K x y)
  naturality _ _ _ := rfl

/-- The coefficient family of a column. -/
noncomputable abbrev colX (p : SimplexCategoryᵒᵖ) (c : (nerve (NecO K x y)).obj p) : SSet.{u} :=
  NH K x y (c.obj 0)

/-- **A column of the necklace bar as a disjoint union.** -/
noncomputable def colMap (p : SimplexCategoryᵒᵖ) :
    (fnBar K x y).flip.obj p ⟶ sig (colX K x y p) where
  app U := ↾fun c' => (⟨c' ⋙ fnForget, (c'.obj 0).z⟩ : Σ c, (colX K x y p c).obj U)
  naturality _ _ _ := rfl

lemma colMap_bijective (p U : SimplexCategoryᵒᵖ) : Function.Bijective ((colMap K x y p).app U) := by
  refine ⟨fun c₁ c₂ h => ?_, fun ⟨c, z⟩ => ⟨liftChain c z, ?_⟩⟩
  · have h1 : c₁ ⋙ fnForget = c₂ ⋙ fnForget := congrArg Sigma.fst h
    have h2 : HEq (c₁.obj 0).z (c₂.obj 0).z := (Sigma.mk.inj_iff.1 h).2
    exact fnChain_ext c₁ c₂ h1 h2
  · change (⟨liftChain c z ⋙ fnForget, ((liftChain c z).obj 0).z⟩ : Σ c, (colX K x y p c).obj U) =
      ⟨c, z⟩
    exact Sigma.ext (liftChain_forget c z) (heq_of_eq (liftChain_z0 c z))

instance isIso_colMap (p : SimplexCategoryᵒᵖ) : IsIso (colMap K x y p) := by
  have : ∀ U, IsIso ((colMap K x y p).app U) := fun U =>
    (isIso_iff_bijective _).2 (colMap_bijective K x y p U)
  exact NatIso.isIso_of_isIso_app _

lemma fnIdx_col (p : SimplexCategoryᵒᵖ) :
    ((CategoryTheory.flipFunctor _ _ _).map (fnIdx K x y)).app p =
      colMap K x y p ≫ sigMap (fun c => toPt (colX K x y p c)) ≫ sigPt _ := rfl

/-- The index augmentation is weak in every nerve degree. -/
theorem fnIdx_col_weak (p : SimplexCategoryᵒᵖ) :
    SSetW.IsWeakEquivalence (((CategoryTheory.flipFunctor _ _ _).map (fnIdx K x y)).app p) := by
  rw [fnIdx_col]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    (sig_proj_weak (colX K x y p) fun c => neck_gadget (c.obj 0).S)

/-- The diagonal of the constant bisimplicial set is `N 𝒩_K(x, y)`. -/
noncomputable def diagNBis : diag.obj (nBis K x y) ≅ nerve (NecO K x y) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} θ => by
    change ((nBis K x y).map θ).app _ ≫ ((nBis K x y).obj _).map θ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    exact Category.id_comp _)

/-- **The index augmentation** `diag B_K(x, y) ⟶ N 𝒩_K(x, y)`. -/
noncomputable def barIdx : diag.obj (fnBar K x y) ⟶ nerve (NecO K x y) :=
  diag.map (fnIdx K x y) ≫ (diagNBis K x y).hom

/-- **The necklace bar augments weakly to the nerve of the necklace category.** -/
theorem necklace_bar_index_weak : SSetW.IsWeakEquivalence (barIdx K x y) :=
  (Diagonal.diag_weakEquivalence_of_levelwise_inner _ (fnIdx_col_weak K x y)).comp
    (SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
