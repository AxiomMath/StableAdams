module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Bar
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
import Aesop.Main
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bars of coefficient diagrams via categories of elements

For a small category `I : Type u` and coefficients `Φ : I ⥤ SSet.{u}`, the bar
`b(I, Φ)` is the bisimplicial set `[q] ↦ N ℰ_q(Φ)`, where `ℰ_q(Φ)` (`EO Φ q`) is the category of
elements of `i ↦ Φ(i)_q`. Its `(q, p)`-simplices are chains `i₀ → ⋯ → i_p` together with a
`q`-simplex of `Φ(i₀)` (`colMapE`). This is the generic form of the necklace bar.

* `eIdx`, `barIdxE`: the index augmentation `diag b(I, Φ) ⟶ N I`; **weak when every `Φ(i)` is
  weakly contractible** (`barIdxE_weak`);
* `eReix u`: reindexing along `u : A ⥤ I`; **`eReix_weak`**: weak on diagonals when `N u` is weak
  and the coefficients are weakly contractible;
* `eMap α`: coefficient maps; **`eMap_weak`** for objectwise weak `α`;
* `eAug ε`, `barAugE ε`: the evaluation `diag b(I, Φ) ⟶ H` of a cocone `ε : Φ ⟹ H`, with
  `barAugE_weak` (degreewise weak value functors) and the strict compatibilities with
  reindexing, coefficient maps and postcomposition.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable {I : Type u} [SmallCategory I]

/-! ### Categories of elements in a fixed degree -/

/-- Objects of `ℰ_q(Φ)`: an object `i` and a `q`-simplex of `Φ(i)`. -/
structure EO (Φ : I ⥤ SSet.{u}) (q : ℕ) where
  /-- the index -/
  i : I
  /-- the simplex -/
  z : (Φ.obj i).obj (op ⦋q⦌)

variable {Φ : I ⥤ SSet.{u}} {q : ℕ}

/-- **The category `ℰ_q(Φ)` of elements.** -/
instance eCat : Category (EO Φ q) where
  Hom P P' := {f : P.i ⟶ P'.i // (Φ.map f).app _ P.z = P'.z}
  id P := ⟨𝟙 _, by rw [Φ.map_id]; rfl⟩
  comp f g := ⟨f.1 ≫ g.1, by
    rw [Φ.map_comp]
    change (Φ.map g.1).app _ ((Φ.map f.1).app _ _) = _
    rw [f.2, g.2]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

lemma e_ext {P P' : EO Φ q} (hi : P.i = P'.i) (hz : HEq P.z P'.z) : P = P' := by
  cases P; cases P'; cases hi; cases hz; rfl

lemma e_hom_ext {P P' : EO Φ q} {f g : P ⟶ P'} (h : f.1 = g.1) : f = g := Subtype.ext h

lemma e_comp_val {P P' P'' : EO Φ q} (f : P ⟶ P') (g : P' ⟶ P'') : (f ≫ g).1 = f.1 ≫ g.1 := rfl

lemma e_eqToHom_val {P P' : EO Φ q} (h : P = P') :
    (eqToHom h).1 = eqToHom (congrArg EO.i h) := by
  subst h; rfl

variable (Φ)

/-- The projection `ℰ_q(Φ) ⥤ I`. -/
def eπ (q : ℕ) : EO Φ q ⥤ I where
  obj P := P.i
  map f := f.1

/-- **Simplicial operators on elements.** -/
def eRe {k q : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) : EO Φ q ⥤ EO Φ k where
  obj P := ⟨P.i, (Φ.obj P.i).map φ.op P.z⟩
  map f := ⟨f.1, (NatTrans.naturality_apply (Φ.map f.1) φ.op _).trans
    (congrArg ((Φ.obj _).map φ.op) f.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma eRe_id (q : ℕ) : eRe Φ (𝟙 ⦋q⦌) = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun P => e_ext rfl (heq_of_eq ?_)) (fun P P' f => ?_)
  · change (Φ.obj P.i).map (𝟙 _) P.z = P.z
    rw [Functor.map_id_apply]
  · refine e_hom_ext ?_
    rw [e_comp_val, e_comp_val, e_eqToHom_val, e_eqToHom_val]
    change _ = eqToHom (rfl : P.i = P.i) ≫ _ ≫ eqToHom (rfl : P'.i = P'.i)
    simp only [eqToHom_refl, Category.id_comp]
    first | rfl | exact (Category.comp_id _).symm

lemma eRe_comp {l k q : ℕ} (ψ : ⦋l⦌ ⟶ ⦋k⦌) (φ : ⦋k⦌ ⟶ ⦋q⦌) :
    eRe Φ (ψ ≫ φ) = eRe Φ φ ⋙ eRe Φ ψ := by
  refine CategoryTheory.Functor.ext (fun P => e_ext rfl (heq_of_eq ?_)) (fun P P' f => ?_)
  · change (Φ.obj P.i).map (ψ ≫ φ).op P.z = (Φ.obj P.i).map ψ.op ((Φ.obj P.i).map φ.op P.z)
    rw [op_comp, Functor.map_comp_apply]
  · refine e_hom_ext ?_
    rw [e_comp_val, e_comp_val, e_eqToHom_val, e_eqToHom_val]
    change _ = eqToHom (rfl : P.i = P.i) ≫ _ ≫ eqToHom (rfl : P'.i = P'.i)
    simp only [eqToHom_refl, Category.id_comp]
    first | rfl | exact (Category.comp_id _).symm

/-- **The bar `b(I, Φ)`**: `[q] ↦ N ℰ_q(Φ)`. -/
def eBar : BisSet.{u} where
  obj U := nerve (EO Φ U.unop.len)
  map φ := nerveMap (eRe Φ φ.unop)
  map_id U := by
    change nerveMap (eRe Φ (𝟙 ⦋U.unop.len⦌)) = _
    rw [eRe_id]; rfl
  map_comp φ ψ := by
    change nerveMap (eRe Φ (ψ.unop ≫ φ.unop)) = _
    rw [eRe_comp]; rfl

/-! ### The index augmentation -/

/-- The constant bisimplicial set on `N I`. -/
abbrev nB (I : Type u) [SmallCategory I] : BisSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (nerve I)

/-- The index augmentation `b(I, Φ) ⟶ N I`. -/
def eIdx : eBar Φ ⟶ nB I where
  app U := nerveMap (eπ Φ U.unop.len)
  naturality _ _ _ := rfl

/-- The diagonal of the constant bisimplicial set on `N I` is `N I`. -/
def diagNB (I : Type u) [SmallCategory I] : diag.obj (nB I) ≅ nerve I :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} θ => by
    change ((nB I).map θ).app _ ≫ ((nB I).obj _).map θ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    exact Category.id_comp _)

/-- **The index augmentation** `diag b(I, Φ) ⟶ N I`. -/
def barIdxE : diag.obj (eBar Φ) ⟶ nerve I := diag.map (eIdx Φ) ≫ (diagNB I).hom

variable {Φ}

/-! ### Columns -/

/-- Chains of elements are determined by their chains of indices and first simplex. -/
lemma eChain_ext {n : ℕ} (G G' : Fin (n + 1) ⥤ EO Φ q)
    (hA : G ⋙ eπ Φ q = G' ⋙ eπ Φ q) (h0 : HEq (G.obj 0).z (G'.obj 0).z) : G = G' := by
  have hobj : ∀ i, (G.obj i).i = (G'.obj i).i := fun i => Functor.congr_obj hA i
  have hmap : ∀ {i j : Fin (n + 1)} (f : i ⟶ j), (G.map f).1 =
      eqToHom (hobj i) ≫ (G'.map f).1 ≫ eqToHom (hobj j).symm := fun f =>
    Functor.congr_hom hA f
  have key : ∀ {a a' b b' : I} (ea : a = a') (eb : b = b') (f : a ⟶ b) (f' : a' ⟶ b')
      (_ : f = eqToHom ea ≫ f' ≫ eqToHom eb.symm) (z : (Φ.obj a).obj (op ⦋q⦌))
      (z' : (Φ.obj a').obj (op ⦋q⦌)) (_ : HEq z z'), HEq ((Φ.map f).app _ z) ((Φ.map f').app _ z') := by
    intro a a' b b' ea eb f f' hf z z' hz
    subst ea eb
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
    subst hf
    cases hz
    rfl
  have hz : ∀ i, HEq (G.obj i).z (G'.obj i).z := by
    intro i
    have e1 := (G.map (homOfLE (Fin.zero_le i))).2
    have e2 := (G'.map (homOfLE (Fin.zero_le i))).2
    rw [← e1, ← e2]
    exact key (hobj 0) (hobj i) _ _ (hmap _) _ _ h0
  refine CategoryTheory.Functor.ext (fun i => e_ext (hobj i) (hz i)) (fun i j f => ?_)
  refine e_hom_ext ?_
  rw [e_comp_val, e_comp_val, e_eqToHom_val, e_eqToHom_val]
  exact hmap f

/-- The chain of elements over a chain of indices with a first simplex. -/
def eLift {n : ℕ} (c : Fin (n + 1) ⥤ I) (z : (Φ.obj (c.obj 0)).obj (op ⦋q⦌)) :
    Fin (n + 1) ⥤ EO Φ q where
  obj i := ⟨c.obj i, (Φ.map (c.map (homOfLE (Fin.zero_le i)))).app _ z⟩
  map {i j} f := ⟨c.map f, by
    change (Φ.map (c.map f)).app _ ((Φ.map (c.map (homOfLE (Fin.zero_le i)))).app _ z) = _
    rw [← NatTrans.comp_app_apply, ← Φ.map_comp, ← c.map_comp]
    rfl⟩
  map_id i := e_hom_ext (c.map_id i)
  map_comp f g := e_hom_ext (c.map_comp f g)

lemma eLift_z0 {n : ℕ} (c : Fin (n + 1) ⥤ I) (z : (Φ.obj (c.obj 0)).obj (op ⦋q⦌)) :
    ((eLift c z).obj 0).z = z := by
  change (Φ.map (c.map (homOfLE (Fin.zero_le 0)))).app _ z = z
  rw [show homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 0 from Subsingleton.elim _ _, c.map_id,
    Φ.map_id]
  rfl

variable (Φ)

/-- The coefficient family of a column. -/
abbrev colXE (p : SimplexCategoryᵒᵖ) (c : (nerve I).obj p) : SSet.{u} := Φ.obj (c.obj 0)

/-- **A column of the bar as a disjoint union.** -/
def colMapE (p : SimplexCategoryᵒᵖ) : (eBar Φ).flip.obj p ⟶ sig (colXE Φ p) where
  app U := ↾fun c' => (⟨c' ⋙ eπ Φ _, (c'.obj 0).z⟩ : Σ c, (colXE Φ p c).obj U)
  naturality _ _ _ := rfl

lemma colMapE_bijective (p U : SimplexCategoryᵒᵖ) :
    Function.Bijective ((colMapE Φ p).app U) := by
  refine ⟨fun c₁ c₂ h => ?_, fun ⟨c, z⟩ => ⟨eLift c z, ?_⟩⟩
  · exact eChain_ext c₁ c₂ (congrArg Sigma.fst h) (Sigma.mk.inj_iff.1 h).2
  · change (⟨eLift c z ⋙ eπ Φ _, ((eLift c z).obj 0).z⟩ : Σ c, (colXE Φ p c).obj U) = ⟨c, z⟩
    exact Sigma.ext rfl (heq_of_eq (eLift_z0 c z))

instance isIso_colMapE (p : SimplexCategoryᵒᵖ) : IsIso (colMapE Φ p) := by
  have : ∀ U, IsIso ((colMapE Φ p).app U) := fun U =>
    (isIso_iff_bijective _).2 (colMapE_bijective Φ p U)
  exact NatIso.isIso_of_isIso_app _

lemma eIdx_col (p : SimplexCategoryᵒᵖ) :
    ((CategoryTheory.flipFunctor _ _ _).map (eIdx Φ)).app p =
      colMapE Φ p ≫ sigMap (fun c => toPt (colXE Φ p c)) ≫ sigPt _ := rfl

/-- **The index augmentation is weak for weakly contractible coefficients.** -/
theorem barIdxE_weak (h : ∀ i, WContr (Φ.obj i)) : SSetW.IsWeakEquivalence (barIdxE Φ) := by
  refine (Diagonal.diag_weakEquivalence_of_levelwise_inner _ fun p => ?_).comp
    (SSetW.isWeakEquivalence_of_isIso _)
  rw [eIdx_col]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (sig_proj_weak _ fun c => h (c.obj 0))

/-! ### Reindexing -/

section Reix

variable {A : Type u} [SmallCategory A] (u : A ⥤ I)

/-- Reindexing on elements. -/
def eU (q : ℕ) : EO (u ⋙ Φ) q ⥤ EO Φ q where
  obj P := ⟨u.obj P.i, P.z⟩
  map f := ⟨u.map f.1, f.2⟩
  map_id _ := e_hom_ext (u.map_id _)
  map_comp _ _ := e_hom_ext (u.map_comp _ _)

/-- **Reindexing** `b(A, Φ u) ⟶ b(I, Φ)`. -/
def eReix : eBar (u ⋙ Φ) ⟶ eBar Φ where
  app U := nerveMap (eU Φ u U.unop.len)
  naturality _ _ _ := rfl

lemma eReix_idx : diag.map (eReix Φ u) ≫ barIdxE Φ = barIdxE (u ⋙ Φ) ≫ nerveMap u := by
  ext n c
  rfl

/-- **Reindexing is weak** when `N u` is weak and the coefficients are weakly contractible. -/
theorem eReix_weak (hu : SSetW.IsWeakEquivalence (nerveMap u)) (h : ∀ i, WContr (Φ.obj i)) :
    SSetW.IsWeakEquivalence (diag.map (eReix Φ u)) := by
  refine SSetW.IsWeakEquivalence.of_comp_left (barIdxE_weak Φ h) ?_
  rw [eReix_idx]
  exact (barIdxE_weak (u ⋙ Φ) fun a => h (u.obj a)).comp hu

/-- Conversely, `N u` is weak when reindexing is (weakly contractible coefficients). -/
theorem nerve_weak_of_eReix (hr : SSetW.IsWeakEquivalence (diag.map (eReix Φ u)))
    (h : ∀ i, WContr (Φ.obj i)) : SSetW.IsWeakEquivalence (nerveMap u) := by
  refine SSetW.IsWeakEquivalence.of_comp_right (barIdxE_weak (u ⋙ Φ) fun a => h (u.obj a)) ?_
  rw [← eReix_idx]
  exact hr.comp (barIdxE_weak Φ h)

end Reix

/-! ### Coefficient maps -/

section CoefMap

variable {Φ} {Ψ : I ⥤ SSet.{u}} (α : Φ ⟶ Ψ)

lemma coef_nat {i i' : I} (f : i ⟶ i') (z : (Φ.obj i).obj (op ⦋q⦌)) :
    (Ψ.map f).app _ ((α.app i).app _ z) = (α.app i').app _ ((Φ.map f).app _ z) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, α.naturality]

/-- A coefficient map on elements. -/
def eM (q : ℕ) : EO Φ q ⥤ EO Ψ q where
  obj P := ⟨P.i, (α.app P.i).app _ P.z⟩
  map f := ⟨f.1, (coef_nat α f.1 _).trans (congrArg _ f.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma eM_eRe {k q : ℕ} (φ : ⦋k⦌ ⟶ ⦋q⦌) : eRe Φ φ ⋙ eM α k = eM α q ⋙ eRe Ψ φ := by
  refine CategoryTheory.Functor.ext (fun P => e_ext rfl (heq_of_eq ?_)) (fun P P' f => ?_)
  · exact (NatTrans.naturality_apply (α.app P.i) φ.op P.z)
  · refine e_hom_ext ?_
    rw [e_comp_val, e_comp_val, e_eqToHom_val, e_eqToHom_val]
    change _ = eqToHom (rfl : P.i = P.i) ≫ _ ≫ eqToHom (rfl : P'.i = P'.i)
    simp only [eqToHom_refl, Category.id_comp]
    first | rfl | exact (Category.comp_id _).symm

/-- **The coefficient map** `b(I, Φ) ⟶ b(I, Ψ)`. -/
def eMap : eBar Φ ⟶ eBar Ψ where
  app U := nerveMap (eM α U.unop.len)
  naturality U V φ := by
    change nerveMap (eRe Φ φ.unop) ≫ nerveMap (eM α _) = nerveMap (eM α _) ≫ nerveMap (eRe Ψ φ.unop)
    rw [← SignedWordHammockDiagram.ThmA.nerveMap_comp, ← SignedWordHammockDiagram.ThmA.nerveMap_comp, eM_eRe]

lemma eMap_col (p : SimplexCategoryᵒᵖ) :
    ((CategoryTheory.flipFunctor _ _ _).map (eMap α)).app p ≫ colMapE Ψ p =
      colMapE Φ p ≫ sigMap (fun c => α.app (c.obj 0)) := rfl

/-- **Objectwise weak coefficient maps give weak maps of bars.** -/
theorem eMap_weak (h : ∀ i, SSetW.IsWeakEquivalence (α.app i)) :
    SSetW.IsWeakEquivalence (diag.map (eMap α)) := by
  refine Diagonal.diag_weakEquivalence_of_levelwise_inner _ fun p => ?_
  have e : ((CategoryTheory.flipFunctor _ _ _).map (eMap α)).app p =
      colMapE Φ p ≫ sigMap (fun c => α.app (c.obj 0)) ≫ inv (colMapE Ψ p) := by
    rw [← Category.assoc, ← eMap_col, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    ((sigMap_weak _ fun c => h (c.obj 0)).comp (SSetW.isWeakEquivalence_of_isIso _))

end CoefMap

/-! ### Evaluation of a cocone -/

section Aug

variable {Φ} {H : SSet.{u}}

/-- A cocone `Φ ⟹ H`: maps `Φ(i) ⟶ H` compatible with the arrows of `I`. -/
structure Coc (Φ : I ⥤ SSet.{u}) (H : SSet.{u}) where
  /-- the components -/
  ε : ∀ i, Φ.obj i ⟶ H
  w : ∀ {i j : I} (f : i ⟶ j), Φ.map f ≫ ε j = ε i

lemma Coc.ext' {c c' : Coc Φ H} (h : c.ε = c'.ε) : c = c' := by
  cases c; cases c'; cases h; rfl

lemma Coc.w_apply (c : Coc Φ H) {i j : I} (f : i ⟶ j) (z : (Φ.obj i).obj (op ⦋q⦌)) :
    (c.ε j).app _ ((Φ.map f).app _ z) = (c.ε i).app _ z := by
  rw [← NatTrans.comp_app_apply, c.w]

/-- The value of an element. -/
def cval (c : Coc Φ H) (P : EO Φ q) : H.obj (op ⦋q⦌) := (c.ε P.i).app _ P.z

lemma cval_hom (c : Coc Φ H) {P P' : EO Φ q} (f : P ⟶ P') : cval c P = cval c P' := by
  unfold cval
  rw [← f.2, c.w_apply]

/-- **The value functor** `ℰ_q(Φ) ⥤ Discrete H_q`. -/
def eV (c : Coc Φ H) (q : ℕ) : EO Φ q ⥤ Discrete (H.obj (op ⦋q⦌)) where
  obj P := ⟨cval c P⟩
  map f := eqToHom (congrArg Discrete.mk (cval_hom c f))

/-- The constant (in the nerve direction) bisimplicial set on `H`. -/
abbrev hB (H : SSet.{u}) : BisSet.{u} := H ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The diagonal of `hB H` is `H`. -/
def diagHB (H : SSet.{u}) : diag.obj (hB H) ≅ H :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} θ => by
    change ((hB H).map θ).app _ ≫ ((hB H).obj _).map θ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    exact Category.comp_id _)

/-- The evaluation function in fixed degrees. -/
def eAugFun (c : Coc Φ H) (U p : SimplexCategoryᵒᵖ) :
    ((eBar Φ).obj U).obj p → ((hB H).obj U).obj p :=
  fun ch => cval (q := U.unop.len) c (ch.obj 0)

/-- The evaluation in a fixed flag degree. -/
def eAugApp (c : Coc Φ H) (U : SimplexCategoryᵒᵖ) : (eBar Φ).obj U ⟶ (hB H).obj U where
  app p := ↾(eAugFun c U p)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun ch =>
    (cval_hom c (ch.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).symm

/-- **The evaluation** `b(I, Φ) ⟶ H` of a cocone. -/
def eAug (c : Coc Φ H) : eBar Φ ⟶ hB H where
  app U := eAugApp c U
  naturality _ _ φ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun ch =>
    NatTrans.naturality_apply (c.ε (ch.obj 0).i) φ (ch.obj 0).z)

lemma eAug_app (c : Coc Φ H) (U : SimplexCategoryᵒᵖ) :
    (eAug c).app U = nerveMap (eV c U.unop.len) ≫ (NecklaceBarConstruction.nDiscIso (H.obj U)).hom := by
  ext p ch
  rfl

/-- **The evaluation** `diag b(I, Φ) ⟶ H`. -/
def barAugE (c : Coc Φ H) : diag.obj (eBar Φ) ⟶ H := diag.map (eAug c) ≫ (diagHB H).hom

/-- The evaluation is weak when every value functor is weak on nerves. -/
theorem barAugE_weak (c : Coc Φ H) (h : ∀ q, SSetW.IsWeakEquivalence (nerveMap (eV c q))) :
    SSetW.IsWeakEquivalence (barAugE c) := by
  refine (Diagonal.diag_weakEquivalence_of_levelwise _ fun U => ?_).comp
    (SSetW.isWeakEquivalence_of_isIso _)
  rw [eAug_app]
  exact (h _).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- The reindexed cocone. -/
def Coc.reix (c : Coc Φ H) {A : Type u} [SmallCategory A] (u : A ⥤ I) : Coc (u ⋙ Φ) H :=
  ⟨fun a => c.ε (u.obj a), fun f => c.w (u.map f)⟩

/-- A cocone precomposed with a coefficient map. -/
def Coc.pre (c : Coc Φ H) {Ψ : I ⥤ SSet.{u}} (α : Ψ ⟶ Φ) : Coc Ψ H :=
  ⟨fun i => α.app i ≫ c.ε i, fun {i j} f => by
    rw [← Category.assoc, α.naturality, Category.assoc, c.w]⟩

/-- A cocone postcomposed with a map. -/
def Coc.post (c : Coc Φ H) {H' : SSet.{u}} (g : H ⟶ H') : Coc Φ H' :=
  ⟨fun i => c.ε i ≫ g, fun {i j} f => by rw [← Category.assoc, c.w]⟩

lemma barAugE_reix (c : Coc Φ H) {A : Type u} [SmallCategory A] (u : A ⥤ I) :
    diag.map (eReix Φ u) ≫ barAugE c = barAugE (c.reix u) := by
  ext n ch
  rfl

lemma barAugE_pre (c : Coc Φ H) {Ψ : I ⥤ SSet.{u}} (α : Ψ ⟶ Φ) :
    diag.map (eMap α) ≫ barAugE c = barAugE (c.pre α) := by
  ext n ch
  rfl

lemma barAugE_post (c : Coc Φ H) {H' : SSet.{u}} (g : H ⟶ H') :
    barAugE c ≫ g = barAugE (c.post g) := by
  ext n ch
  rfl

end Aug

end StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction
