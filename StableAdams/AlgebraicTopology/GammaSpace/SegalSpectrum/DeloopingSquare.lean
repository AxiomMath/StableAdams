module

public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.PathObject
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.HomotopyCartesianDescent
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ExtraDegeneracy
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Product
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.BarConstruction
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Segal's delooping square for `∇(B)`

Fix a Γ-space `B` and `n`.

* `Dfun B n : FinPt ⥤ PtSSet`, `A ↦ diag_k B(A ∧ Sⁿ_k)_k` (so `Dfun B n (S¹_k)` in degree `k`
  is `∇(B)ₙ₊₁` in degree `k`, and `Dfun B n 𝟏 ≅ ∇(B)ₙ`), `Dt` its underlying simplicial sets;
* `G X = X ⋙ Dt` for a simplicial finite pointed set `X`, a bisimplicial set (outer index the
  simplicial direction of `X`), and `proj : G P ⟶ G S¹` induced by the quotient
  `P = Δ[1] → S¹` (`SegalPath`);
* `isWeakEquivalence_Dt_wedge`: for special `B`, `Dt` sends wedge decompositions to weak
  equivalences `Dt(A) → Dt(A₁) × Dt(A₂)` (diagonal of the levelwise `isWeakEquivalence_wedge`);
* `fibre_hc`: for special `B`, each fibre square `Dt 𝟏 → Dt P_q` over `Dt 𝟎 → Dt S¹_q` is
  homotopy cartesian (it is weakly equivalent to the product square, `isHomotopyCartesian_prod`);
* `outerHC_proj`: for special `B` and `n ≥ 1`, every outer square of `proj` is homotopy cartesian
  (right cancellation `isHomotopyCartesian_paste_right`; the vertices of `Dt S¹_q` are a single
  point because `Sⁿ_0 = 𝟎`);
* `vertex_hc_proj`: hence (`ConstantPositiveRunCompletion.vertex_hc`) the square `G(P)₀ → diag G(P)` over
  `G(S¹)₀ → diag G(S¹)` is homotopy cartesian;
* `weak_diag_pathAug`: `diag G(P) → Dt 𝟎` is a weak equivalence (extra degeneracy of `P`,
  `MonadicBarRectification.Cyl.weak_diag_of_extraDegeneracy`);
* `diagCircleIso : diag G(S¹) ≅ ∇(B)ₙ₊₁` (identity in every degree).
-/

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Simplicial
  HomotopicalAlgebra

universe u

noncomputable section

open StableAdams.GammaSpaceHomotopyTheory.GammaSpace

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback SegalPath Bisimplicial

attribute [local instance] KanQuillen.modelCategory

/-! ### Wedges are stable under smashing -/

lemma smashPair_eq_smashPair {m k : ℕ} {i i' : Fin (m + 1)} {j j' : Fin (k + 1)}
    (h : FinPt.smashPair (n := k) i j = FinPt.smashPair i' j')
    (hne : FinPt.smashPair (n := k) i j ≠ 0) : i = i' ∧ j = j' := by
  have hi : i ≠ 0 := fun h0 => hne ((FinPt.smashPair_eq_zero_iff _ _).2 (Or.inl h0))
  have hj : j ≠ 0 := fun h0 => hne ((FinPt.smashPair_eq_zero_iff _ _).2 (Or.inr h0))
  have hne' : FinPt.smashPair (n := k) i' j' ≠ 0 := h ▸ hne
  have hi' : i' ≠ 0 := fun h0 => hne' ((FinPt.smashPair_eq_zero_iff _ _).2 (Or.inl h0))
  have hj' : j' ≠ 0 := fun h0 => hne' ((FinPt.smashPair_eq_zero_iff _ _).2 (Or.inr h0))
  obtain ⟨a, rfl⟩ := Fin.eq_succ_of_ne_zero hi
  obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero hj
  obtain ⟨a', rfl⟩ := Fin.eq_succ_of_ne_zero hi'
  obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero hj'
  obtain ⟨h1, h2⟩ := FinPt.smashPair_inj h
  exact ⟨by rw [h1], by rw [h2]⟩

/-- A wedge decomposition smashed with `S` is a wedge decomposition. -/
theorem IsWedge.smash {A A₁ A₂ : FinPt} {f : A ⟶ A₁} {g : A ⟶ A₂} (h : IsWedge f g) (S : FinPt) :
    IsWedge (FinPt.smashHom f (𝟙 S)) (FinPt.smashHom g (𝟙 S)) where
  cover x hx := by
    obtain ⟨a, s, rfl⟩ := FinPt.exists_smashPair (m := A.n) (n := S.n) x
    have ha : a ≠ 0 := fun h0 => hx ((FinPt.smashPair_eq_zero_iff _ _).2 (Or.inl h0))
    have hs : s ≠ 0 := fun h0 => hx ((FinPt.smashPair_eq_zero_iff _ _).2 (Or.inr h0))
    simp only [FinPt.smashHom_smashPair, FinPt.id_toFun, id, ne_eq,
      FinPt.smashPair_eq_zero_iff]
    have := h.cover a ha
    tauto
  inj₁ x y hx hxy := by
    obtain ⟨a, s, rfl⟩ := FinPt.exists_smashPair (m := A.n) (n := S.n) x
    obtain ⟨b, t, rfl⟩ := FinPt.exists_smashPair (m := A.n) (n := S.n) y
    simp only [FinPt.smashHom_smashPair, FinPt.id_toFun, id] at hxy hx
    obtain ⟨h1, h2⟩ := smashPair_eq_smashPair hxy hx
    have hfa : f.toFun a ≠ 0 := fun h0 => hx ((FinPt.smashPair_eq_zero_iff _ _).2 (Or.inl h0))
    rw [h.inj₁ a b hfa h1, h2]
  inj₂ x y hx hxy := by
    obtain ⟨a, s, rfl⟩ := FinPt.exists_smashPair (m := A.n) (n := S.n) x
    obtain ⟨b, t, rfl⟩ := FinPt.exists_smashPair (m := A.n) (n := S.n) y
    simp only [FinPt.smashHom_smashPair, FinPt.id_toFun, id] at hxy hx
    obtain ⟨h1, h2⟩ := smashPair_eq_smashPair hxy hx
    have hga : g.toFun a ≠ 0 := fun h0 => hx ((FinPt.smashPair_eq_zero_iff _ _).2 (Or.inl h0))
    rw [h.inj₂ a b hga h1, h2]
  surj₁ c := by
    obtain ⟨y, s, rfl⟩ := FinPt.exists_smashPair (m := A₁.n) (n := S.n) c
    obtain ⟨a, rfl⟩ := h.surj₁ y
    exact ⟨FinPt.smashPair a s, by rw [FinPt.smashHom_smashPair]; rfl⟩
  surj₂ c := by
    obtain ⟨y, s, rfl⟩ := FinPt.exists_smashPair (m := A₂.n) (n := S.n) c
    obtain ⟨a, rfl⟩ := h.surj₂ y
    exact ⟨FinPt.smashPair a s, by rw [FinPt.smashHom_smashPair]; rfl⟩

/-! ### The functor `A ↦ diag B(A ∧ Sⁿ)` -/

/-- The diagonal, as a functor. -/
def diagonalFunctor (C : Type*) [Category C] :
    (SimplexCategoryᵒᵖ ⥤ SimplicialObject C) ⥤ SimplicialObject C where
  obj := diagonal
  map := diagonalMap
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

namespace SegalDeloop

variable (B : GammaSpace.{u}) (n : ℕ)

/-- `A ↦ (k ↦ B(A ∧ Sⁿ_k))`. -/
def smashSphere : FinPt ⥤ (SimplexCategoryᵒᵖ ⥤ PtSSet.{u}) :=
  Functor.curry.obj FinPt.smash ⋙ (Functor.whiskeringLeft _ _ _).obj (sphere n) ⋙
    (Functor.whiskeringRight _ _ _).obj B.obj

/-- `A ↦ diag_k B(A ∧ Sⁿ_k)_k`. -/
def Dfun : FinPt ⥤ PtSSet.{u} := smashSphere B n ⋙ diagonalFunctor Pointed.{u}

/-- The underlying simplicial sets of `Dfun`. -/
abbrev Dt : FinPt ⥤ SSet.{u} := Dfun B n ⋙ PtSSet.toSSet

/-- The bisimplicial set `(q, k) ↦ B(X_q ∧ Sⁿ_k)_k`. -/
abbrev G (X : SimplicialObject FinPt) : BisSet.{u} := X ⋙ Dt B n

/-- The map `G P ⟶ G S¹` induced by the quotient `Δ[1] → S¹`. -/
def proj : G B n pathObj ⟶ G B n circle := Functor.whiskerRight pathProj (Dt B n)

/-- The bisimplicial set `k ↦ B(A ∧ Sⁿ_k)` whose diagonal is `Dt A`. -/
abbrev GA (A : FinPt) : BisSet.{u} := (smashSphere B n).obj A ⋙ PtSSet.toSSet

/-- `GA` on maps. -/
abbrev GAmap {A A' : FinPt} (f : A ⟶ A') : GA B n A ⟶ GA B n A' :=
  Functor.whiskerRight ((smashSphere B n).map f) PtSSet.toSSet

lemma Dt_obj (A : FinPt) : (Dt B n).obj A = diag.obj (GA B n A) := rfl

lemma Dt_map {A A' : FinPt} (f : A ⟶ A') : (Dt B n).map f = diag.map (GAmap B n f) := rfl

lemma Dt_map_app {A A' : FinPt} (f : A ⟶ A') (K : SimplexCategoryᵒᵖ)
    (x : ((Dt B n).obj A).obj K) :
    ((Dt B n).map f).app K x = B.act (FinPt.smashHom f (𝟙 ((sphere n).obj K))) K x := rfl

lemma subsingleton_Dt_of_n_eq_zero (A : FinPt) (hA : A.n = 0) (K : SimplexCategoryᵒᵖ) :
    Subsingleton (((Dt B n).obj A).obj K) :=
  B.subsingleton_of_n_eq_zero (X := FinPt.smashObj A ((sphere n).obj K))
    (by simp [hA]) K

lemma subsingleton_Dt_vertex (m : ℕ) (A : FinPt) :
    Subsingleton (((Dt B (m + 1)).obj A) _⦋0⦌) :=
  B.subsingleton_of_n_eq_zero (X := FinPt.smashObj A ((sphere (m + 1)).obj (op ⦋0⦌)))
    (by simp [FinPt.smashObj, circle]) _

/-! ### Products of the bisimplicial sets -/

/-- The levelwise product of two bisimplicial sets (outer index). -/
def prodBis (X Y : BisSet.{u}) : BisSet.{u} where
  obj k := X.obj k ⊗ Y.obj k
  map θ := X.map θ ⊗ₘ Y.map θ
  map_id k := by simp
  map_comp f g := by simp [tensorHom_comp_tensorHom]

/-- The diagonal of a levelwise product is the product of the diagonals. -/
def diagProdIso (X Y : BisSet.{u}) : diag.obj (prodBis X Y) ≅ diag.obj X ⊗ diag.obj Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

lemma isWeakEquivalence_diagProdIso (X Y : BisSet.{u}) :
    SSetW.IsWeakEquivalence (diagProdIso X Y).hom :=
  SSetW.isWeakEquivalence_of_isIso _

/-- `(B f, B g)` on the bisimplicial level. -/
def wedgeBis {A A₁ A₂ : FinPt} (f : A ⟶ A₁) (g : A ⟶ A₂) :
    GA B n A ⟶ prodBis (GA B n A₁) (GA B n A₂) where
  app k := lift ((GAmap B n f).app k) ((GAmap B n g).app k)
  naturality k l θ := by
    refine CartesianMonoidalCategory.hom_ext (C := SSet.{u}) _ _ ?_ ?_
    · simp only [prodBis, Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
      exact ((GAmap B n f).naturality θ)
    · simp only [prodBis, Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
      exact ((GAmap B n g).naturality θ)

lemma lift_Dt_eq {A A₁ A₂ : FinPt} (f : A ⟶ A₁) (g : A ⟶ A₂) :
    lift ((Dt B n).map f) ((Dt B n).map g) =
      diag.map (wedgeBis B n f g) ≫ (diagProdIso _ _).hom := rfl

/-- **`Dt` sends wedge decompositions to weak equivalences** (special `B`). -/
theorem isWeakEquivalence_Dt_wedge (hB : B.IsSpecial) {A A₁ A₂ : FinPt} {f : A ⟶ A₁}
    {g : A ⟶ A₂} (h : IsWedge f g) :
    SSetW.IsWeakEquivalence (lift ((Dt B n).map f) ((Dt B n).map g)) := by
  rw [lift_Dt_eq]
  refine SSetW.IsWeakEquivalence.comp ?_ (isWeakEquivalence_diagProdIso _ _)
  refine Diagonal.diag_weakEquivalence_of_levelwise _ fun k => ?_
  exact isWeakEquivalence_wedge B (h.smash ((sphere n).obj k)) hB

/-! ### The fibre squares -/

/-- The fibre inclusion `Dt 𝟏 → Dt P_q`. -/
abbrev incl (q : SimplexCategoryᵒᵖ) : (Dt B n).obj (FinPt.of 1) ⟶ (Dt B n).obj (pathObj.obj q) :=
  (Dt B n).map (pathIncl.app q)

/-- `Dt 𝟏 → Dt 𝟎`. -/
abbrev toPt : (Dt B n).obj (FinPt.of 1) ⟶ (Dt B n).obj (FinPt.of 0) :=
  (Dt B n).map (FinPt.toZero _)

/-- The basepoint `Dt 𝟎 → Dt S¹_q`. -/
abbrev basePt (q : SimplexCategoryᵒᵖ) :
    (Dt B n).obj (FinPt.of 0) ⟶ (Dt B n).obj (circle.obj q) :=
  (Dt B n).map (FinPt.fromZero _)

lemma fibre_w (q : SimplexCategoryᵒᵖ) :
    toPt B n ≫ basePt B n q = incl B n q ≫ (proj B n).app q := by
  change (Dt B n).map _ ≫ (Dt B n).map _ = (Dt B n).map _ ≫ (Dt B n).map _
  rw [← Functor.map_comp, ← Functor.map_comp, ← FinPt.zeroHom_eq]
  congr 1
  exact (pathIncl_proj q).symm

/-- **The fibre square is homotopy cartesian** (special `B`). -/
theorem fibre_hc (hB : B.IsSpecial) (q : SimplexCategoryᵒᵖ) :
    IsHomotopyCartesian sSetFact (basePt B n q) ((proj B n).app q) (toPt B n) (incl B n q)
      (fibre_w B n q) := by
  have hZ : ∀ K, Subsingleton (((Dt B n).obj (FinPt.of 0)).obj K) :=
    subsingleton_Dt_of_n_eq_zero B n _ rfl
  have hprod := isHomotopyCartesian_prod hZ (toPt B n) (basePt B n q)
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (𝟙 _) (lift ((Dt B n).map (pathRet q)) ((proj B n).app q)) (𝟙 _) (𝟙 _)
    (by simp) (by simp) (by simp) ?_ (SSetW.isWeakEquivalence_id _) ?_
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_id _)).2 hprod
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, Category.id_comp]
      rw [← Functor.map_comp]
      change (Dt B n).map (pathIncl.app q ≫ pathRet q) = _
      rw [pathIncl_ret, CategoryTheory.Functor.map_id]
      exact (lift_fst _ _).symm
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      exact (fibre_w B n q).symm
  · exact isWeakEquivalence_Dt_wedge B n hB (isWedge_path q)

/-- **Every outer square of `proj` is homotopy cartesian** (special `B`, `n ≥ 1`). -/
theorem outerHC_proj (hB : B.IsSpecial) (m : ℕ) :
    ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), MappingComplexComponents.OuterHC (proj B (m + 1)) θ := by
  intro q q' θ
  have e1 : basePt B (m + 1) q ≫ (Dt B (m + 1)).map (circle.map θ) = basePt B (m + 1) q' := by
    rw [← Functor.map_comp]; congr 1; exact FinPt.hom_zero_ext _ _
  have e2 : incl B (m + 1) q ≫ (Dt B (m + 1)).map (pathObj.map θ) = incl B (m + 1) q' := by
    rw [← Functor.map_comp]
    congr 1
    exact (pathIncl.naturality θ).symm.trans (Category.id_comp _)
  refine isHomotopyCartesian_paste_right (incl B (m + 1) q) ((Dt B (m + 1)).map (pathObj.map θ))
    (basePt B (m + 1) q) ((Dt B (m + 1)).map (circle.map θ)) (toPt B (m + 1))
    ((proj B (m + 1)).app q) ((proj B (m + 1)).app q') (fibre_w B (m + 1) q)
    ((proj B (m + 1)).naturality θ).symm (fibre_hc B (m + 1) hB q) ?_ ?_
  · exact (isHomotopyCartesian_congr _ e1 e2).2 (fibre_hc B (m + 1) hB q')
  · intro b
    have := subsingleton_Dt_vertex B m (circle.obj q)
    exact ⟨(((Dfun B (m + 1)).obj (FinPt.of 0)).obj (op ⦋0⦌)).point, Subsingleton.elim _ _⟩

/-- **The fixed-vertex square of `proj` is homotopy cartesian** (special `B`, `n ≥ 1`). -/
theorem vertex_hc_proj (hB : B.IsSpecial) (m : ℕ) :
    IsHomotopyCartesian sSetFact (ConstantPositiveRunCompletion.vertexChart (G B (m + 1) circle) 0 0)
      (diag.map (proj B (m + 1))) ((proj B (m + 1)).app (op ⦋0⦌))
      (ConstantPositiveRunCompletion.vertexChart (G B (m + 1) pathObj) 0 0)
      (ConstantPositiveRunCompletion.vertexChart_nat 0 0 (proj B (m + 1))) :=
  ConstantPositiveRunCompletion.vertex_hc _ (outerHC_proj B hB m) 0 0

/-! ### Contractibility of `diag G(P)` -/

/-- `P`, augmented to `𝟎`, after `Dt`. -/
abbrev pathAugDt : SimplicialObject.Augmented SSet.{u} :=
  ((SimplicialObject.Augmented.whiskering FinPt SSet.{u}).obj (Dt B n)).obj pathAug

/-- **`diag G(P) → Dt 𝟎` is a weak equivalence.** -/
theorem weak_diag_pathAug :
    SSetW.IsWeakEquivalence (diag.map (pathAugDt B n).hom ≫
      (MonadicBarRectification.Cyl.diagConstIso (pathAugDt B n).right).hom) :=
  MonadicBarRectification.Cyl.weak_diag_of_extraDegeneracy _ (pathExtraDegeneracy.map (Dt B n))

/-! ### `diag G(S¹) = ∇(B)ₙ₊₁` -/

lemma smashHom_comp_smashHom {X Y X' Y' X'' Y'' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y')
    (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    FinPt.smashHom f g ≫ FinPt.smashHom f' g' = FinPt.smashHom (f ≫ f') (g ≫ g') :=
  FinPt.smash_hom_ext fun i j => by simp

/-- `diag G(S¹) ≅ ∇(B)ₙ₊₁`, the identity in every degree. -/
def diagCircleIso : diag.obj (G B n circle) ≅ PtSSet.toSSet.obj (B.nablaLevel (n + 1)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {K L} θ => by
    ext x
    change ((B.obj.obj _).map θ).toFun (B.act (FinPt.smashHom (𝟙 _) ((sphere n).map θ)) K
        (B.act (FinPt.smashHom (circle.map θ) (𝟙 _)) K x)) =
      ((B.obj.obj _).map θ).toFun (B.act ((sphere (n + 1)).map θ) K x)
    have e : FinPt.smashHom (circle.map θ) (𝟙 ((sphere n).obj K)) ≫
        FinPt.smashHom (𝟙 (circle.obj L)) ((sphere n).map θ) = (sphere (n + 1)).map θ := by
      rw [smashHom_comp_smashHom, Category.comp_id, Category.id_comp]; rfl
    exact congrArg ((B.obj.obj _).map θ).toFun
      ((B.act_comp _ _ K x).symm.trans (congrArg (fun φ => B.act φ K x) e)))

lemma diagCircleIso_hom_app (K : SimplexCategoryᵒᵖ) (x : (diag.obj (G B n circle)).obj K) :
    (diagCircleIso B n).hom.app K x = x := rfl

end SegalDeloop

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
