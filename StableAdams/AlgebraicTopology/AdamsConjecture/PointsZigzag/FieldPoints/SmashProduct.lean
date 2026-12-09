module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RigidNerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Field points of the smash-power products `tX` of the actual `(S, N)` system

* `mConcat`: the model smash product (basepoint if either factor is the basepoint, else concatenation of the
  coordinate tuples), compatible with every label map (`mConcat_powLab`);
* **`XPts_tX`**: the smash-power product `tX = PO ≫ castX` of the `(S, N)` system on `F`-points is
  `mConcat` (positive ranks), via `prodApp_left/right/inr`, `castX_left`, `reC_liftN`, `catCoord`;
* `mIota_mConcat`, `normalizerMap_swap`: the Teichmüller map commutes with the model smash product,
  and every `normalizerMap` fixes the model block-swap element.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-! ### The model concatenation -/

section model

universe u

variable {G : Type u} {x : SimplexCategory}

/-- **The model smash product**: the basepoint if either factor is the basepoint, otherwise the
concatenation of the coordinate tuples. -/
def mConcat {a b : ℕ} : Pow G (a + 1) x → Pow G (b + 1) x → Pow G (a + 1 + (b + 1)) x
  | Sum.inl p, _ => Sum.inl p
  | Sum.inr _, Sum.inl p => Sum.inl p
  | Sum.inr f, Sum.inr g => Sum.inr (Fin.append f g)

lemma append_val_lt {α : Type*} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) (k : Fin (a + b)) (h : k.val < a) :
    Fin.append f g k = f ⟨k, h⟩ := by
  exact Fin.append_left f g ⟨k, h⟩

lemma append_val_ge {α : Type*} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) (k : Fin (a + b)) (h : ¬ k.val < a) :
    Fin.append f g k = g ⟨k - a, by omega⟩ := by
  have e : k = Fin.natAdd a ⟨k - a, by omega⟩ := Fin.ext (by simp; omega)
  exact (congrArg (Fin.append f g) e).trans (Fin.append_right f g _)

/-- Concatenation commutes with every label map. -/
lemma mConcat_powLab {H : Type u} (φ : G → H) {a b : ℕ} (v : Pow G (a + 1) x) (w : Pow G (b + 1) x) :
    powLab (a + 1 + (b + 1)) φ (mConcat v w) = mConcat (powLab (a + 1) φ v) (powLab (b + 1) φ w) := by
  rcases v with p | f <;> rcases w with q | g
  · rfl
  · rfl
  · rfl
  · change Sum.inr (fun k => compLab φ (Fin.append f g k)) = Sum.inr (Fin.append (fun k => compLab φ (f k)) _)
    congr 1
    funext k
    refine Fin.addCases (fun r => ?_) (fun r => ?_) k <;> simp

end model

variable (F : Type) [Field F]

/-- **The smash-power product `tX` of the `(S, N)` system on `F`-points is the model concatenation**
(positive ranks). -/
theorem XPts_tX (m k : ℕ) (s : SimplexCategoryᵒᵖ) (v : Pow Fˣ (m + 1) s.unop) (w : Pow Fˣ (k + 1) s.unop) :
    lift (XPts F (m + 1) s v) (XPts F (k + 1) s w) ≫ PZ.tX (m + 1) (k + 1) s =
      XPts F (m + 1 + (k + 1)) s (mConcat v w) := by
  ext1
  have h1 : (lift (XPts F (m + 1) s v) (XPts F (k + 1) s w) ≫ PZ.tX (m + 1) (k + 1) s).left =
      pullback.lift (powPt m v) (powPt k w) (toZB_eq _ _) ≫
        SplitSimplicial.prodApp (K := KS) m k s.unop ≫ (NModel.castX KS (NModel.hab m k) s).left := rfl
  rw [NModel.castX_left] at h1
  refine h1.trans ?_
  change _ = powPt (m + 1 + k) (mConcat v w)
  rcases v with p | f <;> rcases w with q | g <;> simp only [powPt, mConcat]
  · refine (SplitSimplicial.prodApp_left_assoc (K := KS) _ _ _ (toZB _) rfl _).trans ?_
    exact congrArg (toZB _ ≫ ·) (SplitSimplicial.inl_powRe (K := KS) _)
  · refine (SplitSimplicial.prodApp_left_assoc (K := KS) _ _ _ (toZB _) rfl _).trans ?_
    exact congrArg (toZB _ ≫ ·) (SplitSimplicial.inl_powRe (K := KS) _)
  · refine (SplitSimplicial.prodApp_right_assoc (K := KS) _ _ _ (toZB _) rfl _).trans ?_
    exact congrArg (toZB _ ≫ ·) (SplitSimplicial.inl_powRe (K := KS) _)
  · refine (SplitSimplicial.prodApp_inr_assoc (K := KS) _ _ _
      (SplitSimplicial.liftN (toZB _) m (fun j => compPt (f j)) (fun _ => compPt_p _))
      (SplitSimplicial.liftN (toZB _) k (fun j => compPt (g j)) (fun _ => compPt_p _)) rfl rfl (toZB_eq _ _) _).trans ?_
    refine (SplitSimplicial.inr_powRe (K := KS) _ _).trans ?_
    refine (congrArg (· ≫ coprod.inr) (SplitSimplicial.reC_liftN (K := KS) _ _ _)).trans ?_
    change _ = SplitSimplicial.liftN (toZB _) (m + 1 + k) (fun j => compPt (Fin.append f g j)) (fun _ => compPt_p _) ≫
      coprod.inr
    congr 1
    apply SplitSimplicial.prjN_ext
    intro j
    rw [SplitSimplicial.liftN_prj, SplitSimplicial.liftN_prj]
    change SplitSimplicial.catCoord m k _ _ (Fin.cast _ j) = _
    by_cases h : j.val < m + 1
    · rw [SplitSimplicial.catCoord_lt _ _ _ (by simpa using h), SplitSimplicial.liftN_prj,
        append_val_lt f g j h]
      rfl
    · rw [SplitSimplicial.catCoord_ge _ _ _ (by simpa using h), SplitSimplicial.liftN_prj,
        append_val_ge f g j h]
      rfl

/-- The Teichmüller map of model sphere points commutes with the model smash product. -/
theorem mIota_mConcat {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (m k : ℕ) (s : SimplexCategoryᵒᵖ)
    (v : Pow (Fqbar q)ˣ (m + 1) s.unop) (w : Pow (Fqbar q)ˣ (k + 1) s.unop) :
    mIota E (m + 1 + (k + 1)) s (mConcat v w) = mConcat (mIota E (m + 1) s v) (mIota E (k + 1) s w) :=
  mConcat_powLab (iota E) v w

/-- The model block-swap element is fixed by every `normalizerMap` (Teichmüller, Frobenius, `ψ`). -/
theorem normalizerMap_swap {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) (i j : ℕ) :
    normalizerMap f (⟨1, blockSwap i j⟩ : Normalizer (i + j) A) = ⟨1, blockSwap i j⟩ :=
  SemidirectProduct.ext (funext fun _ => map_one f) rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
