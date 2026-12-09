module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.ChainPosetAppend
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.NatTransZigzag
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CommaNerveCriterion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The last-object functor of the chain poset is a weak equivalence
-/

open CategoryTheory Limits Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace ChainPoset

open StableAdams.GammaSpaceHomotopyTheory SSet

variable {D : Type u} [SmallCategory D]

/-- The chain `(d)` with one object and no arrows. -/
def single (d : D) : Chain D := ⟨0, ComposableArrows.mk₀ d, fun i => i.elim0⟩

@[simp] lemma single_top (d : D) : (single d).top = d := rfl

/-- `(d)` is a face of every chain ending at `d` (select the last vertex). -/
lemma single_le (d : D) (τ : Chain D) (h : τ.top = d) : single d ≤ τ :=
  ⟨fun _ => Fin.last _, fun a b hab => by
    have ha := a.2
    have hb := b.2
    simp only [single] at ha hb
    rw [Fin.lt_def] at hab
    omega, ComposableArrows.ext₀ h.symm⟩

lemma eq_eqToHom_of_not_nonId {x y : D} {f : x ⟶ y} (hf : ¬ NonId f) :
    ∃ h : x = y, f = eqToHom h := by
  simpa [NonId] using hf

variable (ht : D → ℕ)
  (hht : ∀ {x y : D} (f : x ⟶ y), (∀ h : x = y, f ≠ eqToHom h) → ht x < ht y) (d : D)

/-- The chain `Tσ`: `σ` with `f` appended if `f` is not an identity, `σ` itself otherwise. -/
noncomputable def Tchain (Y : CostructuredArrow (last ht hht) d) : Chain D := by
  classical exact if hf : NonId Y.hom then Y.left.append Y.hom hf else Y.left

lemma Tchain_of_nonId (Y : CostructuredArrow (last ht hht) d) (hf : NonId Y.hom) :
    Tchain ht hht d Y = Y.left.append Y.hom hf := by
  simp only [Tchain, hf, ↓reduceDIte]

lemma Tchain_of_not (Y : CostructuredArrow (last ht hht) d) (hf : ¬ NonId Y.hom) :
    Tchain ht hht d Y = Y.left := by
  simp only [Tchain, hf, ↓reduceDIte]

lemma Tchain_top (Y : CostructuredArrow (last ht hht) d) : (Tchain ht hht d Y).top = d := by
  by_cases hf : NonId Y.hom
  · rw [Tchain_of_nonId ht hht d Y hf]
    exact Chain.append_top _ _ _
  · rw [Tchain_of_not ht hht d Y hf]
    obtain ⟨h, -⟩ := eq_eqToHom_of_not_nonId hf
    exact h

lemma le_Tchain (Y : CostructuredArrow (last ht hht) d) : Y.left ≤ Tchain ht hht d Y := by
  by_cases hf : NonId Y.hom
  · rw [Tchain_of_nonId ht hht d Y hf]
    exact Chain.le_append _ _ _
  · rw [Tchain_of_not ht hht d Y hf]

/-- **`T` on comma arrows.** A comma arrow `σ ≤ τ` extends to `Tσ ≤ Tτ`. -/
lemma Tchain_le {Y Y' : CostructuredArrow (last ht hht) d} (g : Y ⟶ Y') :
    Tchain ht hht d Y ≤ Tchain ht hht d Y' := by
  obtain ⟨δ, hδ, e⟩ := g.left.le
  have w : (last ht hht).map g.left ≫ Y'.hom = Y.hom := CostructuredArrow.w g
  rw [last_map ht hht g.left δ hδ e] at w
  by_cases hf' : NonId Y'.hom
  · have hf : NonId Y.hom := by
      apply nonId_of_ht_lt ht
      calc ht Y.left.top ≤ ht Y'.left.top := ht_le_of_hom ht hht ((last ht hht).map g.left)
        _ < ht d := hht _ hf'
    rw [Tchain_of_nonId ht hht d Y hf, Tchain_of_nonId ht hht d Y' hf']
    refine append_le _ hf (Fin.castSucc ∘ δ) (Fin.strictMono_castSucc.comp hδ)
      (e.trans (congrArg (hδ.monotone.functor ⋙ ·) (arrows_eq_castSucc_append Y'.hom)))
      (Fin.last _) (Fin.castSucc_lt_last _) (Chain.append_top _ _ _) ?_
    exact (heq_of_eq w.symm).trans ((heq_comp (face_obj (hδ := hδ) e _) rfl rfl
      (tail_heq δ hδ e) HEq.rfl).trans
      (appendArrows_map_castSucc_last_heq Y'.hom (δ (Fin.last _))).symm)
  · obtain ⟨hτ, hY'⟩ := eq_eqToHom_of_not_nonId hf'
    have hτ' : Y'.left.top = d := hτ
    by_cases hf : NonId Y.hom
    · rw [Tchain_of_nonId ht hht d Y hf, Tchain_of_not ht hht d Y' hf']
      have hlt : δ (Fin.last _) < Fin.last _ := by
        have h4 : ht (Y.left.arrows.obj (Fin.last _)) < ht d := hht _ hf
        rw [face_obj (hδ := hδ) e] at h4
        exact (Y'.left.strictMono_ht ht hht).lt_iff_lt.1
          (lt_of_lt_of_eq h4 (congrArg ht hτ'.symm))
      refine append_le _ hf δ hδ e (Fin.last _) hlt hτ' ?_
      refine (heq_of_eq w.symm).trans ?_
      rw [hY']
      exact (heq_comp_eqToHom _ _).trans ((tail_heq δ hδ e).trans
        (heq_map_homOfLE _ _ _ rfl rfl))
    · rw [Tchain_of_not ht hht d Y hf, Tchain_of_not ht hht d Y' hf']
      exact g.left.le

lemma last_map_comp_eqToHom {σ τ : Chain D} (f : σ ⟶ τ) (h₁ : σ.top = d) (h₂ : τ.top = d) :
    (last ht hht).map f ≫ eqToHom h₂ = eqToHom h₁ := by
  rw [last_map_eq_eqToHom ht hht f (h₁.trans h₂.symm)]
  simp

/-- The object `Tσ` of `E`, with the identity structure arrow `ℓ(Tσ) = d ⟶ d`. -/
noncomputable def Tobj (Y : CostructuredArrow (last ht hht) d) : CostructuredArrow (last ht hht) d :=
  CostructuredArrow.mk (Y := Tchain ht hht d Y) (eqToHom (Tchain_top ht hht d Y))

/-- **The endofunctor `T : E ⥤ E`.** -/
noncomputable def T : CostructuredArrow (last ht hht) d ⥤ CostructuredArrow (last ht hht) d where
  obj := Tobj ht hht d
  map {Y Y'} g := CostructuredArrow.homMk (homOfLE (Tchain_le ht hht d g))
    (last_map_comp_eqToHom ht hht d (homOfLE (Tchain_le ht hht d g)) (Tchain_top ht hht d Y)
      (Tchain_top ht hht d Y'))
  map_id _ := CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

lemma comma_aux (Y : CostructuredArrow (last ht hht) d) (τ : Chain D)
    (hτ : Tchain ht hht d Y = τ) (h : Y.left ≤ τ) (htop : τ.top = d) :
    (last ht hht).map (homOfLE h) ≫ eqToHom htop = Y.hom := by
  by_cases hf : NonId Y.hom
  · rw [Tchain_of_nonId ht hht d Y hf] at hτ
    subst hτ
    rw [last_map ht hht (homOfLE h) _ Fin.strictMono_castSucc (arrows_eq_castSucc_append Y.hom),
      ← heq_iff_eq]
    refine (heq_comp_eqToHom _ _).trans ((tail_heq _ _ _).trans ?_)
    refine (heq_map_homOfLE _ _ (Fin.castSucc_lt_last (Fin.last _)).le rfl rfl).trans
      ((appendArrows_map_castSucc_last_heq Y.hom (Fin.last _)).trans ?_)
    rw [map_homOfLE_of_eq _ _ rfl, eqToHom_refl]
    exact heq_of_eq (Category.id_comp _)
  · rw [Tchain_of_not ht hht d Y hf] at hτ
    subst hτ
    obtain ⟨h', hY⟩ := eq_eqToHom_of_not_nonId hf
    rw [last_map_eq_eqToHom ht hht _ rfl, hY]
    simp

/-- The old-chain inclusions `𝟭 E ⟶ T`; the comma equation is furnished by the structure arrow. -/
noncomputable def toT : 𝟭 (CostructuredArrow (last ht hht) d) ⟶ T ht hht d where
  app Y := CostructuredArrow.homMk (homOfLE (le_Tchain ht hht d Y))
    (comma_aux ht hht d Y (Tchain ht hht d Y) rfl (le_Tchain ht hht d Y) (Tchain_top ht hht d Y))
  naturality _ _ _ := CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

/-- The object `((d), 1_d)` of `E`. -/
noncomputable def bottom : CostructuredArrow (last ht hht) d :=
  CostructuredArrow.mk (Y := single d) (𝟙 d)

/-- Selecting the last vertex: `const ((d), 1_d) ⟶ T`. -/
noncomputable def fromBottom :
    (Functor.const (CostructuredArrow (last ht hht) d)).obj (bottom ht hht d) ⟶ T ht hht d where
  app Y := CostructuredArrow.homMk (homOfLE (single_le d _ (Tchain_top ht hht d Y)))
    (last_map_comp_eqToHom ht hht d (homOfLE (single_le d _ (Tchain_top ht hht d Y))) rfl
      (Tchain_top ht hht d Y))
  naturality _ _ _ := CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)

lemma natTransZigzag :
    SimplicialModel.NatTransZigzag (CostructuredArrow (last ht hht) d)
      (CostructuredArrow (last ht hht) d) (𝟭 _) ((Functor.const _).obj (bottom ht hht d)) :=
  Relation.EqvGen.trans _ (T ht hht d) _
    (Relation.EqvGen.rel _ _ (⟨toT ht hht d⟩ : Nonempty (𝟭 _ ⟶ T ht hht d)))
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      (⟨fromBottom ht hht d⟩ : Nonempty ((Functor.const _).obj (bottom ht hht d) ⟶ T ht hht d))))

/-- **The comma categories `ℓ_D ↓ d` are weakly contractible.** -/
theorem isWeakEquivalence_nerve_comma :
    SSetW.IsWeakEquivalence
      (stdSimplex.isTerminalObj₀.from (nerve (CostructuredArrow (last ht hht) d))) :=
  SimplicialModel.isWeakEquivalence_nerveToPoint_of_zigzag (bottom ht hht d)
    (natTransZigzag ht hht d)

/-- **`N ℓ_D : N P(D) ⟶ N D` is a weak equivalence.** -/
theorem isWeakEquivalence_nerveMap_last :
    SSetW.IsWeakEquivalence (nerveMap (last ht hht)) :=
  CommaNerve.comma_nerve_weak_equivalence_criterion (last ht hht) fun d =>
    isWeakEquivalence_nerve_comma ht hht d

end ChainPoset

end StableAdams.ArithmeticFractureSquare
