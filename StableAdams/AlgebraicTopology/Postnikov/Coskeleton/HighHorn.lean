module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Maps bijective in low degrees, and the small object argument for high horns

* `bijAt d`: the maps of simplicial sets bijective in degree `d`. It is stable under retracts,
  cobase change, coproducts and `ℕ`-indexed transfinite compositions (evaluation at `⦋d⦌`
  preserves colimits, and bijections of types are stable under all of them);
* `JHi N`: the horn inclusions `Λ[n, i] ⟶ Δ[n]` with `n ≥ N + 2`. Each of them is bijective in every
  degree `≤ N` (`hornHi_bijAt`), so every map in `(JHi N).rlp.llp` is bijective in degrees `≤ N`
  (`llp_rlp_JHi_le_bijAt`);
* `JHi N ≤ J`, so `(JHi N).rlp.llp` consists of anodyne extensions; `JHi N` permits the small object
  argument.
-/

universe u

open CategoryTheory Limits MorphismProperty Opposite Simplicial SSet SmallObject

namespace StableAdams.EtaleHomotopyType

namespace RealConn

/-- **Maps bijective in degree `d`.** -/
def bijAt (d : ℕ) : MorphismProperty SSet.{u} :=
  (isomorphisms (Type u)).inverseImage ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋d⦌))

lemma bijAt_iff (d : ℕ) {X Y : SSet.{u}} (f : X ⟶ Y) :
    bijAt d f ↔ Function.Bijective (f.app (op ⦋d⦌)) := by
  change IsIso (f.app (op ⦋d⦌)) ↔ _
  exact isIso_iff_bijective _

instance (d : ℕ) : (bijAt.{u} d).IsStableUnderRetracts where
  of_retract hfg hg := (isomorphisms _).of_retract (hfg.map ((evaluation _ _).obj _)) hg

instance (d : ℕ) : (bijAt.{u} d).IsStableUnderCobaseChange where
  of_isPushout sq hr := (isomorphisms _).of_isPushout (sq.map ((evaluation _ _).obj _)) hr

instance (d : ℕ) (K' : Type u) : (bijAt.{u} d).IsStableUnderCoproductsOfShape K' where
  condition X₁ X₂ _ _ hc₁ hc₂ f hf φ hφ :=
    MorphismProperty.colimitsOfShape_le (W := isomorphisms (Type u)) _
      (colimitsOfShape.mk' (X₁ ⋙ (evaluation _ _).obj (op ⦋d⦌))
        (X₂ ⋙ (evaluation _ _).obj (op ⦋d⦌))
      _ _ (isColimitOfPreserves _ hc₁) (isColimitOfPreserves _ hc₂) (Functor.whiskerRight f _)
      (fun k ↦ hf k) (φ.app (op ⦋d⦌)) (fun k ↦ congr_app (hφ k) (op ⦋d⦌)))

instance (d : ℕ) : IsStableUnderCoproducts.{u} (bijAt.{u} d) where

instance (d : ℕ) : (bijAt.{u} d).IsStableUnderTransfiniteCompositionOfShape ℕ where
  le := by
    rintro X Y f ⟨hf⟩
    have : bijAt.{u} d ≤ (isomorphisms (Type u)).inverseImage
        ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋d⦌)) := le_rfl
    exact (isomorphisms _).transfiniteCompositionsOfShape_le ℕ _ ⟨(hf.ofLE this).map⟩

/-- **The horn inclusions of dimension `≥ N + 2`.** -/
def JHi (N : ℕ) : MorphismProperty SSet.{u} :=
  ⨆ (m : ℕ), .ofHoms (fun (i : Fin (m + N + 3)) ↦ Λ[m + N + 2, i].ι)

lemma JHi_le_J (N : ℕ) : JHi.{u} N ≤ modelCategoryQuillen.J.{u} := by
  intro X Y f hf
  simp only [JHi, iSup_iff] at hf
  obtain ⟨m, ⟨i⟩⟩ := hf
  exact modelCategoryQuillen.horn_ι_mem_J (m + N + 2) i

/-- **A horn of dimension `≥ N + 2` contains every simplex of degree `≤ N`.** -/
lemma hornHi_bijAt {N m d : ℕ} (hd : d ≤ N) (i : Fin (m + N + 3)) :
    bijAt.{u} d (Λ[m + N + 2, i].ι) := by
  rw [bijAt_iff]
  refine ⟨fun a b h => Subtype.ext h, fun s => ⟨⟨s, ?_⟩, rfl⟩⟩
  rw [mem_horn_iff]
  intro hU
  have hs : Function.Surjective (Fin.cons i (stdSimplex.asOrderHom s) :
      Fin (d + 2) → Fin (m + N + 3)) := by
    intro j
    have hj : j ∈ Set.range (stdSimplex.asOrderHom s) ∪ {i} := by rw [hU]; trivial
    rcases hj with ⟨k, hk⟩ | hj
    · exact ⟨k.succ, by simpa using hk⟩
    · exact ⟨0, by simpa using hj.symm⟩
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at this
  omega

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

instance (N m : ℕ) : MorphismProperty.IsSmall.{u}
    (MorphismProperty.ofHoms.{u} (fun (i : Fin (m + N + 3)) ↦ Λ[m + N + 2, i].ι)) :=
  isSmall_ofHoms ..

instance (N : ℕ) : MorphismProperty.IsSmall.{u} (JHi.{u} N) := isSmall_iSup ..

instance (N : ℕ) : IsCardinalForSmallObjectArgument (JHi.{u} N) Cardinal.aleph0.{u} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{u} A := by
      simp only [JHi, iSup_iff] at hi
      obtain ⟨n, ⟨i⟩⟩ := hi
      infer_instance
    infer_instance

instance (N : ℕ) : HasSmallObjectArgument.{u} (JHi.{u} N) :=
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- **`(JHi N).rlp.llp` is bijective in every degree `≤ N`.** -/
lemma llp_rlp_JHi_le_bijAt {N d : ℕ} (hd : d ≤ N) : (JHi.{u} N).rlp.llp ≤ bijAt.{u} d := by
  rw [SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument_aleph0]
  refine (retracts_monotone ?_).trans (retracts_le _)
  refine (transfiniteCompositionsOfShape_monotone ℕ
    ((pushouts_monotone (coproducts_le_iff.2 ?_)).trans
      (MorphismProperty.pushouts_le (P := bijAt d)))).trans
    (transfiniteCompositionsOfShape_le _ ℕ)
  intro X Y f hf
  simp only [JHi, iSup_iff] at hf
  obtain ⟨m, ⟨i⟩⟩ := hf
  exact hornHi_bijAt hd i

/-- **`(JHi N).rlp.llp` consists of anodyne extensions.** -/
lemma llp_rlp_JHi_le_anodyne (N : ℕ) : (JHi.{u} N).rlp.llp ≤ anodyneExtensions.{u} := by
  rw [anodyneExtensions_eq_llp_rlp]
  exact antitone_llp (antitone_rlp (JHi_le_J N))

end RealConn

end StableAdams.EtaleHomotopyType
