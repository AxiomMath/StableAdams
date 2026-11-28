module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.OneStepExtension

@[expose] public section

/-!
# Extending a map of truncations by one degree

Let `S T` be simplicial objects of a category `C`, `φ : tr_k S ⟶ tr_k T` and
`ψ : S_{k+1} ⟶ T_{k+1}`. If `ψ` is compatible with all faces, i.e. with `S(i)`, `T(i)` for monos
`i : [b] ↪ [k+1]` (`b ≤ k`), and with all degeneracies, i.e. with `S(e)`, `T(e)` for epis
`e : [k+1] ↠ [b]`, then `φ` and `ψ` assemble to a map `tr_{k+1} S ⟶ tr_{k+1} T`
(`TruncExtend.extend`), restricting to `φ` and with top component `ψ`. Naturality for an
arbitrary operator reduces to these two cases through its epi–mono factorization.
-/

noncomputable section

universe v u

open CategoryTheory Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace TruncExtend

variable {C : Type u} [Category.{v} C] {S T : SimplicialObject C} {k : ℕ}
  (φ : (SimplicialObject.truncation k).obj S ⟶ (SimplicialObject.truncation k).obj T)
  (ψ : S.obj (op ⦋k + 1⦌) ⟶ T.obj (op ⦋k + 1⦌))

/-- The low components of `φ`. -/
abbrev φl {a : ℕ} (ha : a ≤ k) : S.obj (op ⦋a⦌) ⟶ T.obj (op ⦋a⦌) := φ.app (op ⟨⦋a⦌, ha⟩)

lemma φl_nat {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (g : ⦋b⦌ ⟶ ⦋a⦌) :
    S.map g.op ≫ φl φ hb = φl φ ha ≫ T.map g.op :=
  φ.naturality (Quiver.Hom.op (ObjectProperty.homMk (X := (⟨⦋b⦌, hb⟩ :
    SimplexCategory.Truncated k)) (Y := ⟨⦋a⦌, ha⟩) g))

variable (hface : ∀ (b : ℕ) (hb : b ≤ k) (i : ⦋b⦌ ⟶ ⦋k + 1⦌) [Mono i],
    ψ ≫ T.map i.op = S.map i.op ≫ φl φ hb)
  (hdeg : ∀ (b : ℕ) (hb : b ≤ k) (e : ⦋k + 1⦌ ⟶ ⦋b⦌) [Epi e],
    S.map e.op ≫ ψ = φl φ hb ≫ T.map e.op)

include hface in
lemma face_all {b : ℕ} (hb : b ≤ k) (g : ⦋b⦌ ⟶ ⦋k + 1⦌) :
    ψ ≫ T.map g.op = S.map g.op ≫ φl φ hb := by
  have hc : (Limits.image g).len ≤ k :=
    (SimplexCategory.len_le_of_epi (Limits.factorThruImage g)).trans hb
  rw [← Limits.image.fac g, op_comp, T.map_comp, S.map_comp, ← Category.assoc,
    hface _ hc (Limits.image.ι g)]
  simp only [Category.assoc]
  rw [φl_nat φ hc hb]

include hdeg in
lemma deg_all {b : ℕ} (hb : b ≤ k) (g : ⦋k + 1⦌ ⟶ ⦋b⦌) :
    S.map g.op ≫ ψ = φl φ hb ≫ T.map g.op := by
  have hc : (Limits.image g).len ≤ k :=
    (SimplexCategory.len_le_of_mono (Limits.image.ι g)).trans hb
  rw [← Limits.image.fac g, op_comp, T.map_comp, S.map_comp, Category.assoc,
    hdeg _ hc (Limits.factorThruImage g), ← Category.assoc, φl_nat φ hb hc, Category.assoc]

include hface hdeg in
lemma endo (g : ⦋k + 1⦌ ⟶ ⦋k + 1⦌) : S.map g.op ≫ ψ = ψ ≫ T.map g.op := by
  by_cases hg : (Limits.image g).len ≤ k
  · rw [← Limits.image.fac g, op_comp, T.map_comp, S.map_comp, Category.assoc,
      hdeg _ hg (Limits.factorThruImage g), ← Category.assoc,
      ← hface _ hg (Limits.image.ι g), Category.assoc]
  · rw [OneStep.Data.eq_id_of_not_low g hg, op_id, S.map_id, T.map_id, Category.id_comp,
      Category.comp_id]

/-- The components of the extension. -/
def app (a : ℕ) (ha : a ≤ k + 1) : S.obj (op ⦋a⦌) ⟶ T.obj (op ⦋a⦌) :=
  if h : a ≤ k then φl φ h else
    (show a = k + 1 by omega) ▸ ψ

lemma app_low {a : ℕ} (ha : a ≤ k) : app φ ψ a (by omega) = φl φ ha := dite_eq_left ha

lemma app_top : app φ ψ (k + 1) le_rfl = ψ := dite_eq_right (by omega)

include hface hdeg in
lemma app_nat {a b : ℕ} (ha : a ≤ k + 1) (hb : b ≤ k + 1) (g : ⦋b⦌ ⟶ ⦋a⦌) :
    S.map g.op ≫ app φ ψ b hb = app φ ψ a ha ≫ T.map g.op := by
  rcases Nat.lt_or_ge k a with ha' | ha' <;> rcases Nat.lt_or_ge k b with hb' | hb'
  · obtain rfl : a = k + 1 := by omega
    obtain rfl : b = k + 1 := by omega
    rw [app_top]
    exact endo φ ψ hface hdeg g
  · obtain rfl : a = k + 1 := by omega
    rw [app_top, app_low φ ψ hb']
    exact (face_all φ ψ hface hb' g).symm
  · obtain rfl : b = k + 1 := by omega
    rw [app_top, app_low φ ψ ha']
    exact deg_all φ ψ hdeg ha' g
  · rw [app_low φ ψ ha', app_low φ ψ hb']
    exact φl_nat φ ha' hb' g

/-- **The extension** `tr_{k+1} S ⟶ tr_{k+1} T`. -/
def extend : (SimplicialObject.truncation (k + 1)).obj S ⟶ (SimplicialObject.truncation (k + 1)).obj T where
  app x := app φ ψ x.unop.obj.len x.unop.property
  naturality {x y} f := app_nat φ ψ hface hdeg _ _ f.unop.hom

end TruncExtend

end StableAdams.EtaleHomotopyType
