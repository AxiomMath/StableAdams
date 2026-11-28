module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.SeparatedRefinement
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Refinement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The separated refinement lifts geometric points relatively

For `K` with étale `K₀ ⟶ X` and étale surjective matching maps, the refinement
`refinementMap K : Ksep K ⟶ K` (`exists_separated_refinement`) has the *relative lifting
property for geometric points* over a separably closed field `Ω`: a geometric point `a` of
`M_{n+1}(Ksep K)` and a geometric point `y` of `K_{n+1}` with the same image in `M_{n+1} K` come
from a geometric point of `(Ksep K)_{n+1}` (`SeparatedRefine.lift_rel`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep StableAdams.EtaleHomotopyType.RigidToHypercover

namespace StableAdams.EtaleHomotopyType

namespace SeparatedRefine

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} {K : SimplicialObject (Over X)}

/-- The relative lifting property of `ψ : V'' ⟶ K|_{≤ n+1}` in degree `n + 1`. -/
def QL {n : ℕ} (V'' : SimplicialObject.Truncated (Over X) (n + 1))
    (ψ : V'' ⟶ (SimplicialObject.truncation (n + 1)).obj K) : Prop :=
  ∀ (a : Spec (.of Ω) ⟶
      ((coskV ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).obj V'')).obj
        (op ⦋n + 1⦌)).left) (y : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left),
    a ≫ ((coskMap ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map ψ)).app
      (op ⦋n + 1⦌)).left = y ≫ matchingHom K n →
    ∃ z : Spec (.of Ω) ⟶ (V''.obj (op ⟨⦋n + 1⦌, le_rfl⟩)).left,
      z ≫ tMatchHom V'' n le_rfl = a ∧ z ≫ (ψ.app (op ⟨⦋n + 1⦌, le_rfl⟩)).left = y

lemma QL_transport {n : ℕ} {V'' V''' : SimplicialObject.Truncated (Over X) (n + 1)} (p : V'' = V''')
    (ψ : V'' ⟶ (SimplicialObject.truncation (n + 1)).obj K) (h : QL (Ω := Ω) V'' ψ) :
    QL (Ω := Ω) V''' (eqToHom p.symm ≫ ψ) := by
  subst p
  simpa using h

variable {n : ℕ} {V : SimplicialObject.Truncated (Over X) n} (S : SepStage n V)
  (φ : V ⟶ (SimplicialObject.truncation n).obj K) [Etale (matchingHom K n)]
  [Surjective (matchingHom K n)] [IsSepClosed Ω]

lemma QL_Z : QL (Ω := Ω) (Z S φ) (φnext S φ) := by
  intro a y h
  have hb : ((coskMap ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map
      (φnext S φ))).app (op ⦋n + 1⦌)).left =
      eqToHom (congrArg (fun U => ((coskV U).obj (op ⦋n + 1⦌)).left) (data S φ).trunc_extend) ≫
        Mφ φ := by
    erw [trunc_φnext, RigidRefine.coskMap_eqToHom_comp]
    rfl
  rw [hb] at h
  set a' := a ≫ eqToHom (congrArg (fun U => ((coskV U).obj (op ⦋n + 1⦌)).left)
    (data S φ).trunc_extend) with ha'
  have h' : a' ≫ Mφ φ = y ≫ matchingHom K n := (Category.assoc _ _ _).trans h
  let p : Spec (.of Ω) ⟶ P φ := pullback.lift a' y h'
  have := etale_qP φ
  have := surjective_qP φ
  obtain ⟨z', hz'⟩ := exists_lift_of_etale (qP φ) p
    ((qP φ).surjective (p (Classical.arbitrary _))).choose
    ((qP φ).surjective _).choose_spec
  refine ⟨z' ≫ eqToHom (topLeft S φ).symm, ?_, ?_⟩
  · rw [tMatchHom_Z_eq, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Category.assoc, ← Category.assoc, hz', pullback.lift_fst, ha', Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  · have ht : (φnext S φ).app (op ⟨⦋n + 1⦌, le_rfl⟩) =
        eqToHom (data S φ).extend_obj_top ≫ psi φ :=
      (data S φ).extendHom_app_top (W := (SimplicialObject.truncation (n + 1)).obj K) φ (psi φ)
        (fun hb β => psi_face S φ hb β) (fun hb e he => psi_degen S φ hb e he)
    rw [ht]
    change (z' ≫ eqToHom (topLeft S φ).symm) ≫ (eqToHom (data S φ).extend_obj_top ≫ psi φ).left = y
    erw [Over.comp_left, Over.eqToHom_left]
    change (z' ≫ eqToHom (topLeft S φ).symm) ≫ eqToHom (topLeft S φ) ≫ qP φ ≫ pullback.snd _ _ = y
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc, hz',
      pullback.lift_snd]

end SeparatedRefine

namespace SeparatedRefine

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} (K : SimplicialObject (Over X))
  [∀ n, Etale (matchingHom K n)] [Etale (K.obj (op ⦋0⦌)).hom]

lemma refinementMap_trunc (n : ℕ) :
    (SimplicialObject.truncation n).map (refinementMap K) = kφ K n :=
  truncation_map_towerHom (fun n => kφ K n) (kφ_coherent K) n

lemma QL_Ksep [IsSepClosed Ω] [∀ n, Surjective (matchingHom K n)] (n : ℕ) :
    QL (Ω := Ω) ((SimplicialObject.truncation (n + 1)).obj (Ksep K)) (kφ K (n + 1)) :=
  QL_transport (kpK K (n + 1)) _ (QL_Z (kseq K n).S (kseq K n).φ)

/-- **Relative lifting of geometric points along the separated refinement.** -/
theorem lift_rel [IsSepClosed Ω] [∀ n, Surjective (matchingHom K n)] (n : ℕ)
    (a : Spec (.of Ω) ⟶ matchingObj (Ksep K) n) (y : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left)
    (h : a ≫ (((SimplicialObject.cosk n).map (refinementMap K)).app (op ⦋n + 1⦌)).left =
      y ≫ matchingHom K n) :
    ∃ z : Spec (.of Ω) ⟶ ((Ksep K).obj (op ⦋n + 1⦌)).left,
      z ≫ matchingHom (Ksep K) n = a ∧ z ≫ ((refinementMap K).app (op ⦋n + 1⦌)).left = y := by
  have hc : (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (kφ K (n + 1)) =
      (SimplicialObject.truncation n).map (refinementMap K) := by
    rw [kφ_coherent, refinementMap_trunc]
  have hQ := QL_Ksep (Ω := Ω) K n a y (by
    rw [hc]
    exact h)
  rw [matchingHom_eq] at hQ
  exact hQ

end SeparatedRefine

end StableAdams.EtaleHomotopyType
