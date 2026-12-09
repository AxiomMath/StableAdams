module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Faces and degeneracies of Čech nerves of separated étale maps

For an arrow `F : U ⟶ X` of schemes, the face `Č(δ_j) : Č_{m+1} ⟶ Č_m` of the Čech nerve
(forgetting the `j`-th factor) is a base change of `F` along `Č_m ⟶ X` (`isPullback_face`).
Hence if `F` is étale, resp. separated, so are the faces. A degeneracy `Č(σ_i)` is a section of
the face `Č(δ_i)`; consequently, for `F` étale and separated, every degeneracy is an open and
closed immersion (`isOpenImmersion_degen`, `isClosedImmersion_degen`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace CechFace

variable (F : Arrow Scheme.{u})

/-- The `k`-th projection of the `m`-th Čech term. -/
abbrev π (m : ℕ) (k : Fin (m + 1)) : F.cechNerve.obj (op ⦋m⦌) ⟶ F.left :=
  WidePullback.π (fun _ : Fin (m + 1) => F.hom) k

/-- The structure map of the `m`-th Čech term. -/
abbrev base (m : ℕ) : F.cechNerve.obj (op ⦋m⦌) ⟶ F.right :=
  WidePullback.base (fun _ : Fin (m + 1) => F.hom)

lemma π_hom (m : ℕ) (k : Fin (m + 1)) : π F m k ≫ F.hom = base F m :=
  WidePullback.π_arrow _ k

lemma hom_ext' {m : ℕ} {T : Scheme.{u}} (a b : T ⟶ F.cechNerve.obj (op ⦋m⦌))
    (h : ∀ k, a ≫ π F m k = b ≫ π F m k) : a = b := by
  apply WidePullback.hom_ext
  · exact h
  · change a ≫ base F m = b ≫ base F m
    rw [← π_hom F m 0, ← Category.assoc, ← Category.assoc, h 0]

lemma map_π {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (m + 1)) :
    F.cechNerve.map α.op ≫ π F m k = π F n (α.toOrderHom k) :=
  WidePullback.lift_π _ _ _ _ _

lemma map_base {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) :
    F.cechNerve.map α.op ≫ base F m = base F n :=
  WidePullback.lift_base _ _ _ _

/-- The face `Č(δ_j)`. -/
abbrev face (m : ℕ) (j : Fin (m + 2)) :
    F.cechNerve.obj (op ⦋m + 1⦌) ⟶ F.cechNerve.obj (op ⦋m⦌) :=
  F.cechNerve.map (SimplexCategory.δ j).op

lemma face_π (m : ℕ) (j : Fin (m + 2)) (k : Fin (m + 1)) :
    face F m j ≫ π F m k = π F (m + 1) (j.succAbove k) :=
  map_π F _ k

/-- The lift into `Č_{m+1}` inserting a factor at position `j`. -/
def insertLift (m : ℕ) (j : Fin (m + 2)) {T : Scheme.{u}} (a : T ⟶ F.cechNerve.obj (op ⦋m⦌))
    (b : T ⟶ F.left) (h : a ≫ base F m = b ≫ F.hom) : T ⟶ F.cechNerve.obj (op ⦋m + 1⦌) :=
  WidePullback.lift (a ≫ base F m) (Fin.insertNth j b fun k => a ≫ π F m k) (fun k => by
    refine Fin.succAboveCases j ?_ (fun k => ?_) k
    · rw [Fin.insertNth_apply_same, ← h]
    · rw [Fin.insertNth_apply_succAbove, Category.assoc, π_hom])

lemma insertLift_π_same (m : ℕ) (j : Fin (m + 2)) {T : Scheme.{u}}
    (a : T ⟶ F.cechNerve.obj (op ⦋m⦌)) (b : T ⟶ F.left) (h : a ≫ base F m = b ≫ F.hom) :
    insertLift F m j a b h ≫ π F (m + 1) j = b := by
  rw [insertLift, WidePullback.lift_π, Fin.insertNth_apply_same]

lemma insertLift_π_succAbove (m : ℕ) (j : Fin (m + 2)) {T : Scheme.{u}}
    (a : T ⟶ F.cechNerve.obj (op ⦋m⦌)) (b : T ⟶ F.left) (h : a ≫ base F m = b ≫ F.hom)
    (k : Fin (m + 1)) :
    insertLift F m j a b h ≫ π F (m + 1) (j.succAbove k) = a ≫ π F m k := by
  rw [insertLift, WidePullback.lift_π, Fin.insertNth_apply_succAbove]

/-- **Faces of a Čech nerve are base changes of `F`.** -/
theorem isPullback_face (m : ℕ) (j : Fin (m + 2)) :
    IsPullback (π F (m + 1) j) (face F m j) F.hom (base F m) := by
  refine IsPullback.of_isLimit' ⟨?_⟩ (PullbackCone.IsLimit.mk _
    (fun s => insertLift F m j s.snd s.fst s.condition.symm) (fun s => ?_) (fun s => ?_)
    (fun s l h₁ h₂ => ?_))
  · rw [π_hom, map_base]
  · exact insertLift_π_same F m j _ _ _
  · refine hom_ext' F _ _ fun k => ?_
    rw [Category.assoc, face_π, insertLift_π_succAbove]
  · refine hom_ext' F _ _ fun k => ?_
    refine Fin.succAboveCases j ?_ (fun k => ?_) k
    · rw [insertLift_π_same]
      exact h₁
    · rw [insertLift_π_succAbove, ← h₂, Category.assoc, face_π]

instance etale_face [Etale F.hom] (m : ℕ) (j : Fin (m + 2)) : Etale (face F m j) :=
  MorphismProperty.of_isPullback (P := @Etale) (isPullback_face F m j) inferInstance

instance isSeparated_face [IsSeparated F.hom] (m : ℕ) (j : Fin (m + 2)) :
    IsSeparated (face F m j) :=
  MorphismProperty.of_isPullback (P := @IsSeparated) (isPullback_face F m j) inferInstance

/-- The degeneracy `Č(σ_i)`. -/
abbrev degen (m : ℕ) (i : Fin (m + 1)) :
    F.cechNerve.obj (op ⦋m⦌) ⟶ F.cechNerve.obj (op ⦋m + 1⦌) :=
  F.cechNerve.map (SimplexCategory.σ i).op

lemma degen_face (m : ℕ) (i : Fin (m + 1)) : degen F m i ≫ face F m i.castSucc = 𝟙 _ := by
  rw [← CategoryTheory.Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id,
    CategoryTheory.Functor.map_id]

instance mono_degen (m : ℕ) (i : Fin (m + 1)) : Mono (degen F m i) :=
  mono_of_mono_fac (degen_face F m i)

instance etale_degen [Etale F.hom] (m : ℕ) (i : Fin (m + 1)) : Etale (degen F m i) := by
  have : Etale (degen F m i ≫ face F m i.castSucc) := by rw [degen_face]; infer_instance
  exact Etale.of_comp (degen F m i) (face F m i.castSucc)

/-- **Degeneracies of the Čech nerve of an étale map are open immersions.** -/
instance isOpenImmersion_degen [Etale F.hom] (m : ℕ) (i : Fin (m + 1)) :
    IsOpenImmersion (degen F m i) :=
  IsOpenImmersion.of_flat_of_mono _

/-- **Degeneracies of the Čech nerve of a separated map are closed immersions.** -/
instance isClosedImmersion_degen [IsSeparated F.hom] (m : ℕ) (i : Fin (m + 1)) :
    IsClosedImmersion (degen F m i) := by
  have : IsClosedImmersion (degen F m i ≫ face F m i.castSucc) := by
    rw [degen_face]; infer_instance
  exact IsClosedImmersion.of_comp (degen F m i) (face F m i.castSucc)

end CechFace

end StableAdams.EtaleHomotopyType
