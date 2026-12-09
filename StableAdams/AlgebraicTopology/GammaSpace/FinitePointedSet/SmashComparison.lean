module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The encoded smash of finite pointed sets is the quotient smash

Under `FinPt.toPointed`, the encoded smash `𝐦 ∧ 𝐧 = 𝐦𝐧` (`FinPt.smashObj`, via `smashPair`) is
naturally isomorphic to the quotient smash `PointedSmash.obj` of pointed types. Consequently the
simplicial spheres used by Segal's spectrification satisfy
`Sⁿ⁺¹ ≅ Σ ∧ Sⁿ` as pointed simplicial sets with the quotient smash, so `∇(B)ₙ = B(Σ^{∧n})`.
-/

open CategoryTheory Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace FinPt

/-- Decoding an element of `𝐦𝐧` as a quotient-smash element. -/
noncomputable def decode {m n : ℕ} (k : Fin (m * n + 1)) :
    PointedSmash.obj (toPointed.{u}.obj (of m)) (toPointed.{u}.obj (of n)) :=
  if hk : k = 0 then (PointedSmash.obj _ _).point else
    PointedSmash.mk (⟨(finProdFinEquiv.symm (k.pred hk)).1.succ⟩ : ULift (Fin (m + 1)))
      (⟨(finProdFinEquiv.symm (k.pred hk)).2.succ⟩ : ULift (Fin (n + 1)))

lemma decode_smashPair {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    decode.{u} (smashPair i j) =
      PointedSmash.mk (⟨i⟩ : ULift (Fin (m + 1))) (⟨j⟩ : ULift (Fin (n + 1))) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
  · rw [smashPair_zero_left]
    simp only [decode, dite_true]
    exact (PointedSmash.mk_point_left (X := toPointed.{u}.obj (of m)) _).symm
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · rw [smashPair_zero_right]
    simp only [decode, dite_true]
    exact (PointedSmash.mk_point_right (Y := toPointed.{u}.obj (of n)) _).symm
  rw [smashPair_succ_succ]
  simp [decode, Fin.succ_ne_zero]

/-- Encoding a quotient-smash element. -/
noncomputable def encode (X Y : FinPt) :
    PointedSmash.obj (toPointed.{u}.obj X) (toPointed.{u}.obj Y) ⟶ toPointed.{u}.obj (smashObj X Y) :=
  PointedSmash.lift (fun a b => ⟨smashPair a.down b.down⟩) (fun _ => by simp; rfl)
    (fun _ => by simp; rfl)

lemma encode_mk (X Y : FinPt) (i : X.Elt) (j : Y.Elt) :
    (encode.{u} X Y).toFun (PointedSmash.mk (⟨i⟩ : ULift X.Elt) (⟨j⟩ : ULift Y.Elt)) =
      ⟨smashPair i j⟩ := rfl

lemma encode_decode (X Y : FinPt) (k : Fin (X.n * Y.n + 1)) :
    (encode.{u} X Y).toFun (decode k) = ⟨k⟩ := by
  obtain ⟨i, j, rfl⟩ := exists_smashPair (m := X.n) (n := Y.n) k
  rw [decode_smashPair]
  exact encode_mk X Y i j

/-- The comparison `toPointed (X ∧ Y) ≅ toPointed X ∧ toPointed Y`. -/
noncomputable def smashIso (X Y : FinPt) :
    toPointed.{u}.obj (smashObj X Y) ≅ PointedSmash.obj (toPointed.obj X) (toPointed.obj Y) where
  hom := ⟨fun k => decode k.down, by simp [decode]⟩
  inv := encode X Y
  hom_inv_id := Pointed.Hom.ext (funext fun k => encode_decode X Y k.down)
  inv_hom_id := PointedSmash.hom_ext fun a b => by
    change decode.{u} ((encode.{u} X Y).toFun (PointedSmash.mk a b)).down = _
    obtain ⟨i⟩ := a
    obtain ⟨j⟩ := b
    rw [encode_mk]
    exact decode_smashPair i j

lemma smashIso_hom_smashPair (X Y : FinPt) (i : X.Elt) (j : Y.Elt) :
    (smashIso.{u} X Y).hom.toFun ⟨smashPair i j⟩ =
      PointedSmash.mk (⟨i⟩ : ULift X.Elt) (⟨j⟩ : ULift Y.Elt) :=
  decode_smashPair i j

/-- Naturality of the comparison in both variables. -/
lemma smashIso_naturality {X Y X' Y' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y') :
    toPointed.{u}.map (smashHom f g) ≫ (smashIso X' Y').hom =
      (smashIso X Y).hom ≫ PointedSmash.map (toPointed.map f) (toPointed.map g) := by
  apply Pointed.Hom.ext
  funext k
  obtain ⟨k⟩ := k
  obtain ⟨i, j, rfl⟩ := exists_smashPair (m := X.n) (n := Y.n) k
  change (smashIso X' Y').hom.toFun ⟨(smashHom f g).toFun (smashPair i j)⟩ =
    (PointedSmash.map _ _).toFun ((smashIso X Y).hom.toFun ⟨smashPair i j⟩)
  rw [smashHom_smashPair, smashIso_hom_smashPair, smashIso_hom_smashPair]
  rfl

end FinPt

/-- The spheres with the quotient smash: `Sⁿ⁺¹ ≅ Σ ∧ Sⁿ` as pointed simplicial sets. -/
noncomputable def ptSphereSuccIso (n : ℕ) :
    ptSphere.{u} (n + 1) ≅ PtSSet.smash ptCircle (ptSphere n) :=
  NatIso.ofComponents (fun K => FinPt.smashIso (circle.obj K) ((sphere n).obj K)) fun θ =>
    FinPt.smashIso_naturality (circle.map θ) ((sphere n).map θ)

/-- `S⁰` is the unit `𝟏 = {*, 1}` in every degree. -/
lemma ptSphere_zero_obj (K : SimplexCategoryᵒᵖ) :
    (ptSphere.{u} 0).obj K = FinPt.toPointed.obj (FinPt.of 1) := rfl

end StableAdams.GammaSpaceHomotopyTheory
