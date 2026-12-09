module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.ProperIntervalMap
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Inner horns in the coherent nerve: the cubical description

For a compatible inner horn `Λ^k[m] → N_hc C` (`0 < k < m`): every filler has the same objects and the
same proper interval maps (those computed in the included faces), and its remaining map `f_{0m}`
restricts on the cubical horn `H_k` to the prescribed map; conversely every extension of the
prescribed map is the `f_{0m}` of a filler.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))
  (σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O) (hσ : (horn.{max u v} (n + 2) k).ι ≫ σ = h)

/-- The coherent simplex of a candidate filler. -/
noncomputable def Fs : EnrichedFunctor SSet.{v} (T.{v} (n + 2)) O := SSet.yonedaEquiv σ

include hσ in
/-- The simplices of a filler in the horn are the horn's simplices. -/
lemma filler_restrict {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ : Adm k φ) :
    (hcNerve O).map φ.op (Fs σ) = Fφ h φ hφ := by
  unfold Fs
  rw [SSet.yonedaEquiv_naturality, ← hσ_ι.{max u v} φ hφ, Category.assoc, hσ]
  rfl

lemma rxG_dir_full {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hm : StrictMono φ.toOrderHom) (a' b' : Fin (q + 1)) (hab : a' ≤ b')
    (hfull : ∀ s : Fin (n + 3), φ.toOrderHom a' < s → s < φ.toOrderHom b' → ∃ s'', φ.toOrderHom s'' = s) :
    rxG φ hm (φ.toOrderHom a') (φ.toOrderHom b') a' b' rfl rfl ≫ dir φ.toOrderHom.uliftMap ⟨ULift.up.{v} a'⟩ ⟨ULift.up b'⟩ hab =
      𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change cv _ = cv x
  funext s
  obtain ⟨s'', hs''⟩ := hfull s.1.down s.2.1 s.2.2
  have h1 : a' < s'' := hm.lt_iff_lt.1 (by rw [hs'']; exact s.2.1)
  have h2 : s'' < b' := hm.lt_iff_lt.1 (by rw [hs'']; exact s.2.2)
  refine (dir_val_of_injective φ.toOrderHom.uliftMap (fun x y e => ULift.ext (hm.injective (congrArg ULift.down e)))
    ⟨ULift.up a'⟩ ⟨ULift.up b'⟩ hab ((rxG φ hm (φ.toOrderHom a') (φ.toOrderHom b') a' b' rfl rfl).app U x)
    ⟨ULift.up s'', h1, h2⟩ s (by change ULift.up (φ.toOrderHom s'') = s.1; rw [hs''])).trans ?_
  change cv x _ = cv x s
  congr 1
  exact Subtype.ext (by change ULift.up (φ.toOrderHom s'') = s.1; rw [hs''])

end Horn

section Description

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

lemma not_proper_zero_top : ¬ Proper (0 : Fin (n + 3)) (Fin.last (n + 2)) := fun hp => hp ⟨rfl, rfl⟩

end Description

end CoherentHorn

end StableAdams.SectionedFibrationClassification
