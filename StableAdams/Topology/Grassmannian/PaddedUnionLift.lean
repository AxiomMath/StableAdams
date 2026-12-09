module

public import StableAdams.Topology.Grassmannian.PaddedUnion
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Maps out of a padded union

For a padded union `Un pad` with ambient maps `a N` (`pad (N+1) ∘ a N = pad N`, `pad N` injective), a family of
maps `f N : X N → Y` compatible with the ambient maps descends to `lift f : Un pad → Y` with `lift f ∘ stg N = f N`
(`lift_stg`); it is continuous when every `f N` is (`continuous_lift`), and the same holds for maps out of
`Y' × Un pad` with `Y'` locally compact (`continuous_lift₂`).
-/

noncomputable section

open Set Function Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Union

variable {Z : Type} {X : ℕ → Type} [∀ N, TopologicalSpace (X N)] {pad : ∀ N, X N → Z}
  (a : ∀ N, X N → X (N + 1)) (hpa : ∀ N x, pad (N + 1) (a N x) = pad N x) (hinj : ∀ N, Injective (pad N))
  {Y : Type*} (f : ∀ N, X N → Y) (hf : ∀ N x, f (N + 1) (a N x) = f N x)

include hf in
theorem f_aIt (N : ℕ) : ∀ k x, f (N + k) (aIt a N k x) = f N x
  | 0, _ => rfl
  | k + 1, x => (hf (N + k) (aIt a N k x)).trans (f_aIt N k x)

include hpa hinj hf in
/-- Compatible maps agree on points with the same padding. -/
theorem f_eq_of_pad {N M : ℕ} {x : X N} {y : X M} (h : pad M y = pad N x) : f M y = f N x := by
  rcases le_total N M with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have : y = aIt a N k x := hinj (N + k) (h.trans (pad_aIt a hpa N k x).symm)
    rw [this, f_aIt a f hf]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    have : aIt a M k y = x := hinj (M + k) ((pad_aIt a hpa M k y).trans h)
    rw [← this, f_aIt a f hf]

/-- **The descended map.** -/
def lift (z : Un pad) : Y := f (exists_stg pad z).choose (exists_stg pad z).choose_spec.choose

include hpa hinj hf in
theorem lift_eq (z : Un pad) {N : ℕ} (x : X N) (h : stg pad N x = z) : lift f z = f N x := by
  have hc := (exists_stg pad z).choose_spec.choose_spec
  exact f_eq_of_pad a hpa hinj f hf ((congrArg Subtype.val hc).trans (congrArg Subtype.val h).symm)

include hpa hinj hf in
@[simp] theorem lift_stg (N : ℕ) (x : X N) : lift f (stg pad N x) = f N x := lift_eq a hpa hinj f hf _ x rfl

include hpa hinj in
/-- **Maps out of `Y' × Un pad`**, `Y'` locally compact. -/
theorem continuous_lift₂ {Y' W : Type*} [TopologicalSpace Y'] [LocallyCompactSpace Y'] [TopologicalSpace W]
    (g : ∀ N, Y' × X N → W) (hg : ∀ N p x, g (N + 1) (p, a N x) = g N (p, x)) (hc : ∀ N, Continuous (g N)) :
    Continuous fun q : Y' × Un pad => lift (fun N x => g N (q.1, x)) q.2 :=
  continuous_of_stg_prod pad fun N => by
    have : (fun p : Y' × X N => lift (pad := pad) (fun N x => g N (p.1, x)) (stg pad N p.2)) = g N :=
      funext fun p => lift_stg a hpa hinj (fun N x => g N (p.1, x)) (fun N x => hg N p.1 x) N p.2
    rw [this]; exact hc N

end StableAdams.ConnectiveComplexKTheory.KGeom.Union
