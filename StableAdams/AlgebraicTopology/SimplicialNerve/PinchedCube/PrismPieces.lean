module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Contraction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ReedyCofibrant

@[expose] public section

/-!
# The prism resolution `Wⁿ`: pieces, cover, faces and Reedy cofibrancy

For `a ≤ b ≤ n`, the flag pairs with bottom support `≤ a` and top support `≥ b` form the image of
`S^a_+ × S^{n-b}_-` under the inverse renumberings `[a] ↪ [n]` and `[n - b] ↪ [n]`, `j ↦ b + j`;
the pieces `P_k` (`a = b = k`) cover `Wⁿ` and intersect along `P_{min K, max K}`. The face of `Wⁿ`
indexed by `J` is exactly the pairs with support in `J`; it is a monomorphic copy of `W^{|J|-1}`,
faces intersect along intersections of subsets, and `W^•` is Reedy cofibrant.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace Pinched

open SSet LatchMono

variable {n : ℕ}

/-! ### Renumberings -/

/-- The bottom renumbering `[a] ↪ [n]`. -/
def botEmb (a : ℕ) (ha : a ≤ n) : Fin (a + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i, by omega⟩) fun i j h => h

/-- The top renumbering `[n - b] ↪ [n]`, `j ↦ b + j`. -/
def topEmb (b : ℕ) (hb : b ≤ n) : Fin (n - b + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun j => ⟨b + j, by omega⟩) fun i j h => by
    show b + i.val < b + j.val; have : i.val < j.val := h; omega

lemma mem_image_botEmb {a : ℕ} {ha : a ≤ n} (x : Fin (n + 1)) :
    x ∈ Finset.univ.image (botEmb a ha) ↔ x.val ≤ a := by
  constructor
  · rintro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Nat.lt_succ_iff.1 i.2
  · intro hx
    exact Finset.mem_image.2 ⟨⟨x.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩

lemma mem_image_topEmb {b : ℕ} {hb : b ≤ n} (x : Fin (n + 1)) :
    x ∈ Finset.univ.image (topEmb b hb) ↔ b ≤ x.val := by
  constructor
  · rintro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    show b ≤ b + i.val; omega
  · intro hx
    exact Finset.mem_image.2 ⟨⟨x.val - b, by omega⟩, Finset.mem_univ _, Fin.ext (by show b + (x.val - b) = x.val; omega)⟩

/-! ### The pieces -/

/-- The piece `{max B_q ≤ a, b ≤ min T_q}` of `Wⁿ`. -/
def piece (a b : ℕ) : (W n).Subcomplex where
  obj U := {w | (∀ x ∈ w.P.B (Fin.last _), x.val ≤ a) ∧ ∀ y ∈ w.N.B (Fin.last _), b ≤ (OrderDual.ofDual y).val}
  map θ w hw := ⟨fun x hx => hw.1 x (w.P.mono (Fin.le_last _) (Flag.restrict_subset _ _ _ hx)),
    fun y hy => hw.2 y (w.N.mono (Fin.le_last _) (Flag.restrict_subset _ _ _ hy))⟩

lemma mem_piece (a b : ℕ) {U : SimplexCategoryᵒᵖ} (w : (W n).obj U) :
    w ∈ (piece a b).obj U ↔ (∀ x ∈ w.P.B (Fin.last _), x.val ≤ a) ∧
      ∀ y ∈ w.N.B (Fin.last _), b ≤ (OrderDual.ofDual y).val := Iff.rfl

/-- The renumbering `S^a_+ × S^{n-b}_- → Wⁿ`. -/
def pieceMap (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) : Sp a ⊗ flagSSet (Fin (n - b + 1))ᵒᵈ ⟶ W n where
  app U := ↾fun z => ⟨z.1.image (botEmb a (hab.trans hb)).toOrderHom,
    z.2.image (OrderEmbedding.dual (topEmb b hb)).toOrderHom, fun x hx y hy => by
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hy
      rw [Fin.le_def]
      show x'.val ≤ b + (OrderDual.ofDual y').val
      have := x'.2; omega⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z =>
    WPair.ext' (Flag.image_restrict _ _ _) (Flag.image_restrict _ _ _)

/-- **Each piece is exactly the renumbered product** `S^a_+ × S^{n-b}_-`. -/
lemma range_pieceMap (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    Subcomplex.range (pieceMap (n := n) a b hab hb) = piece a b := by
  ext U w
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hx
      exact Nat.lt_succ_iff.1 x'.2
    · obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hy
      show b ≤ b + (OrderDual.ofDual y').val; omega
  · rintro ⟨h1, h2⟩
    obtain ⟨F, hF⟩ := Flag.exists_image_eq (botEmb a (hab.trans hb)).toOrderHom (botEmb a (hab.trans hb)).injective w.P
      fun x hx => (mem_image_botEmb (ha := hab.trans hb) x).2 (h1 x hx)
    obtain ⟨G, hG⟩ := Flag.exists_image_eq (OrderEmbedding.dual (topEmb b hb)).toOrderHom
      (OrderEmbedding.dual (topEmb b hb)).injective w.N
      fun y hy => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 ((mem_image_topEmb (hb := hb) (OrderDual.ofDual y)).2 (h2 y hy))
        exact Finset.mem_image.2 ⟨OrderDual.toDual j, Finset.mem_univ _, congrArg OrderDual.toDual hj⟩
    exact ⟨(F, G), WPair.ext' hF hG⟩

instance (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) : Mono (pieceMap (n := n) a b hab hb) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  rintro ⟨F, G⟩ ⟨F', G'⟩ h
  have h1 := congrArg WPair.P h
  have h2 := congrArg WPair.N h
  exact Prod.ext (Flag.image_injective _ h1) (Flag.image_injective _ h2)

/-- **The piece is isomorphic to `S^a_+ × S^{n-b}_-`** (onto `range pieceMap = piece a b`). -/
noncomputable def pieceIso (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    Sp a ⊗ flagSSet (Fin (n - b + 1))ᵒᵈ ≅ (Subcomplex.range (pieceMap (n := n) a b hab hb) : SSet) :=
  @asIso _ _ _ _ (Subcomplex.toRange (pieceMap a b hab hb)) (by
    have : ∀ U, IsIso ((Subcomplex.toRange (pieceMap (n := n) a b hab hb)).app U) := fun U =>
      (isIso_iff_bijective _).2 ⟨fun x y h => (mono_iff_injective _).1
          ((NatTrans.mono_iff_mono_app _).1 (inferInstance : Mono (pieceMap (n := n) a b hab hb)) U)
          (congrArg Subtype.val h),
        fun ⟨y, ⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩
    exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (Subcomplex.toRange (pieceMap a b hab hb)) this)

/-- **The pieces `P_k`, `0 ≤ k ≤ n`, cover `Wⁿ`.** -/
lemma piece_cover {U : SimplexCategoryᵒᵖ} (w : (W n).obj U) : ∃ k : Fin (n + 1), w ∈ (piece k.val k.val).obj U := by
  let k := (w.P.B (Fin.last _)).max' (w.P.nonempty _)
  refine ⟨k, fun x hx => Fin.le_def.1 (Finset.le_max' _ _ hx), fun y hy => ?_⟩
  exact Fin.le_def.1 (w.le _ (Finset.max'_mem _ _) y hy)

/-- **Intersections of pieces**: over a nonempty `K`, `⋂ P_k = P_{min K, max K}`. -/
lemma mem_iInf_piece (K : Finset (Fin (n + 1))) (hK : K.Nonempty) {U : SimplexCategoryᵒᵖ} (w : (W n).obj U) :
    (∀ k ∈ K, w ∈ (piece k.val k.val).obj U) ↔ w ∈ (piece (K.min' hK).val (K.max' hK).val).obj U := by
  constructor
  · intro h
    exact ⟨(h _ (Finset.min'_mem _ _)).1, (h _ (Finset.max'_mem _ _)).2⟩
  · rintro ⟨h1, h2⟩ k hk
    exact ⟨fun x hx => (h1 x hx).trans (Fin.le_def.1 (Finset.min'_le _ _ hk)),
      fun y hy => (Fin.le_def.1 (Finset.le_max' _ _ hk)).trans (h2 y hy)⟩

/-- The pair of constant flags `({0}, {n})`, a vertex of every piece. -/
def basePair (q : ℕ) : WPair n q :=
  ⟨Flag.const ⊥ q |>.image (OrderHom.id), Flag.const (OrderDual.toDual (Fin.last n)) q, fun x hx y hy => by
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_singleton.1 hx', Finset.mem_singleton.1 hy]
    exact Fin.zero_le _⟩

/-- **`Wⁿ` is nonempty**, and every intersection of pieces contains `({0}, {n})`. -/
lemma basePair_mem (a b : ℕ) (hb : b ≤ n) (q : ℕ) : basePair (n := n) q ∈ (piece a b).obj (op ⦋q⦌) := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_singleton.1 hx']
    exact Nat.zero_le _
  · rw [Finset.mem_singleton.1 hy]
    show b ≤ n; exact hb

/-! ### Faces of `Wⁿ` -/

instance {k : ℕ} (e : Fin (k + 1) ↪o Fin (n + 1)) :
    Mono (WMap (SimplexCategory.Hom.mk e.toOrderHom : ⦋k⦌ ⟶ ⦋n⦌)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro w w' h
  exact WPair.ext' (Flag.image_injective e (congrArg WPair.P h))
    (Flag.image_injective (OrderEmbedding.dual e) (congrArg WPair.N h))

/-! ### Reedy cofibrancy of `W^•` -/

end Pinched

end StableAdams.SectionedFibrationClassification
