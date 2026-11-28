module

public import Mathlib.Algebra.Group.End
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.LatchingMono
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.SimplexCategory
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ReedyCofibrant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fixed pinched and prism resolutions in an arbitrary universe

The fixed models `S₊ = SPlus`, `W = WF` of the conventions live in `SSet.{0}`; here they are lifted
to `SSet.{u}` along `SSet.uliftFunctor` (`SPlusU = SPlus ⋙ UL`, `WFU = WF ⋙ UL`), with
`ψ : Sⁿ₊ → Δ[n]` and `ρ : Wⁿ → Sⁿ₊` (`psiL`, `rhoL`). They are Reedy cofibrant: their latching
maps are monomorphisms (`SPlusU_latchMap_mono`, `WFU_latchMap_mono`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification.Univ

universe u

/-! ### Monomorphic latching maps in `SSet.{u}` -/

namespace LatchMonoU

open SSet

local notation "R" => SimplexReedy.reedy

/-- **Monomorphic latching maps** in `SSet.{u}`. -/
theorem latchMap_mono (G : SimplexCategory ⥤ SSet.{u}) (n : ℕ)
    (hinj : ∀ (a : LatchMono.LObj n) (U : SimplexCategoryᵒᵖ), Function.Injective ((G.map a.hom).app U))
    (hcommon : ∀ (a b : LatchMono.LObj n) (U : SimplexCategoryᵒᵖ) (x : (G.obj a.src).obj U)
      (y : (G.obj b.src).obj U),
      (G.map a.hom).app U x = (G.map b.hom).app U y →
        ∃ (c : LatchMono.LObj n) (f : Reedy.LatchHom c a) (g : Reedy.LatchHom c b) (z w : (G.obj c.src).obj U),
          (G.map f.hom).app U z = x ∧ (G.map g.hom).app U w = y) :
    Mono (Reedy.latchMap R G ⦋n⦌) := by
  let D := Reedy.latchDiag R (le_rfl : SimplexReedy.reedy.deg ⦋n⦌ ≤ SimplexReedy.reedy.deg ⦋n⦌) ⋙
    Reedy.restr R G (SimplexReedy.reedy.deg ⦋n⦌)
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  have hsurj : ∀ p : (colimit D).obj U, ∃ (a : LatchMono.LObj n) (x : (G.obj a.src).obj U),
      (colimit.ι D a).app U x = p := by
    intro p
    obtain ⟨a, x, hx⟩ := Types.jointly_surjective' ((colimitObjIsoColimitCompEvaluation D U).hom p)
    refine ⟨a, x, ?_⟩
    have := congrArg (colimitObjIsoColimitCompEvaluation D U).inv hx
    rw [Iso.hom_inv_id_apply] at this
    rw [← this, ← colimitObjIsoColimitCompEvaluation_ι_inv D a U]
    rfl
  have hι : ∀ (a : LatchMono.LObj n) (x : (G.obj a.src).obj U),
      (Reedy.latchMap R G ⦋n⦌).app U ((colimit.ι D a).app U x) = (G.map a.hom).app U x := fun a x =>
    congrArg (fun F => F.app U x) (Reedy.latchι_latchMap R G ⦋n⦌ a)
  have hw : ∀ (a c : LatchMono.LObj n) (f : Reedy.LatchHom c a) (z : (G.obj c.src).obj U),
      (colimit.ι D a).app U ((G.map f.hom).app U z) = (colimit.ι D c).app U z := fun a c f z =>
    congrArg (fun F => F.app U z) (colimit.w D (f : c ⟶ a))
  intro p q hpq
  obtain ⟨a, x, rfl⟩ := hsurj p
  obtain ⟨b, y, rfl⟩ := hsurj q
  rw [hι, hι] at hpq
  obtain ⟨c, f, g, z, w, rfl, rfl⟩ := hcommon a b U x y hpq
  have hzw : z = w := by
    apply hinj c U
    have e1 : (G.map c.hom).app U z = (G.map a.hom).app U ((G.map f.hom).app U z) := by
      rw [← f.w, Functor.map_comp]; rfl
    have e2 : (G.map c.hom).app U w = (G.map b.hom).app U ((G.map g.hom).app U w) := by
      rw [← g.w, Functor.map_comp]; rfl
    rw [e1, e2, hpq]
  subst hzw
  rw [hw, hw]

end LatchMonoU

namespace PinchedU

open SSet Pinched LatchMono

/-! ### The lifted models -/

/-- The universe lift `SSet.{0} ⥤ SSet.{u}`. -/
abbrev UL : SSet.{0} ⥤ SSet.{u} := SSet.uliftFunctor.{u, 0}

/-- **The positive normal flag model** `n ↦ Sⁿ₊`, lifted to `SSet.{u}`. -/
def SPlusU : SimplexCategory ⥤ SSet.{u} := SPlus ⋙ UL.{u}

/-- **The prism resolution** `n ↦ Wⁿ`, lifted to `SSet.{u}`. -/
def WFU : SimplexCategory ⥤ SSet.{u} := WF ⋙ UL.{u}

/-- `Sⁿ₊` in `SSet.{u}`. -/
abbrev SpL (n : ℕ) : SSet.{u} := UL.{u}.obj (Sp n)

/-- `Wⁿ` in `SSet.{u}`. -/
abbrev WL (n : ℕ) : SSet.{u} := UL.{u}.obj (W n)

lemma SPlusU_obj (n : ℕ) : SPlusU.{u}.obj ⦋n⦌ = SpL.{u} n := rfl

lemma WFU_obj (n : ℕ) : WFU.{u}.obj ⦋n⦌ = WL.{u} n := rfl

/-- **`ψ : Sⁿ₊ → Δ[n]`** in `SSet.{u}`, `B ↦ (max B_t)_t`. -/
def psiL (n : ℕ) : SpL.{u} n ⟶ Δ[n] where
  app U := ↾fun F => stdSimplex.objEquiv.symm (psiHom (n := n) (q := U.unop.len) F.down)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun F => by
    apply stdSimplex.objEquiv.injective
    change psiHom (F.down.restrict θ.unop.toOrderHom) = θ.unop ≫ psiHom F.down
    ext t : 3
    exact Flag.max'_restrict _ F.down t

/-- **`ψ` is cosimplicial.** -/
lemma psiL_natural {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : SPlusU.{u}.map α ≫ psiL m = psiL n ≫ SSet.stdSimplex.map α := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun F => ?_)
  apply stdSimplex.objEquiv.injective
  change psiHom (F.down.image α.toOrderHom) = psiHom F.down ≫ α
  ext t : 3
  exact Finset.max'_image α.toOrderHom.monotone (F.down.B t) ((F.down.image α.toOrderHom).nonempty t)

/-- **`ρ : Wⁿ → Sⁿ₊`** in `SSet.{u}`, forgetting the negative flag. -/
def rhoL (n : ℕ) : WL.{u} n ⟶ SpL.{u} n := UL.{u}.map (rho n)

/-- **`ρ` is cosimplicial.** -/
lemma rhoL_natural {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : WFU.{u}.map α ≫ rhoL m = rhoL n ≫ SPlusU.{u}.map α := rfl

/-! ### Reedy cofibrancy -/

/-- Latching criterion transported along the universe lift. -/
theorem latchMap_mono_UL (G : SimplexCategory ⥤ SSet.{0}) (n : ℕ)
    (hinj : ∀ (a : LObj n) (U : SimplexCategoryᵒᵖ), Function.Injective ((G.map a.hom).app U))
    (hcommon : ∀ (a b : LObj n) (U : SimplexCategoryᵒᵖ) (x : (G.obj a.src).obj U) (y : (G.obj b.src).obj U),
      (G.map a.hom).app U x = (G.map b.hom).app U y →
        ∃ (c : LObj n) (f : Reedy.LatchHom c a) (g : Reedy.LatchHom c b) (z w : (G.obj c.src).obj U),
          (G.map f.hom).app U z = x ∧ (G.map g.hom).app U w = y) :
    Mono (Reedy.latchMap SimplexReedy.reedy (G ⋙ UL.{u}) ⦋n⦌) := by
  refine LatchMonoU.latchMap_mono _ n (fun a U x y h => ULift.ext (hinj a U (congrArg ULift.down h)))
    (fun a b U x y h => ?_)
  obtain ⟨c, f, g, z, w, hz, hw⟩ := hcommon a b U x.down y.down (congrArg ULift.down h)
  exact ⟨c, f, g, ULift.up z, ULift.up w, congrArg ULift.up hz, congrArg ULift.up hw⟩

/-- The common-face clause for `S₊` (the argument of `SPlusU_latchMap_mono`). -/
lemma SPlus_hcommon (n : ℕ) (a b : LObj n) (U : SimplexCategoryᵒᵖ) (x : (SPlus.obj a.src).obj U)
    (y : (SPlus.obj b.src).obj U) (hxy : (SPlus.map a.hom).app U x = (SPlus.map b.hom).app U y) :
    ∃ (c : LObj n) (f : Reedy.LatchHom c a) (g : Reedy.LatchHom c b) (z w : (SPlus.obj c.src).obj U),
      (SPlus.map f.hom).app U z = x ∧ (SPlus.map g.hom).app U w = y := by
  change x.image a.hom.toOrderHom = y.image b.hom.toOrderHom at hxy
  have hmem : ∀ v ∈ (x.image a.hom.toOrderHom).B (Fin.last _),
      (∃ s, a.hom.toOrderHom s = v) ∧ (∃ s, b.hom.toOrderHom s = v) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hv; exact ⟨s, hs⟩
    · rw [hxy] at hv
      obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hv; exact ⟨s, hs⟩
  obtain ⟨v₀, hv₀⟩ := (x.image a.hom.toOrderHom).nonempty (Fin.last _)
  obtain ⟨c, f, g, hc⟩ := common_face a b v₀ (hmem v₀ hv₀).1 (hmem v₀ hv₀).2
  have key : ∀ (d : LObj n) (h : Reedy.LatchHom c d) (w : Flag (Fin (d.src.len + 1)) U.unop.len),
      w.image d.hom.toOrderHom = x.image a.hom.toOrderHom →
        ∃ z : Flag (Fin (c.src.len + 1)) U.unop.len, z.image h.hom.toOrderHom = w := by
    intro d h w hw
    refine Flag.exists_image_eq _ (by
      have : Mono h.hom := h.dir
      exact SimplexCategory.mono_iff_injective.1 this) w ?_
    intro s hs
    have hv : d.hom.toOrderHom s ∈ (x.image a.hom.toOrderHom).B (Fin.last _) := by
      rw [← hw]; exact Finset.mem_image_of_mem _ hs
    obtain ⟨t, ht⟩ := hc _ (hmem _ hv).1 (hmem _ hv).2
    have e1 : d.hom.toOrderHom (h.hom.toOrderHom t) = c.hom.toOrderHom t := by rw [← h.w]; rfl
    have : d.hom.toOrderHom (h.hom.toOrderHom t) = d.hom.toOrderHom s := by
      rw [e1, ht]
    exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, lobj_injective d this⟩
  obtain ⟨z, hz⟩ := key a f x rfl
  obtain ⟨w, hw⟩ := key b g y hxy.symm
  exact ⟨c, f, g, z, w, hz, hw⟩

/-- The common-face clause for `W` (the argument of `WFU_latchMap_mono`). -/
lemma WF_hcommon (n : ℕ) (a b : LObj n) (U : SimplexCategoryᵒᵖ) (x : (WF.obj a.src).obj U)
    (y : (WF.obj b.src).obj U) (hxy : (WF.map a.hom).app U x = (WF.map b.hom).app U y) :
    ∃ (c : LObj n) (f : Reedy.LatchHom c a) (g : Reedy.LatchHom c b) (z w : (WF.obj c.src).obj U),
      (WF.map f.hom).app U z = x ∧ (WF.map g.hom).app U w = y := by
  change (⟨x.P.image a.hom.toOrderHom, x.N.image a.hom.toOrderHom.dual, _⟩ : WPair n _) =
    ⟨y.P.image b.hom.toOrderHom, y.N.image b.hom.toOrderHom.dual, _⟩ at hxy
  have hP : x.P.image a.hom.toOrderHom = y.P.image b.hom.toOrderHom := congrArg WPair.P hxy
  have hN : x.N.image a.hom.toOrderHom.dual = y.N.image b.hom.toOrderHom.dual := congrArg WPair.N hxy
  have memP : ∀ v ∈ (x.P.image a.hom.toOrderHom).B (Fin.last _),
      (∃ s, a.hom.toOrderHom s = v) ∧ (∃ s, b.hom.toOrderHom s = v) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hv; exact ⟨s, hs⟩
    · rw [hP] at hv; obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hv; exact ⟨s, hs⟩
  have memN : ∀ v ∈ (x.N.image a.hom.toOrderHom.dual).B (Fin.last _),
      (∃ s, a.hom.toOrderHom s = OrderDual.ofDual v) ∧ (∃ s, b.hom.toOrderHom s = OrderDual.ofDual v) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hv; exact ⟨OrderDual.ofDual s, congrArg OrderDual.ofDual hs⟩
    · rw [hN] at hv
      obtain ⟨s, -, hs⟩ := Finset.mem_image.1 hv; exact ⟨OrderDual.ofDual s, congrArg OrderDual.ofDual hs⟩
  obtain ⟨v₀, hv₀⟩ := (x.P.image a.hom.toOrderHom).nonempty (Fin.last _)
  obtain ⟨c, f, g, hc⟩ := common_face a b v₀ (memP v₀ hv₀).1 (memP v₀ hv₀).2
  have keyP : ∀ (d : LObj n) (h : Reedy.LatchHom c d) (F : Flag (Fin (d.src.len + 1)) U.unop.len),
      F.image d.hom.toOrderHom = x.P.image a.hom.toOrderHom →
        ∃ z : Flag (Fin (c.src.len + 1)) U.unop.len, z.image h.hom.toOrderHom = F := by
    intro d h F hF
    refine Flag.exists_image_eq _ (by have : Mono h.hom := h.dir; exact SimplexCategory.mono_iff_injective.1 this) F ?_
    intro s hs
    have hv : d.hom.toOrderHom s ∈ (x.P.image a.hom.toOrderHom).B (Fin.last _) := by
      rw [← hF]; exact Finset.mem_image_of_mem _ hs
    obtain ⟨t, ht⟩ := hc _ (memP _ hv).1 (memP _ hv).2
    have e1 : d.hom.toOrderHom (h.hom.toOrderHom t) = c.hom.toOrderHom t := by rw [← h.w]; rfl
    exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, lobj_injective d (e1.trans ht)⟩
  have keyN : ∀ (d : LObj n) (h : Reedy.LatchHom c d) (G : Flag (Fin (d.src.len + 1))ᵒᵈ U.unop.len),
      G.image d.hom.toOrderHom.dual = x.N.image a.hom.toOrderHom.dual →
        ∃ z : Flag (Fin (c.src.len + 1))ᵒᵈ U.unop.len, z.image h.hom.toOrderHom.dual = G := by
    intro d h G hG
    refine Flag.exists_image_eq _ (by have : Mono h.hom := h.dir; exact SimplexCategory.mono_iff_injective.1 this) G ?_
    intro s hs
    have hv : d.hom.toOrderHom.dual s ∈ (x.N.image a.hom.toOrderHom.dual).B (Fin.last _) := by
      rw [← hG]; exact Finset.mem_image_of_mem _ hs
    obtain ⟨t, ht⟩ := hc _ (memN _ hv).1 (memN _ hv).2
    have e1 : d.hom.toOrderHom (h.hom.toOrderHom t) = c.hom.toOrderHom t := by rw [← h.w]; rfl
    exact Finset.mem_image.2 ⟨OrderDual.toDual t, Finset.mem_univ _, lobj_injective d (e1.trans ht)⟩
  obtain ⟨zP, hzP⟩ := keyP a f x.P rfl
  obtain ⟨zN, hzN⟩ := keyN a f x.N rfl
  obtain ⟨wP, hwP⟩ := keyP b g y.P hP.symm
  obtain ⟨wN, hwN⟩ := keyN b g y.N hN.symm
  have lez : ∀ (F : Flag (Fin (c.src.len + 1)) U.unop.len) (G : Flag (Fin (c.src.len + 1))ᵒᵈ U.unop.len)
      (d : LObj n) (h : Reedy.LatchHom c d) (wd : WPair d.src.len U.unop.len),
      F.image h.hom.toOrderHom = wd.P → G.image h.hom.toOrderHom.dual = wd.N →
      ∀ x' ∈ F.B (Fin.last _), ∀ y' ∈ G.B (Fin.last _), x' ≤ OrderDual.ofDual y' := by
    intro F G d h wd hF hG x' hx' y' hy'
    have := wd.le (h.hom.toOrderHom x') (hF ▸ Finset.mem_image_of_mem _ hx')
      (OrderDual.toDual (h.hom.toOrderHom (OrderDual.ofDual y'))) (hG ▸ Finset.mem_image_of_mem _ hy')
    have hm : StrictMono h.hom.toOrderHom := h.hom.toOrderHom.monotone.strictMono_of_injective
      (by have : Mono h.hom := h.dir; exact SimplexCategory.mono_iff_injective.1 this)
    exact hm.le_iff_le.1 this
  exact ⟨c, f, g, ⟨zP, zN, lez zP zN a f x hzP hzN⟩, ⟨wP, wN, lez wP wN b g y hwP hwN⟩,
    WPair.ext' hzP hzN, WPair.ext' hwP hwN⟩

/-- **`n ↦ Sⁿ₊` is Reedy cofibrant in `SSet.{u}`.** -/
theorem SPlusU_latchMap_mono (n : ℕ) : Mono (Reedy.latchMap SimplexReedy.reedy SPlusU.{u} ⦋n⦌) :=
  latchMap_mono_UL SPlus n (fun a U => Flag.image_injective' _ (lobj_injective a)) (SPlus_hcommon n)

/-- **`W^•` is Reedy cofibrant in `SSet.{u}`.** -/
theorem WFU_latchMap_mono (n : ℕ) : Mono (Reedy.latchMap SimplexReedy.reedy WFU.{u} ⦋n⦌) :=
  latchMap_mono_UL WF n (fun a U w w' h => WPair.ext'
    (Flag.image_injective' a.hom.toOrderHom (lobj_injective a) (congrArg WPair.P h))
    (Flag.image_injective' a.hom.toOrderHom.dual (lobj_injective a) (congrArg WPair.N h))) (WF_hcommon n)

end PinchedU

end StableAdams.SectionedFibrationClassification.Univ
