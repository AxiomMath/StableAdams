module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlankedWordNormalForm
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.LetterCalculus
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.VertexSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hom maps of `𝔖` on normal words; monomorphisms; lifting words

* `flatMap_nB_normal`: a normal word is its own normal form;
* `nf_rigMap_mono`: for a monomorphism `g`, `𝔖 g` sends the normal word `w` to the normal word
  `g_* w` (beadwise pushforward);
* `rigMap_hom_mono`, `rH_mono`: **`𝔖` of a monomorphism is a monomorphism on every hom**;
* `lift_word`: a word all of whose beads lie in the image of a monomorphism `g` is the image of a
  word under `𝔖 g`;
* `HomAnod g`: every hom map of `𝔖 g` is anodyne; `rH_anod`: then so are its transports.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

variable {X Y : SSet.{u}} {q : ℕ}

lemma flatMap_nB_normal (l : List (NB X q)) (h : ∀ b ∈ l, b.Normal) : l.flatMap nB = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]
    change normB (b.m + 1) b.τ b.F ++ l = b :: l
    rw [normB_normal b (h b List.mem_cons_self)]
    rfl

/-- **`𝔖` of a monomorphism on normal words.** -/
theorem nf_rigMap_mono (g : X ⟶ Y) [Mono g] (l : List (NB X q)) (x y : X _⦋0⦌) (h : Chn x y l)
    (hn : ∀ b ∈ l, b.Normal) :
    (nfF q).map (X := mkO Y q (g.app _ x)) (Y := mkO Y q (g.app _ y))
        (((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) (rz l x y h)) = l.map (NB.push g) := by
  calc _ = l.flatMap (fun b => normB (b.m + 1) (g.app _ b.τ) b.F) := nfF_rigMap g l x y h
    _ = l.flatMap (fun b => (nB b).map (NB.push g)) := by
        congr 1; funext b; exact normB_push_mono g _ _ _
    _ = (l.flatMap nB).map (NB.push g) := List.map_flatMap.symm
    _ = l.map (NB.push g) := by rw [flatMap_nB_normal l hn]

lemma simplex_cases (U : SimplexCategoryᵒᵖ) : ∃ q : ℕ, U = op ⦋q⦌ :=
  ⟨U.unop.len, rfl⟩

lemma mono_app_aux (g : X ⟶ Y) [Mono g] (x y : X _⦋0⦌) (q : ℕ) :
    Mono (((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌)) := by
  rw [mono_iff_injective]
  intro w₁ w₂ hw
  obtain ⟨l₁, rfl⟩ := (nfEquiv q x y).surjective w₁
  obtain ⟨l₂, rfl⟩ := (nfEquiv q x y).surjective w₂
  rw [nfEquiv_apply, nfEquiv_apply] at hw ⊢
  have h := congrArg (fun z => (nfF q).map (X := mkO Y q (g.app _ x)) (Y := mkO Y q (g.app _ y)) z) hw
  simp only at h
  rw [nf_rigMap_mono g _ _ _ _ l₁.2.1, nf_rigMap_mono g _ _ _ _ l₂.2.1] at h
  rw [show l₁ = l₂ from Subtype.ext (map_push_inj g h)]

/-- **`𝔖` of a monomorphism is a monomorphism on every hom.** -/
theorem rigMap_hom_mono (g : X ⟶ Y) [Mono g] (x y : X _⦋0⦌) :
    Mono ((rigMap g).map (Rig.mk x) (Rig.mk y)) := by
  have : ∀ U, Mono (((rigMap g).map (Rig.mk x) (Rig.mk y)).app U) := fun U => by
    obtain ⟨q, rfl⟩ := simplex_cases U
    exact mono_app_aux g x y q
  exact NatTrans.mono_of_mono_app _

instance rH_mono (g : X ⟶ Y) [Mono g] {a b : X _⦋0⦌} {a' b' : Y _⦋0⦌} (ha : g.app _ a = a')
    (hb : g.app _ b = b') : Mono (rH g ha hb) := by
  subst ha hb
  have := rigMap_hom_mono g a b
  unfold rH
  change Mono ((rigMap g).map (Rig.mk a) (Rig.mk b) ≫ 𝟙 _)
  rw [Category.comp_id]
  exact this

/-! ### Lifting words along monomorphisms -/

/-- **Lifting words**: a word whose beads all lie in the image of a monomorphism `g` is the image
under `𝔖 g` of a word. -/
theorem lift_word (g : X ⟶ Y) [Mono g] (l : List (NB Y q)) :
    ∀ (x y : X _⦋0⦌) (h : Chn (g.app _ x) (g.app _ y) l),
      (∀ b ∈ l, b.τ ∈ Set.range (g.app _)) →
      ∃ w : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig X) (Rig.mk y)).obj (op ⦋q⦌),
        ((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) w = rz l _ _ h := by
  induction l with
  | nil =>
    intro x y h _
    obtain rfl : x = y := app_inj_of_mono g _ h
    exact ⟨𝟙 (mkO X q x), ((rigData g).lev q).map_id _⟩
  | cons b l ih =>
    intro x y h hl
    obtain ⟨m, τ, F⟩ := b
    obtain ⟨τ', hτ'⟩ : ∃ τ' : X _⦋m + 1⦌, g.app _ τ' = τ := hl _ List.mem_cons_self
    subst hτ'
    have hx : vtx X τ' (tO _ 0) = x := app_inj_of_mono g _ ((vtx_push g τ' _).symm.trans h.1)
    let b' : NB X q := ⟨m, τ', F⟩
    obtain ⟨w, hw⟩ := ih (vtx X τ' (tO _ (Fin.last _))) y
      (chn_src (vtx_push g τ' _) h.2) (fun c hc => hl c (List.mem_cons_of_mem _ hc))
    refine ⟨gen (⟨b'.lt, hx, rfl⟩ : @Quiver.Hom (Q X q) _ x _) ≫ w, ?_⟩
    refine (((rigData g).lev q).map_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) ((rigData g).lev_gen q _) hw).trans ?_
    change _ = gen _ ≫ rz l _ _ h.2
    rw [rz_src (vtx_push g τ' _).symm l h.2 (chn_src (vtx_push g τ' _) h.2)]
    have key : ∀ (e : vtx Y (g.app _ τ') (tO _ (Fin.last _)) = g.app _ (vtx X τ' (tO _ (Fin.last _))))
        (r : mkO Y q (vtx Y (g.app _ τ') (tO _ (Fin.last _))) ⟶ mkO Y q (g.app _ y)),
        (gen (pushE g (⟨b'.lt, hx, rfl⟩ : @Quiver.Hom (Q X q) _ x _)) ≫
          eqToHom (congrArg (mkO Y q) e.symm) ≫ r : mkO Y q (g.app _ x) ⟶ mkO Y q (g.app _ y)) =
        gen (⟨(⟨m, g.app _ τ', F⟩ : NB Y q).lt, h.1, rfl⟩ : @Quiver.Hom (Q Y q) _ _ _) ≫ r := by
      intro e r
      rw [← Category.assoc]
      exact congrArg (· ≫ r) (FlaggedNecklaceCategory.gen_eqToHom' (K := Y) (Letter.push g b'.lt)
        ⟨(vtx_push g τ' _).trans (congrArg _ hx), (vtx_push g τ' _)⟩ e.symm)
    exact key (vtx_push g τ' _) _

/-! ### Homwise anodyne maps -/

/-- **`𝔖 g` is homwise anodyne.** -/
def HomAnod {X Y : SSet.{u}} (g : X ⟶ Y) : Prop :=
  ∀ a b : X _⦋0⦌, anodyneExtensions ((rigMap g).map (Rig.mk a) (Rig.mk b))

lemma rH_anod {g : X ⟶ Y} (hg : HomAnod g) {a b : X _⦋0⦌} {a' b' : Y _⦋0⦌} (ha : g.app _ a = a')
    (hb : g.app _ b = b') : anodyneExtensions (rH g ha hb) := by
  subst ha hb
  unfold rH
  change anodyneExtensions ((rigMap g).map (Rig.mk a) (Rig.mk b) ≫ 𝟙 _)
  rw [Category.comp_id]
  exact hg a b

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
