module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerIntervalMap
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Horns in the coherent nerve: restriction to faces

Functoriality of direct images, their invertibility on full intervals, and the key comparison: the
cube map of an included face `δ_{j₁}` on an interval is the restriction (direct image along `δ_{j₁}`)
of the canonical interval map computed in any other included face containing the interval.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CubeNerve

universe v

open SSet

variable {J K L : Type v} [LinearOrder J] [LinearOrder K] [LinearOrder L]

/-- **Direct images compose.** -/
lemma dir_comp (f : J →o K) (g : K →o L) (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    dir (g.comp f) a b h = dir f a b h ≫ dir g ⟨f a.as⟩ ⟨f b.as⟩ (f.monotone h) := by
  classical
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change cv _ = cv _
  funext w
  apply stdSimplex.objEquiv.injective
  ext t : 3
  change (stdSimplex.objEquiv (cv ((dir (g.comp f) a b h).app U x) w)).toOrderHom t =
    (stdSimplex.objEquiv (cv ((dir g ⟨f a.as⟩ ⟨f b.as⟩ (f.monotone h)).app U ((dir f a b h).app U x)) w)).toOrderHom t
  rw [dir_val (g.comp f) a b h]
  erw [dir_val]
  congr 1
  apply propext
  constructor
  · rintro ⟨s, hs, ht⟩
    refine ⟨⟨f s.1, f.monotone s.2.1.le |>.lt_of_ne ?_, f.monotone s.2.2.le |>.lt_of_ne ?_⟩, hs, ?_⟩
    · intro e
      have : g (f a.as) = w.1 := by rw [e]; exact hs
      exact absurd this (ne_of_lt w.2.1)
    · intro e
      have : g (f b.as) = w.1 := by rw [← e]; exact hs
      exact absurd this (ne_of_gt w.2.2)
    · rw [dir_val f a b h, ite_eq_left ⟨s, rfl, ht⟩]
  · rintro ⟨s', hs', ht'⟩
    rw [dir_val f a b h] at ht'
    by_cases hc : ∃ s : Int a.as b.as, f s.1 = s'.1 ∧ (stdSimplex.objEquiv (cv x s)).toOrderHom t = 1
    · obtain ⟨s, hs, ht⟩ := hc
      exact ⟨s, by change g (f s.1) = w.1; rw [hs, hs'], ht⟩
    · rw [ite_eq_right hc] at ht'
      exact absurd ht' (by decide)

/-- **Direct images along a map which is full on the interval are isomorphisms.** -/
lemma isIso_dir (f : J →o K) (hf : Function.Injective f) (a b : SimplicialThickening J) (h : a.as ≤ b.as)
    (hfull : ∀ w : Int (f a.as) (f b.as), ∃ s : Int a.as b.as, f s.1 = w.1) : IsIso (dir f a b h) := by
  have hsm : StrictMono f := f.monotone.strictMono_of_injective hf
  have : ∀ U, IsIso ((dir f a b h).app U) := fun U => by
    rw [isIso_iff_bijective]
    refine ⟨fun x y e => ?_, fun z => ?_⟩
    · change cv x = cv y
      funext s
      have e' := congrArg (fun z => cv z (⟨f s.1, hsm s.2.1, hsm s.2.2⟩ : Int (f a.as) (f b.as))) e
      simp only at e'
      rwa [dir_val_of_injective f hf a b h x s _ rfl, dir_val_of_injective f hf a b h y s _ rfl] at e'
    · refine ⟨mkC fun s => cv z ⟨f s.1, hsm s.2.1, hsm s.2.2⟩, ?_⟩
      change cv _ = cv z
      funext w
      obtain ⟨s, hs⟩ := hfull w
      rw [dir_val_of_injective f hf a b h _ s w hs]
      change cv z _ = cv z w
      congr 1
      exact Subtype.ext hs
  exact NatIso.isIso_of_isIso_app _

end CubeNerve

namespace CoherentHorn

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Horn

variable {n : ℕ} {k : Fin (n + 3)} (h : (horn.{max u v} (n + 2) k : SSet.{max u v}) ⟶ hcNerve.{v, u} O)
  (hv : ∀ a : Fin (n + 3), Adm k (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a))

lemma cf_congr {q : ℕ} {φ φ' : ⦋q⦌ ⟶ ⦋n + 2⦌} (e : φ = φ') (hφ : Adm k φ) (hφ' : Adm k φ') (a' b' : T.{v} q)
    (hab : a'.as ≤ b'.as) :
    cf h hv φ hφ a' b' hab ≫ eqToHom (by rw [e]) = cf h hv φ' hφ' a' b' hab := by
  subst e; simp

/-- The read-off of coordinates in the image after a direct image: `dir (θ ≫ φ)` read along `φ` is
`dir θ`. -/
lemma dir_rxG {p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) (φ : ⦋q⦌ ⟶ ⦋n + 2⦌)
    (hm : StrictMono φ.toOrderHom) (χ : ⦋p⦌ ⟶ ⦋n + 2⦌) (hχ : θ ≫ φ = χ) (c d : Fin (p + 1)) (hcd : c ≤ d)
    (ha : φ.toOrderHom (θ.toOrderHom c) = χ.toOrderHom c) (hb : φ.toOrderHom (θ.toOrderHom d) = χ.toOrderHom d) :
    dir χ.toOrderHom.uliftMap ⟨ULift.up.{v} c⟩ ⟨ULift.up.{v} d⟩ hcd ≫
      rxG φ hm (χ.toOrderHom c) (χ.toOrderHom d) (θ.toOrderHom c) (θ.toOrderHom d) ha hb =
      dir θ.toOrderHom.uliftMap ⟨ULift.up.{v} c⟩ ⟨ULift.up.{v} d⟩ hcd := by
  classical
  subst hχ
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change cv _ = cv _
  funext s
  have p1 : (θ ≫ φ).toOrderHom.uliftMap (ULift.up.{v} c) < ULift.up.{v} (φ.toOrderHom s.1.down) := hm s.2.1
  have p2 : ULift.up.{v} (φ.toOrderHom s.1.down) < (θ ≫ φ).toOrderHom.uliftMap (ULift.up.{v} d) := hm s.2.2
  have e1 : cv ((dir (θ ≫ φ).toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd ≫
      rxG φ hm ((θ ≫ φ).toOrderHom c) ((θ ≫ φ).toOrderHom d) (θ.toOrderHom c) (θ.toOrderHom d) ha hb).app U x) s =
      cv ((dir (θ ≫ φ).toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd).app U x)
        ⟨ULift.up (φ.toOrderHom s.1.down), p1, p2⟩ := rfl
  rw [e1]
  apply stdSimplex.objEquiv.injective
  ext t : 3
  rw [dir_val]
  erw [dir_val]
  congr 1
  apply propext
  constructor
  · rintro ⟨s'', hs'', ht⟩
    refine ⟨s'', ?_, ht⟩
    apply ULift.ext
    exact hm.injective (congrArg ULift.down hs'')
  · rintro ⟨s'', hs'', ht⟩
    refine ⟨s'', ?_, ht⟩
    change ULift.up (φ.toOrderHom (θ.toOrderHom s''.1.down)) = ULift.up (φ.toOrderHom s.1.down)
    rw [show θ.toOrderHom s''.1.down = s.1.down from congrArg ULift.down hs'']

/-- **The core comparison**: for a codimension-two face `χ = θ₁ ≫ φ₂ = θ₂ ≫ φ₁` with `θ₂` full on
`[c, d]`, the cube map of `φ₁` on `[θ₂ c, θ₂ d]` is the direct image along `φ₁` followed by the
canonical interval map computed in `φ₂`. -/
lemma R_core {p q : ℕ} (θ₁ θ₂ : ⦋p⦌ ⟶ ⦋q⦌) (hθ₁ : StrictMono θ₁.toOrderHom) (hθ₂ : StrictMono θ₂.toOrderHom)
    (φ₁ φ₂ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hφ₁ : Adm k φ₁) (hφ₂ : Adm k φ₂) (hm₁ : StrictMono φ₁.toOrderHom)
    (hm₂ : StrictMono φ₂.toOrderHom) (hχ : θ₁ ≫ φ₂ = θ₂ ≫ φ₁) (c d : Fin (p + 1)) (hcd : c ≤ d)
    (hfull : ∀ s : Fin (q + 1), θ₂.toOrderHom c < s → s < θ₂.toOrderHom d → ∃ s'', θ₂.toOrderHom s'' = s)
    (ha : φ₂.toOrderHom (θ₁.toOrderHom c) = φ₁.toOrderHom (θ₂.toOrderHom c))
    (hb : φ₂.toOrderHom (θ₁.toOrderHom d) = φ₁.toOrderHom (θ₂.toOrderHom d)) :
    dir φ₁.toOrderHom.uliftMap ⟨ULift.up (θ₂.toOrderHom c)⟩ ⟨ULift.up (θ₂.toOrderHom d)⟩ (hθ₂.monotone hcd) ≫
      canG h hv φ₂ hφ₂ hm₂ (φ₁.toOrderHom (θ₂.toOrderHom c)) (φ₁.toOrderHom (θ₂.toOrderHom d))
        (θ₁.toOrderHom c) (θ₁.toOrderHom d) ha hb (hθ₁.monotone hcd) =
      cf h hv φ₁ hφ₁ ⟨ULift.up (θ₂.toOrderHom c)⟩ ⟨ULift.up (θ₂.toOrderHom d)⟩ (hθ₂.monotone hcd) := by
  have hiso : IsIso (dir θ₂.toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd) :=
    isIso_dir _ (fun x y e => ULift.ext (hθ₂.injective (congrArg ULift.down e))) _ _ _ (fun w => by
      obtain ⟨s'', hs''⟩ := hfull w.1.down w.2.1 w.2.2
      exact ⟨⟨ULift.up s'', hθ₂.lt_iff_lt.1 (by rw [hs'']; exact w.2.1), hθ₂.lt_iff_lt.1 (by rw [hs'']; exact w.2.2)⟩,
        ULift.ext hs''⟩)
  apply (cancel_epi (dir θ₂.toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd)).1
  have e1 : dir θ₂.toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd ≫
      cf h hv φ₁ hφ₁ ⟨ULift.up (θ₂.toOrderHom c)⟩ ⟨ULift.up (θ₂.toOrderHom d)⟩ (hθ₂.monotone hcd) =
      cf h hv (θ₂ ≫ φ₁) (adm_comp θ₂ hφ₁) ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd :=
    (cf_restrict h hv θ₂ φ₁ hφ₁ ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd).symm
  have e2 : cf h hv (θ₁ ≫ φ₂) (adm_comp θ₁ hφ₂) ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd ≫ eqToHom (by rw [hχ]) =
      cf h hv (θ₂ ≫ φ₁) (adm_comp θ₂ hφ₁) ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd :=
    cf_congr h hv hχ _ _ _ _ hcd
  have e3 : cf h hv (θ₁ ≫ φ₂) (adm_comp θ₁ hφ₂) ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd =
      dir θ₁.toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd ≫
        cf h hv φ₂ hφ₂ ⟨ULift.up (θ₁.toOrderHom c)⟩ ⟨ULift.up (θ₁.toOrderHom d)⟩ (hθ₁.monotone hcd) :=
    cf_restrict h hv θ₁ φ₂ hφ₂ ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd
  have e4 : dir θ₂.toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd ≫
      dir φ₁.toOrderHom.uliftMap ⟨ULift.up (θ₂.toOrderHom c)⟩ ⟨ULift.up (θ₂.toOrderHom d)⟩ (hθ₂.monotone hcd) =
      dir (θ₂ ≫ φ₁).toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd :=
    (dir_comp θ₂.toOrderHom.uliftMap φ₁.toOrderHom.uliftMap ⟨ULift.up c⟩ ⟨ULift.up d⟩ hcd).symm
  have e5 := dir_rxG θ₁ φ₂ hm₂ (θ₂ ≫ φ₁) hχ c d hcd ha hb
  rw [e1, ← e2, e3]
  unfold canG
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e4)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) e5).trans ?_
  exact (Category.assoc _ _ _).symm

lemma dir_rxG_self {q : ℕ} (φ : ⦋q⦌ ⟶ ⦋n + 2⦌) (hm : StrictMono φ.toOrderHom) (a b : Fin (q + 1)) (hab : a ≤ b) :
    dir φ.toOrderHom.uliftMap ⟨ULift.up.{v} a⟩ ⟨ULift.up b⟩ hab ≫
      rxG φ hm (φ.toOrderHom a) (φ.toOrderHom b) a b rfl rfl = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change cv _ = cv x
  funext s
  exact dir_val_of_injective φ.toOrderHom.uliftMap (fun x y e => ULift.ext (hm.injective (congrArg ULift.down e)))
    _ _ hab x s _ rfl

lemma face_dir_aux (j₁ j₂ : Fin (n + 3)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k) (θ₁ θ₂ : ⦋n⦌ ⟶ ⦋n + 1⦌)
    (hθ₁ : StrictMono θ₁.toOrderHom) (hθ₂ : StrictMono θ₂.toOrderHom)
    (hχ : θ₁ ≫ SimplexCategory.δ j₂ = θ₂ ≫ SimplexCategory.δ j₁) (m₂ : Fin (n + 2))
    (hrange : ∀ s : Fin (n + 2), s ≠ m₂ → ∃ s'', θ₂.toOrderHom s'' = s) (hm₂j : j₁.succAbove m₂ = j₂)
    (a₁ b₁ : Fin (n + 2)) (hab₁ : a₁ ≤ b₁)
    (hj₂ab : ¬ (j₁.succAbove a₁ < j₂ ∧ j₂ < j₁.succAbove b₁)) (a₂ b₂ : Fin (n + 2))
    (ha₂ : j₂.succAbove a₂ = j₁.succAbove a₁) (hb₂ : j₂.succAbove b₂ = j₁.succAbove b₁) (hab₂ : a₂ ≤ b₂) :
    dir (SimplexCategory.δ j₁).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab₁ ≫
      canG h hv (SimplexCategory.δ j₂) (adm_δ j₂ hj₂) (strictMono_δ j₂) (j₁.succAbove a₁) (j₁.succAbove b₁)
        a₂ b₂ ha₂ hb₂ hab₂ =
      cf h hv (SimplexCategory.δ j₁) (adm_δ j₁ hj₁) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab₁ := by
  have ha₁ : a₁ ≠ m₂ := fun e => by
    have := ha₂; rw [e, hm₂j] at this; exact Fin.succAbove_ne j₂ a₂ this
  have hb₁ : b₁ ≠ m₂ := fun e => by
    have := hb₂; rw [e, hm₂j] at this; exact Fin.succAbove_ne j₂ b₂ this
  obtain ⟨c, rfl⟩ := hrange a₁ ha₁
  obtain ⟨d, rfl⟩ := hrange b₁ hb₁
  have hcd : c ≤ d := hθ₂.le_iff_le.1 hab₁
  have hfull : ∀ s : Fin (n + 2), θ₂.toOrderHom c < s → s < θ₂.toOrderHom d → ∃ s'', θ₂.toOrderHom s'' = s :=
    fun s h1 h2 => hrange s (by
      rintro rfl
      exact hj₂ab ⟨hm₂j ▸ Fin.strictMono_succAbove j₁ h1, hm₂j ▸ Fin.strictMono_succAbove j₁ h2⟩)
  have ha : (SimplexCategory.δ j₂).toOrderHom (θ₁.toOrderHom c) = (SimplexCategory.δ j₁).toOrderHom (θ₂.toOrderHom c) :=
    congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ => f.toOrderHom c) hχ
  have hb : (SimplexCategory.δ j₂).toOrderHom (θ₁.toOrderHom d) = (SimplexCategory.δ j₁).toOrderHom (θ₂.toOrderHom d) :=
    congrArg (fun f : ⦋n⦌ ⟶ ⦋n + 2⦌ => f.toOrderHom d) hχ
  rw [canG_preimage h hv (SimplexCategory.δ j₂) (adm_δ j₂ hj₂) (strictMono_δ j₂) _ _ a₂ b₂
    (θ₁.toOrderHom c) (θ₁.toOrderHom d) ha₂ hb₂ ha hb hab₂ (hθ₁.monotone hcd)]
  exact R_core h hv θ₁ θ₂ hθ₁ hθ₂ _ _ (adm_δ j₁ hj₁) (adm_δ j₂ hj₂) (strictMono_δ j₁) (strictMono_δ j₂) hχ
    c d hcd hfull ha hb

/-- **The cube map of an included face is the restriction of the canonical interval map** computed in
any other included face containing the interval. -/
lemma face_dir (j₁ j₂ : Fin (n + 3)) (hj₁ : j₁ ≠ k) (hj₂ : j₂ ≠ k) (a₁ b₁ : Fin (n + 2)) (hab₁ : a₁ ≤ b₁)
    (hj₂ab : ¬ (j₁.succAbove a₁ < j₂ ∧ j₂ < j₁.succAbove b₁)) (a₂ b₂ : Fin (n + 2))
    (ha₂ : j₂.succAbove a₂ = j₁.succAbove a₁) (hb₂ : j₂.succAbove b₂ = j₁.succAbove b₁) (hab₂ : a₂ ≤ b₂) :
    dir (SimplexCategory.δ j₁).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab₁ ≫
      canG h hv (SimplexCategory.δ j₂) (adm_δ j₂ hj₂) (strictMono_δ j₂) (j₁.succAbove a₁) (j₁.succAbove b₁)
        a₂ b₂ ha₂ hb₂ hab₂ =
      cf h hv (SimplexCategory.δ j₁) (adm_δ j₁ hj₁) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab₁ := by
  by_cases hin : j₁.succAbove a₁ < j₁ ∧ j₁ < j₁.succAbove b₁
  · have hne : j₁ ≠ j₂ := fun e => hj₂ab (e ▸ hin)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨I, rfl⟩ : ∃ I : Fin (n + 2), j₁ = I.castSucc := ⟨j₁.castPred (Fin.ne_last_of_lt hlt), by simp⟩
      obtain ⟨J, rfl⟩ : ∃ J : Fin (n + 2), j₂ = J.succ := ⟨j₂.pred (Fin.ne_zero_of_lt hlt), by simp⟩
      have hIJ : I ≤ J := Fin.castSucc_lt_succ_iff.1 hlt
      exact face_dir_aux h hv _ _ hj₁ hj₂ (SimplexCategory.δ I) (SimplexCategory.δ J) (strictMono_δ I)
        (strictMono_δ J) (SimplexCategory.δ_comp_δ hIJ) J (fun s hs => Fin.exists_succAbove_eq hs)
        (Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hIJ)) a₁ b₁ hab₁ hj₂ab a₂ b₂ ha₂ hb₂ hab₂
    · obtain ⟨I, rfl⟩ : ∃ I : Fin (n + 2), j₂ = I.castSucc := ⟨j₂.castPred (Fin.ne_last_of_lt hlt), by simp⟩
      obtain ⟨J, rfl⟩ : ∃ J : Fin (n + 2), j₁ = J.succ := ⟨j₁.pred (Fin.ne_zero_of_lt hlt), by simp⟩
      have hIJ : I ≤ J := Fin.castSucc_lt_succ_iff.1 hlt
      exact face_dir_aux h hv _ _ hj₁ hj₂ (SimplexCategory.δ J) (SimplexCategory.δ I) (strictMono_δ J)
        (strictMono_δ I) (SimplexCategory.δ_comp_δ hIJ).symm I (fun s hs => Fin.exists_succAbove_eq hs)
        (Fin.succAbove_of_castSucc_lt _ _ hlt) a₁ b₁ hab₁ hj₂ab a₂ b₂ ha₂ hb₂ hab₂
  · have e := canG_face_indep h hv j₂ j₁ hj₂ hj₁ (j₁.succAbove a₁) (j₁.succAbove b₁) hj₂ab hin a₂ b₂ a₁ b₁
      ha₂ hb₂ rfl rfl hab₂ hab₁
    refine (congrArg (fun F => dir (SimplexCategory.δ j₁).toOrderHom.uliftMap ⟨ULift.up.{v} a₁⟩ ⟨ULift.up b₁⟩ hab₁ ≫ F)
      e).trans ?_
    unfold canG
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (dir_rxG_self (SimplexCategory.δ j₁) (strictMono_δ j₁) a₁ b₁ hab₁)).trans ?_
    rw [Category.id_comp]
    exact Category.comp_id _

end Horn

end CoherentHorn

end StableAdams.SectionedFibrationClassification
