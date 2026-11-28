module

public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.SimplicialObject
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Naturality of the normalized free resolution in functors

Every functor
`G : C ⥤ D` (including one sending nonidentity arrows to identities) induces maps
`F^n G : F^n C ⥤ F^n D` commuting with every operator `R(θ)` (`FpowMap_opMap`), hence maps of hom
simplices `R_n C(x, y) → R_n D(Gx, Gy)` (`homAtMap`) which commute with the operators `R(θ)`
(`homAtMap_hmap`) and with normalized singleton insertion (`homAtMap_brk`).
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FV

variable {X Y : Cat.{u, u}} (G : X ⟶ Y)

lemma toX_FpowMap_obj : ∀ (n : ℕ) (a : Fpow n X),
    toX Y ((FpowMap n G).toFunctor.obj a) = G.toFunctor.obj (toX X a)
  | 0, _ => rfl
  | n + 1, a => toX_FpowMap_obj n (unObj a)

lemma mk_FpowMap_bpow : ∀ (k : ℕ) {s : ℕ} {a b : Fpow s X} (g : a ⟶ b),
    mk Y ((FpowMap (s + k) G).toFunctor.map (bpow X k g)) =
      mk Y (bpow Y k ((FpowMap s G).toFunctor.map g))
  | 0, _, _, _, _ => rfl
  | k + 1, s, a, b, g => by
    have e : (FpowMap (s + k + 1) G).toFunctor.map (bpow X (k + 1) g) =
        bracket ((FpowMap (s + k) G).toFunctor.map (bpow X k g)) :=
      FMap_bracket (FpowMap (s + k) G).toFunctor (bpow X k g)
    exact (congrArg (fun z => mk Y z) e).trans (mk_bpow (mk_FpowMap_bpow k g) 1)

lemma mk_map_congr {C : Cat.{u, u}} {n : ℕ} (H : Fpow n Y ⟶ C) {a b a' b' : Fpow n Y}
    {f : a ⟶ b} {f' : a' ⟶ b'} (h : mk Y f = mk Y f') :
    (⟨_, _, H.toFunctor.map f⟩ : Σ c d : C, c ⟶ d) = ⟨_, _, H.toFunctor.map f'⟩ := by
  obtain ⟨-, h⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq h; rfl

/-- Equality of functors `F(F^t C) ⥤ F^m D`, tested on objects of `D` and on generators. -/
lemma hom_ext_paths₂ {t m : ℕ} {H H' : Fpow (t + 1) X ⟶ Fpow m Y}
    (hobj : ∀ a, toX Y (H.toFunctor.obj a) = toX Y (H'.toFunctor.obj a))
    (hmap : ∀ (a b : Fpow t X) (e : NonIdHom a b),
      mk Y (H.toFunctor.map (gen X e)) = mk Y (H'.toFunctor.map (gen X e))) : H = H' := by
  apply Cat.ext
  have h_obj : H.toFunctor.obj = H'.toFunctor.obj := funext fun a => toX_injective Y (hobj a)
  exact Paths.ext_functor (V := NonId (Fpow t X)) h_obj fun a b e => by
    obtain ⟨_, _, h⟩ := eq_of_mk_eq (hmap a b e)
    exact h

lemma mk_comp_map₂ {C : Cat.{u, u}} {n m : ℕ} (H : Fpow n X ⟶ C) (H' : C ⟶ Fpow m Y)
    {a b : Fpow n X} (f : a ⟶ b) :
    mk Y ((H ≫ H').toFunctor.map f) = mk Y (H'.toFunctor.map (H.toFunctor.map f)) := rfl

/-- **`F^• G` commutes with every `R(θ)`**, in fibre-vector form. -/
theorem FpowMap_RR : ∀ {q : ℕ} (L : FV q),
    FpowMap q G ≫ RR Y L = RR X L ≫ FpowMap L.fsum G
  | _, .nil => by
    change G ≫ 𝟙 _ = 𝟙 _ ≫ G
    rw [Category.comp_id, Category.id_comp]
  | _, .cons k L => by
    apply hom_ext_paths₂
    · intro a
      rw [Cat.Hom.comp_obj, Cat.Hom.comp_obj]
      refine ((toX_RR_obj Y _ _).trans ?_).trans (toX_FpowMap_obj G _ _).symm
      exact (toX_FpowMap_obj G _ _).trans (congrArg G.toFunctor.obj
        ((toX_RR_obj X _ _).symm))
    · intro a b e
      rw [mk_comp_map₂, mk_comp_map₂]
      have e1 : (FpowMap (_ + 1) G).toFunctor.map (gen X e) =
          bpow Y 1 ((FpowMap _ G).toFunctor.map e.val) :=
        FMap_of (FpowMap _ G).toFunctor (x := nObj a) (y := nObj b) e
      have e2 := mk_map_congr (liftUp Y k (RR Y L)) (congrArg (fun z => mk Y z) e1)
      have e3 : mk Y ((liftUp Y k (RR Y L)).toFunctor.map
          ((FpowMap (_ + 1) G).toFunctor.map (gen X e))) =
          mk Y ((liftUp Y k (RR Y L)).toFunctor.map
            (bpow Y 1 ((FpowMap _ G).toFunctor.map e.val))) := by
        rw [Sigma.mk.inj_iff]; exact ⟨rfl, heq_of_eq e2⟩
      change mk Y ((liftUp Y k (RR Y L)).toFunctor.map _) =
        mk Y ((FpowMap (L.fsum + k) G).toFunctor.map ((liftUp X k (RR X L)).toFunctor.map
          (gen X e)))
      rw [e3, liftUp_map_bracket, liftUp_map_gen]
      refine Eq.trans ?_ (mk_FpowMap_bpow G k _).symm
      refine mk_bpow ?_ k
      have := congrArg (fun H => mk Y (H.toFunctor.map e.val)) (FpowMap_RR L)
      exact this

lemma FpowMap_eqToHom {n n' : ℕ} (h : n = n') :
    FpowMap n G ≫ eqToHom (congrArg (Fpow · Y) h) =
      eqToHom (congrArg (Fpow · X) h) ≫ FpowMap n' G := by
  subst h; simp

/-- **Naturality of `R(θ)` in functors.** -/
theorem FpowMap_opMap {p q : ℕ} (θ : Fin p → Fin q) :
    FpowMap q G ≫ opMap Y θ = opMap X θ ≫ FpowMap p G := by
  unfold opMap
  rw [← Category.assoc, FpowMap_RR, Category.assoc, FpowMap_eqToHom G (fsum_fibV θ),
    Category.assoc]

/-- `G` on hom simplices. -/
noncomputable def homAtMap (n : ℕ) {x y : X} (f : HomAt X n x y) :
    HomAt Y n (G.toFunctor.obj x) (G.toFunctor.obj y) :=
  ⟨⟨_, _, (FpowMap n G).toFunctor.map f.1.2.2⟩,
    (toX_FpowMap_obj G n _).trans (congrArg G.toFunctor.obj f.2.1),
    (toX_FpowMap_obj G n _).trans (congrArg G.toFunctor.obj f.2.2)⟩

lemma homAtMap_hmap {p q : ℕ} {x y : X} (θ : Fin p → Fin q) (f : HomAt X q x y) :
    homAtMap G p (hmap X θ f) = hmap Y θ (homAtMap G q f) := by
  apply homMap_ext
  change mk Y ((opMap X θ ≫ FpowMap p G).toFunctor.map f.1.2.2) =
    mk Y ((FpowMap q G ≫ opMap Y θ).toFunctor.map f.1.2.2)
  rw [FpowMap_opMap]

lemma homAtMap_brk (n : ℕ) {x y : X} (f : HomAt X n x y) :
    homAtMap G (n + 1) (brk X f) = brk Y (homAtMap G n f) :=
  homMap_ext (mk_FpowMap_bpow G 1 f.1.2.2)

end StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
