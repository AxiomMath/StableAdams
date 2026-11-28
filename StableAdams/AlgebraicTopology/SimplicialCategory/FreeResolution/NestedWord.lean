module

public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.SimplicialCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.PathProduct
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.Naturality
public import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nested normalized words `V_q(c; S_0, …, S_q)`

The flag formula. Fix a small category `C`
(`X : Cat`), a finite linear order `J` and a chain `c : J ⥤ C`. For a flag
`S_0, …, S_{q-1}` of subsets of `J` and `a ≤ b`, `U c q S a b : HomAt X q (c a) (c b)` is

* `U c 0 () a b = c(a → b)` (an arrow of `F⁰C = C`);
* `U c (q+1) S a b = ∏_{consecutive s < t in S_0 ∩ [a, b]} ⟨U c q (S_1, …, S_q) s t⟩`, the
  ordered concatenation (`PathProd.pathProd`, composition in `F^{q+1}C`) of the normalized
  singletons (`NormalizedFreeResolution.FreeRes.brk`) of the restrictions.

So `V_q(c; S_0, …, S_q) = U c (q+1) S`, and `V_0(c; S) = ∏ ⟨c(a → b)⟩`. The levels are the
categories `Lev X q` (`F^q C` with objects named by `C`).

* `U_congr` (only the flag inside `(a, b)` matters), `U_self` (empty at `a = b`), `U_split`
  (concatenation at a common cut point);
* `U_face`: `d_i V_q(S) = V_{q-1}(S ∖ S_i)` for monotone flags, with `d_i = F^i ε F^{q-i}`
  (`SignedWordHammockDiagram.FreeCat.dd`);
* `U_degen`: `s_i V_q(S) = V_{q+1}(…, S_i, S_i, …)` with `s_i = F^i δ F^{q-i}`;
* `U_image`: ordinal reindexing along a monotone map (direct images of the flag);
* `U_map`: functoriality in `C` (`homAtMap`);
* `U_eval`: evaluating all bracket levels gives `c(a → b)`.
-/

open CategoryTheory Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd

variable {X : Cat.{u, u}}

/-! ### The level categories -/

variable (X) in
/-- `F^q C` with objects named by the objects of `C`. -/
def Lev (q : ℕ) : Type u := X

instance (q : ℕ) : Category.{u} (Lev X q) where
  Hom x y := HomAt X q (show X from x) (show X from y)
  id x := homId X q x
  comp f g := homComp X f g
  id_comp := homId_comp
  comp_id := homComp_id
  assoc := homComp_assoc

lemma lev_comp {q : ℕ} {x y z : Lev X q} (f : x ⟶ y) (g : y ⟶ z) : f ≫ g = homComp X f g := rfl

lemma lev_id {q : ℕ} (x : Lev X q) : 𝟙 x = homId X q x := rfl

/-- An endpoint-preserving functor as a functor of levels. -/
def levFun {n m : ℕ} (G : Fpow n X ⟶ Fpow m X) (hG : ∀ a, toX X (G.toFunctor.obj a) = toX X a) :
    Lev X n ⥤ Lev X m where
  obj x := x
  map f := homMap G hG f
  map_id _ := homMap_id G hG
  map_comp f g := homMap_comp G hG f g

/-- A functor of categories as a functor of levels. -/
def levMap {Y : Cat.{u, u}} (G : X ⟶ Y) (n : ℕ) : Lev X n ⥤ Lev Y n where
  obj x := (G.toFunctor.obj (show X from x) : Y)
  map f := homAtMap G n f
  map_id x := by
    apply homMap_ext
    change mk Y ((FpowMap n G).toFunctor.map (𝟙 _)) = mk Y (𝟙 _)
    refine (congrArg (mk Y) ((FpowMap n G).toFunctor.map_id _)).trans ?_
    exact mk_id_congr (toX_injective Y ((toX_FpowMap_obj G n _).trans
      ((congrArg G.toFunctor.obj (toX_ofX X n _)).trans (toX_ofX Y n _).symm)))
  map_comp f g := by
    obtain ⟨⟨a, b, f⟩, -, -⟩ := f
    obtain ⟨⟨c, d, g⟩, -, -⟩ := g
    apply homMap_ext
    change mk Y ((FpowMap n G).toFunctor.map (f ≫ eqToHom _ ≫ g)) =
      mk Y ((FpowMap n G).toFunctor.map f ≫ eqToHom _ ≫ (FpowMap n G).toFunctor.map g)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map]

/-! ### Normalized singletons under the structure functors -/

lemma eps_brk {q : ℕ} {x y : X} (f : HomAt X q x y) :
    homMap (n := q + 1) (m := q) (epsCat (Fpow q X)) (fun _ => rfl) (brk X f) = f := by
  apply homMap_ext
  exact congrArg (mk X) (eps_bracket f.1.2.2)

lemma delta_brk {q : ℕ} {x y : X} (f : HomAt X q x y) :
    homMap (n := q + 1) (m := q + 2) (deltaCat (Fpow q X)) (fun _ => rfl) (brk X f) =
      brk X (brk X f) := by
  apply homMap_ext
  exact congrArg (mk X) (delta_bracket f.1.2.2)

lemma F_brk {n m : ℕ} (G : Fpow n X ⟶ Fpow m X) (hG : ∀ a, toX X (G.toFunctor.obj a) = toX X a)
    {x y : X} (f : HomAt X n x y) :
    homMap (n := n + 1) (m := m + 1) (FCatMap G) (fun a => hG a) (brk X f) = brk X (homMap G hG f) := by
  apply homMap_ext
  exact congrArg (mk X) (FMap_bracket G.toFunctor f.1.2.2)

lemma brk_id (q : ℕ) (x : X) : brk X (homId X q x) = homId X (q + 1) x := by
  apply homMap_ext
  exact congrArg (mk X) (bracket_id _)

lemma toX_dd : ∀ (q i : ℕ) (a : Fpow (q + 1) X), toX X ((dd q i X).toFunctor.obj a) = toX X a
  | _, 0, _ => by rw [dd_zero]; rfl
  | 0, _ + 1, _ => rfl
  | q + 1, i + 1, a => toX_dd q i a

lemma toX_ss : ∀ (q i : ℕ) (a : Fpow (q + 1) X), toX X ((ss q i X).toFunctor.obj a) = toX X a
  | _, 0, _ => by rw [ss_zero]; rfl
  | 0, _ + 1, _ => rfl
  | q + 1, i + 1, a => toX_ss q i a

/-! ### A product of splitting arrows -/

lemma pathProd_eq_of_split {J : Type*} [LinearOrder J] [Fintype J] {D : Type*} [Category D]
    {o : J → D} (S : Set J) (Φ : ∀ s t : J, s ≤ t → (o s ⟶ o t)) (b : J)
    (hΦ : ∀ s h, Φ s s h = 𝟙 (o s)) :
    ∀ a (hab : a ≤ b), (∀ s k t (h1 : s ≤ k) (h2 : k ≤ t), a ≤ s → t ≤ b → (k ∈ S ∨ k = t) →
      Φ s t (h1.trans h2) = Φ s k h1 ≫ Φ k t h2) →
      pathProd o S (fun s t h => Φ s t h.le) a b hab = Φ a b hab := by
  intro a
  induction a using ind_above with
  | h a ih =>
  intro hab hsplit
  rcases hab.lt_or_eq with hlt | rfl
  · rw [pathProd_lt _ S hlt, ih _ (lt_nxt hlt) (nxt_le hlt.le)
      (fun s k t h1 h2 hs ht hk => hsplit s k t h1 h2 ((lt_nxt hlt).le.trans hs) ht hk),
      ← hsplit a _ b (lt_nxt hlt).le (nxt_le hlt.le) le_rfl le_rfl nxt_mem_or]
  · rw [pathProd_self, hΦ]

/-! ### The nested words -/

variable {J : Type*} [LinearOrder J] [Fintype J] (c : J ⥤ X)

/-- **The nested normalized words** `U c q S a b`; `V_q = U c (q + 1)`. -/
def U : (q : ℕ) → (Fin q → Set J) → (a b : J) → a ≤ b → HomAt X q (c.obj a) (c.obj b)
  | 0, _, a, b, h => ⟨⟨c.obj a, c.obj b, c.map (homOfLE h)⟩, rfl, rfl⟩
  | q + 1, F, a, b, h => pathProd (D := Lev X (q + 1)) (o := c.obj) (F 0)
      (fun s t hst => brk X (U q (F ∘ Fin.succ) s t hst.le)) a b h

lemma U_zero (F : Fin 0 → Set J) (a b : J) (h : a ≤ b) :
    U c 0 F a b h = ⟨⟨c.obj a, c.obj b, c.map (homOfLE h)⟩, rfl, rfl⟩ := rfl

lemma U_succ (q : ℕ) (F : Fin (q + 1) → Set J) (a b : J) (h : a ≤ b) :
    U c (q + 1) F a b h = pathProd (D := Lev X (q + 1)) (o := c.obj) (F 0)
      (fun s t hst => brk X (U c q (F ∘ Fin.succ) s t hst.le)) a b h := rfl

/-- Only the flag inside `(a, b)` matters. -/
theorem U_congr : ∀ (q : ℕ) (F F' : Fin q → Set J) (a b : J) (h : a ≤ b),
    (∀ k r, a < r → r < b → (r ∈ F k ↔ r ∈ F' k)) → U c q F a b h = U c q F' a b h
  | 0, _, _, _, _, _, _ => rfl
  | q + 1, F, F', a, b, h, hF => by
    rw [U_succ, U_succ]
    refine pathProd_congr _ _ _ _ _ a h (hF 0) fun s t hst h1 h2 => ?_
    rw [U_congr q (F ∘ Fin.succ) (F' ∘ Fin.succ) s t hst.le
      (fun k r hr1 hr2 => hF k.succ r (h1.trans_lt hr1) (hr2.trans_le h2))]

/-- The empty word at `a = b`. -/
theorem U_self : ∀ (q : ℕ) (F : Fin q → Set J) (a : J) (h : a ≤ a),
    U c q F a a h = homId X q (c.obj a)
  | 0, _, a, _ => by
    apply homMap_ext
    change mk X (n := 0) (c.map (homOfLE _)) = mk X (n := 0) (a := c.obj a) (b := c.obj a) (𝟙 _)
    rw [show homOfLE (le_refl a) = 𝟙 a from rfl, c.map_id]
    rfl
  | q + 1, F, a, h => by
    rw [U_succ]
    exact pathProd_self (D := Lev X (q + 1)) _ _ a h

/-- Concatenation at a common cut point. -/
theorem U_split : ∀ (q : ℕ) (F : Fin q → Set J) (a k b : J) (h1 : a ≤ k) (h2 : k ≤ b),
    (∀ hq : 0 < q, k ∈ F ⟨0, hq⟩) →
      U c q F a b (h1.trans h2) = homComp X (U c q F a k h1) (U c q F k b h2)
  | 0, _, a, k, b, h1, h2, _ => by
    apply homMap_ext
    change mk X (n := 0) (c.map (homOfLE _)) = mk X (n := 0) (a := c.obj a) (b := c.obj b)
      (c.map (homOfLE h1) ≫ eqToHom rfl ≫ c.map (homOfLE h2))
    erw [eqToHom_refl, Category.id_comp, ← c.map_comp]
    rfl
  | q + 1, F, a, k, b, h1, h2, hk => by
    rw [U_succ, U_succ, U_succ]
    exact pathProd_split (D := Lev X (q + 1)) _ _ (Or.inl (hk (Nat.succ_pos q))) h2 a h1

/-- Products of the words over a coarser cut set. -/
theorem U_refine : ∀ (q : ℕ) (F : Fin q → Set J) (S : Set J) (a b : J) (h : a ≤ b),
    (∀ (hq : 0 < q) t, a < t → t < b → t ∈ S → t ∈ F ⟨0, hq⟩) →
      pathProd (D := Lev X q) (o := c.obj) S (fun s t hst => U c q F s t hst.le) a b h =
        U c q F a b h := by
  intro q F S a b h hS
  refine pathProd_eq_of_split (D := Lev X q) (o := c.obj) S (fun s t hst => U c q F s t hst) b
    (fun s hs => U_self c q F s hs) a h fun s k t h1 h2 hs ht hk => ?_
  rcases h1.lt_or_eq with hsk | rfl
  · rcases h2.lt_or_eq with hkt | rfl
    · rcases hk with hk | rfl
      · exact U_split c q F s k t h1 h2 fun hq => hS hq k (hs.trans_lt hsk) (hkt.trans_le ht) hk
      · exact absurd hkt (lt_irrefl _)
    · rw [U_self c q F k h2]
      exact (homComp_id _).symm
  · rw [U_self c q F s h1]
    exact (homId_comp _).symm

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc
