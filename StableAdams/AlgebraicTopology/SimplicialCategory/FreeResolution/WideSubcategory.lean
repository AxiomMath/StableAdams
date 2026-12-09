module

public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.SimplicialObject
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The contraction of `R_• C(x, y)` restricts to a wide subcategory `W`

For a wide
(multiplicative) `W ⊆ C`, every operator `R(θ)` preserves the iterated markings
`F^k W ⊆ F^k C` (`opMap_mark`), the normalized singleton does (`brk_mark`), so the marked
simplices form an augmented sub-simplicial set `R_• W(x, y) → c W(x, y)` (`homAugW`) carrying the
restricted extra degeneracy (`extraDegeneracyW`).
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.FreeCat StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.FreeCat StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FV

variable (X : Cat.{u, u}) (W : MorphismProperty X)

lemma bpow_mark : ∀ (k : ℕ) {s : ℕ} {a b : Fpow s X} (g : a ⟶ b), mark W s g →
    mark W (s + k) (bpow X k g)
  | 0, _, _, _, _, h => h
  | k + 1, _, _, _, g, h => fProp_bracket (C := Fpow _ X) (mark W _) _ (bpow_mark k g h)

variable [W.IsMultiplicative]

lemma liftUp_mark (k : ℕ) {t s : ℕ} (G : Fpow t X ⟶ Fpow s X)
    (hG : ∀ ⦃a b : Fpow t X⦄ (g : a ⟶ b), mark W t g → mark W s (G.toFunctor.map g)) :
    ∀ ⦃a b : Fpow (t + 1) X⦄ (p : a ⟶ b), mark W (t + 1) p →
      mark W (s + k) ((liftUp X k G).toFunctor.map p) := by
  have := mark_isMultiplicative W (s + k)
  intro a b p
  refine Paths.induction (V := NonId (Fpow t X))
    (fun p => mark W (t + 1) p → mark W (s + k) ((liftUp X k G).toFunctor.map p)) ?_ ?_ p
  · intro v _
    erw [CategoryTheory.Functor.map_id]
    exact (mark W (s + k)).id_mem _
  · intro u v w p q ih h
    have h' := (fProp_comp (C := Fpow t X) (mark W t) p ((Paths.of _).map q)).1 h
    erw [CategoryTheory.Functor.map_comp]
    refine (mark W (s + k)).comp_mem _ _ (ih h'.1) ?_
    have hq : mark W t q.val := ((fProp_of (C := Fpow t X) (mark W t) q).1 h'.2)
    have := liftUp_map_gen X k G (a := v) (b := w) q
    erw [this]
    exact bpow_mark X W k _ (hG _ hq)

lemma RR_mark : ∀ {q : ℕ} (L : FV q) ⦃a b : Fpow q X⦄ (g : a ⟶ b), mark W q g →
    mark W L.fsum ((RR X L).toFunctor.map g)
  | _, .nil, _, _, _, h => h
  | _, .cons k L, _, _, g, h => liftUp_mark X W k (RR X L) (RR_mark L) g h

omit [W.IsMultiplicative] in
lemma eqToHom_mark {n n' : ℕ} (e : n = n') {a b : Fpow n X} (g : a ⟶ b) (h : mark W n g) :
    mark W n' ((eqToHom (congrArg (Fpow · X) e)).toFunctor.map g) := by
  subst e; exact h

/-- **Every `R(θ)` preserves the markings.** -/
theorem opMap_mark {p q : ℕ} (θ : Fin p → Fin q) {a b : Fpow q X} (g : a ⟶ b)
    (h : mark W q g) : mark W p ((opMap X θ).toFunctor.map g) :=
  eqToHom_mark X W (fsum_fibV θ) _ (RR_mark X W _ g h)

variable {X}

/-- Marked hom simplices. -/
def IsW {n : ℕ} {x y : X} (f : HomAt X n x y) : Prop := mark W n f.1.2.2

variable (X)

lemma hmap_mark {p q : ℕ} {x y : X} (θ : Fin p → Fin q) {f : HomAt X q x y} (h : IsW W f) :
    IsW W (hmap X θ f) := opMap_mark X W θ _ h

omit [W.IsMultiplicative] in
lemma brk_mark {n : ℕ} {x y : X} {f : HomAt X n x y} (h : IsW W f) : IsW W (brk X f) :=
  fProp_bracket (C := Fpow n X) (mark W n) _ h

/-- **`R_• W(x, y)`**: the marked simplices, a sub-simplicial set. -/
noncomputable def homSSetW (x y : X) : SimplicialObject (Type u) where
  obj K := {f : HomAt X (K.unop.len + 1) x y // IsW W f}
  map θ := ↾fun f => ⟨hmap X θ.unop.toOrderHom f.1, hmap_mark X W _ f.2⟩
  map_id K := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext
    (ConcreteCategory.congr_hom ((homSSet X x y).map_id K) f.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
    (ConcreteCategory.congr_hom ((homSSet X x y).map_comp f g) z.1)

/-- **The augmented sub-simplicial set** `R_• W(x, y) → c W(x, y)`. -/
noncomputable def homAugW (x y : X) : SimplicialObject.Augmented (Type u) where
  left := homSSetW X W x y
  right := {f : HomAt X 0 x y // IsW W f}
  hom :=
    { app K := ↾fun f => ⟨hmap X (Fin.elim0 : Fin 0 → Fin (K.unop.len + 1)) f.1,
        hmap_mark X W _ f.2⟩
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext
        (ConcreteCategory.congr_hom ((homAug X x y).hom.naturality θ) f.1) }

/-- **The restricted extra degeneracy** of `R_• W(x, y) → c W(x, y)`. -/
noncomputable def extraDegeneracyW (x y : X) : (homAugW X W x y).ExtraDegeneracy where
  s' := ↾fun f => ⟨brk X f.1, brk_mark X W f.2⟩
  s _ := ↾fun f => ⟨brk X f.1, brk_mark X W f.2⟩
  s'_comp_ε := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext
    (ConcreteCategory.congr_hom (extraDegeneracy X x y).s'_comp_ε f.1)
  s₀_comp_δ₁ := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext
    (ConcreteCategory.congr_hom (extraDegeneracy X x y).s₀_comp_δ₁ f.1)
  s_comp_δ₀ n := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext
    (ConcreteCategory.congr_hom ((extraDegeneracy X x y).s_comp_δ₀ n) f.1)
  s_comp_δ n i := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext
    (ConcreteCategory.congr_hom ((extraDegeneracy X x y).s_comp_δ n i) f.1)
  s_comp_σ n i := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext
    (ConcreteCategory.congr_hom ((extraDegeneracy X x y).s_comp_σ n i) f.1)

end StableAdams.GammaSpaceHomotopyTheory.NormalizedFreeResolution.FreeRes
