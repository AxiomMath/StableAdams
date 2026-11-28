module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Path objects and mapping path spaces of Kan complexes

For a simplicial set `X`, write `PX = ihom Δ[1] X` and `V k = Λ[1, k] ⊂ Δ[1]` for the vertex
`k : Fin 2`. This file proves, from Mathlib's pushout-product theory:

* `rlp_I_res_V`: if `X` is a Kan complex, restriction `PX ⟶ ihom (V k) X` to a vertex is a
  trivial fibration (right lifting property against every `∂Δ[n] ⟶ Δ[n]`);
* `mapPath`: for Kan complexes `A`, `X`, a map `g : A ⟶ ihom (V 0) X` and a pullback
  `E = A ×_{ihom (V 0) X} PX`, the projection `E ⟶ A` is a trivial fibration and the endpoint
  `E ⟶ PX ⟶ ihom (V 1) X` is a Kan fibration.

The second statement uses that `V 0 ⊔ V 1 = ∂Δ[1]` and `V 0 ⊓ V 1 = ⊥` (`bicartSq_V`), so that
`ihom ∂Δ[1] X` is the product of the two vertex evaluations over the terminal object
`ihom ⊥ X`.
-/

noncomputable section

universe t

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial SSet
  HomotopicalAlgebra

open SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace PathObj

/-- Restriction along `f : A ⟶ B`, the map `ihom B ⟶ ihom A`. -/
abbrev res {A B : SSet.{t}} (f : A ⟶ B) : ihom B ⟶ ihom A :=
  (MonoidalClosed.internalHom (C := SSet.{t})).map f.op

lemma res_comp {A B C : SSet.{t}} (f : A ⟶ B) (g : B ⟶ C) : res (f ≫ g) = res g ≫ res f :=
  (congrArg (MonoidalClosed.internalHom (C := SSet.{t})).map (op_comp (f := f) (g := g))).trans
    ((MonoidalClosed.internalHom (C := SSet.{t})).map_comp _ _)

lemma res_id (A : SSet.{t}) : res (𝟙 A) = 𝟙 _ :=
  (MonoidalClosed.internalHom (C := SSet.{t})).map_id _

lemma fin2_eq_of_ne {a k : Fin 2} (h : a ≠ k) : a = 1 - k := by
  fin_cases a <;> fin_cases k <;> simp_all <;> decide

lemma fin2_sub_ne (k : Fin 2) : 1 - k ≠ k := by
  fin_cases k <;> decide

lemma res_comp_app {A B C : SSet.{t}} (f : A ⟶ B) (g : B ⟶ C) (X : SSet.{t}) :
    (res (f ≫ g)).app X = (res g).app X ≫ (res f).app X := by
  rw [res_comp]
  rfl

/-- The vertex `k` of `Δ[1]`, as the horn `Λ[1, k]`. -/
abbrev V (k : Fin 2) : (Δ[1] : SSet.{t}).Subcomplex := horn 1 k

lemma mem_V_iff (k : Fin 2) {d : ℕ} (x : (Δ[1] : SSet.{t}) _⦋d⦌) :
    x ∈ (V.{t} k).obj _ ↔ ∀ i, x i = k := by
  rw [mem_horn_iff]
  constructor
  · intro hx i
    by_contra hi
    apply hx
    ext j
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    by_cases hj : j = k
    · exact Or.inr hj
    · refine Or.inl ⟨i, ?_⟩
      change x i = j
      rw [fin2_eq_of_ne hi, fin2_eq_of_ne hj]
  · intro hx h
    have hk : (1 - k : Fin 2) ∈ Set.range (stdSimplex.asOrderHom x) ∪ {k} := by
      rw [h]; trivial
    rcases hk with ⟨i, hi⟩ | hi
    · have := hx i
      change x i = 1 - k at hi
      exact fin2_sub_ne k (hi.symm.trans this)
    · exact fin2_sub_ne k hi

lemma subsingleton_V (k : Fin 2) (m : SimplexCategoryᵒᵖ) :
    Subsingleton (((V.{t} k : Subcomplex _) : SSet.{t}).obj m) := by
  obtain ⟨⟨d⟩⟩ := m
  refine ⟨fun x y => Subtype.ext (stdSimplex.ext _ _ fun i => ?_)⟩
  rw [(mem_V_iff k x.1).1 x.2 i, (mem_V_iff k y.1).1 y.2 i]

/-- The vertex simplex in `V k`. -/
def ptV (k : Fin 2) (m : SimplexCategoryᵒᵖ) : ((V.{t} k : Subcomplex _) : SSet.{t}).obj m := by
  obtain ⟨⟨d⟩⟩ := m
  exact ⟨stdSimplex.const 1 k _, (mem_V_iff k _).2 fun _ => rfl⟩

/-- The vertex `V k` is a terminal simplicial set. -/
def isTerminalV (k : Fin 2) : IsTerminal ((V.{t} k : Subcomplex _) : SSet.{t}) :=
  IsTerminal.ofUniqueHom
    (fun Y => { app := fun m => TypeCat.ofHom fun _ => ptV k m
                naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ =>
                  (subsingleton_V k _).elim _ _ })
    (fun _ _ => NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun _ =>
      (subsingleton_V k m).elim _ _))

lemma V_le_boundary (k : Fin 2) : V.{t} k ≤ ∂Δ[1] := by
  rintro ⟨⟨d⟩⟩ x hx
  rw [mem_boundary_iff_notMem_range]
  refine ⟨1 - k, fun ⟨i, hi⟩ => ?_⟩
  have := (mem_V_iff k x).1 hx i
  change x i = 1 - k at hi
  exact fin2_sub_ne k (hi.symm.trans this)

lemma bicartSq_V : Subcomplex.BicartSq (⊥ : (Δ[1] : SSet.{t}).Subcomplex) (V 0) (V 1) ∂Δ[1] where
  sup_eq := by
    refine le_antisymm (sup_le (V_le_boundary 0) (V_le_boundary 1)) ?_
    rintro ⟨⟨d⟩⟩ x hx
    rw [mem_boundary_iff_notMem_range] at hx
    obtain ⟨v, hv⟩ := hx
    have hall : ∀ i, x i = 1 - v := fun i => fin2_eq_of_ne fun h => hv ⟨i, h⟩
    rcases Fin.exists_fin_two.mp ⟨v, rfl⟩ with h | h
    · subst h
      exact Or.inr ((mem_V_iff 1 x).2 fun i => by rw [hall i]; rfl)
    · subst h
      exact Or.inl ((mem_V_iff 0 x).2 fun i => by rw [hall i]; rfl)
  inf_eq := by
    refine le_antisymm ?_ bot_le
    rintro ⟨⟨d⟩⟩ x ⟨h₀, h₁⟩
    have a := (mem_V_iff 0 x).1 h₀ 0
    have b := (mem_V_iff 1 x).1 h₁ 0
    rw [a] at b
    exact absurd b (by decide)

/-- The inclusion of the vertex `V k` into `∂Δ[1]`. -/
abbrev incl (k : Fin 2) : ((V.{t} k : Subcomplex _) : SSet.{t}) ⟶ (∂Δ[1] : SSet.{t}) :=
  Subcomplex.homOfLE (V_le_boundary k)

/-- The inclusion of the empty subcomplex into `V k`. -/
abbrev botV (k : Fin 2) : ((⊥ : (Δ[1] : SSet.{t}).Subcomplex) : SSet.{t}) ⟶
    ((V.{t} k : Subcomplex _) : SSet.{t}) :=
  Subcomplex.homOfLE bot_le

lemma incl_ι (k : Fin 2) : incl.{t} k ≫ (∂Δ[1] : (Δ[1] : SSet.{t}).Subcomplex).ι = (V k).ι := rfl

variable (X : SSet.{t})

/-- `ihom ⊥ X` is terminal. -/
def isTerminal_ihom_bot : IsTerminal ((ihom ((⊥ : (Δ[1] : SSet.{t}).Subcomplex) : SSet.{t})).obj X) :=
  IsTerminal.isTerminalObj (MonoidalClosed.internalHom.flip.obj X) _ Subcomplex.isInitialBot.op

/-- `ihom ∂Δ[1] X` is the product of the two vertex evaluations over `ihom ⊥ X`. -/
lemma isPullback_res_incl :
    IsPullback ((res (incl.{t} 1)).app X) ((res (incl.{t} 0)).app X) ((res (botV.{t} 1)).app X)
      ((res (botV.{t} 0)).app X) :=
  (Subcomplex.BicartSq.isPushout bicartSq_V).op.map (MonoidalClosed.internalHom.flip.obj X)

variable [hX : KanComplex X]
include hX

lemma fibration_terminal_from : Fibration (terminal.from X) := (isFibrant_iff X).1 hX

lemma hasLiftingProperty_res_V (k : Fin 2) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{t}).Subcomplex).ι ((res (V.{t} k).ι).app X) := by
  have := fibration_terminal_from X
  have h := (MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj (V.{t} k) ∂Δ[n])
    (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom (V.{t} k).ι
      (terminal.from X) terminalIsTerminal)).1 (by
      rw [Subcomplex.unionProd.pushoutObjObj_ι]
      exact prodStdSimplex.anodyneExtensions_unionProd_ι (m := 0) k n _
        ((HomotopicalAlgebra.fibration_iff _).1 this))
  rw [Functor.PullbackObjObj.ofIsTerminal_π] at h
  exact h

/-- **Restriction of a path to a vertex is a trivial fibration.** -/
theorem rlp_I_res_V (k : Fin 2) : I.rlp ((res (V.{t} k).ι).app X) := by
  intro A₀ B₀ i₀ hn
  obtain ⟨n⟩ := hn
  exact hasLiftingProperty_res_V _ k n

/-- Restriction of a path to its two endpoints is a Kan fibration. -/
theorem fibration_res_boundary : Fibration ((res (∂Δ[1] : (Δ[1] : SSet.{t}).Subcomplex).ι).app X) := by
  have := fibration_terminal_from X
  exact fibration_pullbackObjObjπ (Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom
    (∂Δ[1] : (Δ[1] : SSet.{t}).Subcomplex).ι (terminal.from X) terminalIsTerminal)

omit hX in
lemma rlp_J_of_fibration {A B : SSet.{t}} (p : A ⟶ B) [hp : Fibration p] : J.rlp p :=
  (modelCategoryQuillen.fibration_iff p).1 hp

omit hX in
lemma rlp_J_iso {A B : SSet.{t}} (e : A ≅ B) : J.rlp e.hom :=
  MorphismProperty.rlp_of_isIso _ _

/-- **The mapping path space.** For a pullback `E = A ×_{ihom (V 0) X} PX` with `A` and `X`
Kan complexes, the projection to `A` is a trivial fibration and the endpoint map to
`ihom (V 1) X` is a Kan fibration. -/
theorem mapPath {A E : SSet.{t}} [hA : KanComplex A] (g : A ⟶ (ihom ((V.{t} 0 : Subcomplex _) :
      SSet.{t})).obj X)
    (q : E ⟶ A) (pr : E ⟶ (ihom (Δ[1] : SSet.{t})).obj X)
    (h : IsPullback pr q ((res (V.{t} 0).ι).app X) g) :
    I.rlp q ∧ J.rlp (pr ≫ (res (V.{t} 1).ι).app X) := by
  refine ⟨MorphismProperty.of_isPullback h (rlp_I_res_V X 0), ?_⟩
  let b := (res (∂Δ[1] : (Δ[1] : SSet.{t}).Subcomplex).ι).app X
  let t₀ := IsPullback.of_hasPullback ((res (incl.{t} 0)).app X) g
  let α : E ⟶ pullback ((res (incl.{t} 0)).app X) g :=
    pullback.lift (pr ≫ b) q (by
      rw [Category.assoc, ← res_comp_app, incl_ι]
      exact h.w)
  have hα : IsPullback pr α b (pullback.fst _ _) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm t₀
    have e₁ : α ≫ pullback.snd _ _ = q := pullback.lift_snd _ _ _
    have e₂ : b ≫ (res (incl.{t} 0)).app X = (res (V.{t} 0).ι).app X := by
      rw [← res_comp_app, incl_ι]
    rw [e₁, e₂]
    exact h
  have hαJ : J.rlp α := by
    have := fibration_res_boundary X
    exact MorphismProperty.of_isPullback hα (rlp_J_of_fibration b)
  have hpaste := (t₀.paste_horiz (isPullback_res_incl X)).flip
  have hbase : J.rlp (g ≫ (res (botV.{t} 0)).app X) := by
    have := fibration_terminal_from A
    have e : g ≫ (res (botV.{t} 0)).app X =
        terminal.from A ≫ (terminalIsTerminal.uniqueUpToIso (isTerminal_ihom_bot X)).hom :=
      (isTerminal_ihom_bot X).hom_ext _ _
    rw [e]
    exact MorphismProperty.comp_mem _ _ _ (rlp_J_of_fibration _) (rlp_J_iso _)
  have hfst : J.rlp (pullback.fst ((res (incl.{t} 0)).app X) g ≫ (res (incl.{t} 1)).app X) :=
    MorphismProperty.of_isPullback hpaste hbase
  have e : pr ≫ (res (V.{t} 1).ι).app X =
      α ≫ pullback.fst ((res (incl.{t} 0)).app X) g ≫ (res (incl.{t} 1)).app X := by
    rw [← incl_ι 1, res_comp_app, ← Category.assoc, ← Category.assoc, hα.w]
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ hαJ hfst

end PathObj

end HoLim

end StableAdams.EtaleHomotopyType
