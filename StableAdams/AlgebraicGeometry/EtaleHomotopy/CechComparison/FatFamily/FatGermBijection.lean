module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinMap
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.SimplicialScheme
public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.PathFibration
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.PiBijectiveFibration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The diagonal comparison on germs

For a simplicial scheme `X_•`, `diag ∘ αB : diag ∘ PB ⟶ diag ∘ QB` is a strict pro-morphism
`αD : PD ⟶ QD` over `HRRₚ(X_•)`.

* `pre_mk_αD`: precomposition with `αD` sends the germ at `S` of a map `χ` out of `diag (QB S)` in
  `Ho` to the germ at `S` of `diag (αB S) ≫ χ`; `diag_naturality` is the naturality of `diag αB`
  in `S`.
* `Pro.Germ.exists_of_mk_eq`: over a thin cofiltered index category, equal germs agree after a
  common restriction.
* `Kb`, `j₀`, `j₁`, `pairMap`: the parameter `∂Δ[1]` inside `Δ[0] ⊗ Δ[1]`, its two ends, and the
  map on `D ⊗ ∂Δ[1]` given by two maps `g₁ g₂ : D ⟶ E` (`j₀_pairMap`, `j₁_pairMap`).
* `back₀`, `isEmpty_QB_of_PB`: by the level-`(0,0)` map `Č(U_0)_0 ⟶ U_{0,0}`, if the diagonal of
  `PB S` has no vertex then neither has the diagonal of `QB S`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace Pro

/-- **Equal germs agree after a common restriction**, over a thin cofiltered index category. -/
lemma Germ.exists_of_mk_eq {C : Type*} [Category C] {P : Obj.{u + 1, u} C}
    [IsCofiltered P.I] [∀ a b : P.I, Subsingleton (a ⟶ b)] {c : C} {i j : P.I}
    {f : P.F.obj i ⟶ c} {g : P.F.obj j ⟶ c} (h : Germ.mk i f = Germ.mk j g) :
    ∃ (k : P.I) (a : k ⟶ i) (b : k ⟶ j), P.F.map a ≫ f = P.F.map b ≫ g := by
  let R : (Σ i : P.I, P.F.obj i ⟶ c) → (Σ i : P.I, P.F.obj i ⟶ c) → Prop := fun p q =>
    ∃ (k : P.I) (a : k ⟶ p.1) (b : k ⟶ q.1), P.F.map a ≫ p.2 = P.F.map b ≫ q.2
  have hR : ∀ p q, Relation.EqvGen (GermRel P c) p q → R p q := by
    intro p q hpq
    induction hpq with
    | rel p q hr =>
      obtain ⟨a, f⟩ := hr
      exact ⟨_, a, 𝟙 _, by rw [P.F.map_id, Category.id_comp]⟩
    | refl p => exact ⟨p.1, 𝟙 _, 𝟙 _, rfl⟩
    | symm p q _ ih =>
      obtain ⟨k, a, b, e⟩ := ih
      exact ⟨k, b, a, e.symm⟩
    | trans p q r _ _ ih₁ ih₂ =>
      obtain ⟨k₁, a₁, b₁, e₁⟩ := ih₁
      obtain ⟨k₂, a₂, b₂, e₂⟩ := ih₂
      refine ⟨IsCofiltered.min k₁ k₂, IsCofiltered.minToLeft k₁ k₂ ≫ a₁,
        IsCofiltered.minToRight k₁ k₂ ≫ b₂, ?_⟩
      have hm : IsCofiltered.minToLeft k₁ k₂ ≫ b₁ = IsCofiltered.minToRight k₁ k₂ ≫ a₂ :=
        Subsingleton.elim _ _
      rw [P.F.map_comp, Category.assoc, e₁, ← Category.assoc, ← P.F.map_comp, hm, P.F.map_comp,
        Category.assoc, e₂, ← Category.assoc, ← P.F.map_comp]
  exact hR _ _ (Quot.eqvGen_exact h)

end Pro

namespace Fat

variable {Y Y' : SimplicialObject SSet.{u}} {E : SSet.{u}}

lemma par_id {L : SSet.{u}} (f : FatFam Y L E) : par (𝟙 L) f = f := by
  funext q
  simp [par]

variable [KanComplex E]

end Fat

namespace FatSimplicial

open Fat

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}}
  [∀ n, AlgebraicGeometry.IsLocallyNoetherian (X.obj n)]

lemma isEmpty_bot_tensor (L M : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((((⊥ : L.Subcomplex) : SSet.{u}) ⊗ M).obj n) :=
  ⟨fun x => x.1.2⟩

/-! ### Empty diagonals -/

lemma isEmpty_obj_of_zero {Z : SSet.{u}} (h : IsEmpty (Z _⦋0⦌)) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (Z.obj n) := by
  induction n using Opposite.rec with | op n => ?_
  exact ⟨fun x => h.elim (Z.map (SimplexCategory.const ⦋0⦌ n 0).op x)⟩

lemma hom_ext_of_zero {Z E : SSet.{u}} (h : IsEmpty (Z _⦋0⦌)) (f g : Z ⟶ E) : f = g := by
  ext n x
  exact ((isEmpty_obj_of_zero h n).elim x)

variable (Ω X) in
/-- **The level-`(0,0)` comparison**: a function `diag(QB S)_0 ⟶ diag(PB S)_0`, induced by the
first projection of the `0`-th Čech term and the inverse of `e₀ : U_{0,0} ≅ U_0`. -/
def back₀ (S : SimplicialRigidHypercover Ω X) :
    (Fat.diag ((QB Ω X).obj S)) _⦋0⦌ → (Fat.diag ((PB Ω X).obj S)) _⦋0⦌ :=
  StableAdams.AlgebraicPermutativeCategories.pi0.map (WidePullback.π _ (0 : Fin 1) ≫ (S.hc ⦋0⦌).e₀.inv)

/-- **The diagonals are empty together** (one direction). -/
lemma isEmpty_QB_of_PB (S : SimplicialRigidHypercover Ω X)
    (h : IsEmpty ((Fat.diag ((PB Ω X).obj S)) _⦋0⦌)) :
    IsEmpty ((Fat.diag ((QB Ω X).obj S)) _⦋0⦌) :=
  ⟨fun x => h.elim (back₀ Ω X S x)⟩

variable [IsSepClosed Ω] {N : ℕ}

section Inj

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor

/-- The parameter `∂Δ[1]` inside `Δ[0] ⊗ Δ[1]`. -/
abbrev Kb : ((Δ[0] : SSet.{u}) ⊗ Δ[1]).Subcomplex :=
  (⊥ : (Δ[0] : SSet.{u}).Subcomplex).unionProd ∂Δ[1]

lemma mem_Kb_iff {n : SimplexCategoryᵒᵖ} (pt : (Δ[0] : SSet.{u}).obj n) (t : (Δ[1] : SSet.{u}).obj n) :
    (pt, t) ∈ (Kb.{u}).obj n ↔ t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n :=
  (Subcomplex.mem_unionProd_iff _ _ (pt, t)).trans
    ⟨fun h => h.resolve_right (fun h' => h'), Or.inl⟩

/-- The two ends `Δ[0] ⟶ Kb`. -/
def j₀ : (Δ[0] : SSet.{u}) ⟶ (Kb.{u} : SSet.{u}) :=
  Subcomplex.lift ι₀ (by
    rintro n _ ⟨pt, rfl⟩
    induction n using Opposite.rec with | op n => ?_
    exact (mem_Kb_iff pt _).2 (horn_le_boundary' _ _ ((mem_horn₁₀ _).2 fun k => rfl)))

def j₁ : (Δ[0] : SSet.{u}) ⟶ (Kb.{u} : SSet.{u}) :=
  Subcomplex.lift ι₁ (by
    rintro n _ ⟨pt, rfl⟩
    induction n using Opposite.rec with | op n => ?_
    exact (mem_Kb_iff pt _).2 (horn_le_boundary' _ _ ((mem_horn₁₁ _).2 fun k => rfl)))

lemma j₀_ι : j₀.{u} ≫ Kb.ι = ι₀ := rfl
lemma j₁_ι : j₁.{u} ≫ Kb.ι = ι₁ := rfl

variable {D : SSet.{u}}

/-- `D ⊗ Kb ⟶ ⊥ ∪ D ⊗ ∂Δ[1]`. -/
def rr (D : SSet.{u}) : D ⊗ (Kb.{u} : SSet.{u}) ⟶
    (((⊥ : D.Subcomplex).unionProd ∂Δ[1] : (D ⊗ Δ[1]).Subcomplex) : SSet.{u}) where
  app _ := TypeCat.ofHom fun x => ⟨(x.1, x.2.1.2),
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((mem_Kb_iff x.2.1.1 x.2.1.2).1 x.2.2))⟩
  naturality _ _ _ := rfl

/-- The empty map on `⊥ ⊗ Δ[1]`. -/
def emptyMap (D E : SSet.{u}) : (((⊥ : D.Subcomplex) : SSet.{u}) ⊗ Δ[1]) ⟶ E where
  app n := TypeCat.ofHom fun x => ((isEmpty_bot_tensor D Δ[1] n).elim x)
  naturality _ _ _ := by
    ext x
    exact (isEmpty_bot_tensor D Δ[1] _).elim x

variable {E : SSet.{u}}

lemma botι₀ (g : D ⟶ E) : (⊥ : D.Subcomplex).ι ≫ g = ι₀ ≫ emptyMap D E := by
  ext n x; exact x.2.elim

lemma botι₁ (g : D ⟶ E) : (⊥ : D.Subcomplex).ι ≫ g = ι₁ ≫ emptyMap D E := by
  ext n x; exact x.2.elim

/-- The map on `D ⊗ ∂Δ[1]` given by `g₁` and `g₂`. -/
def pairMap (g₁ g₂ : D ⟶ E) : D ⊗ (Kb.{u} : SSet.{u}) ⟶ E :=
  rr D ≫ hepDesc₂ (A := (⊥ : D.Subcomplex)) (emptyMap D E) g₁ g₂ (botι₀ g₁) (botι₁ g₂)

lemma j₀_pairMap (g₁ g₂ : D ⟶ E) :
    (D ◁ j₀) ≫ pairMap g₁ g₂ = CartesianMonoidalCategory.fst _ _ ≫ g₁ := by
  ext n ⟨x, pt⟩
  induction n using Opposite.rec with | op n => ?_
  change (hepDesc₂ (A := (⊥ : D.Subcomplex)) (emptyMap D E) g₁ g₂ (botι₀ g₁) (botι₁ g₂)).app _ _ = _
  rw [hepDesc₂_app]
  split_ifs with hb h0
  · exact hb.elim
  · rfl
  · exact absurd ((mem_horn₁₀ _).2 fun k => rfl) h0

lemma j₁_pairMap (g₁ g₂ : D ⟶ E) :
    (D ◁ j₁) ≫ pairMap g₁ g₂ = CartesianMonoidalCategory.fst _ _ ≫ g₂ := by
  ext n ⟨x, pt⟩
  induction n using Opposite.rec with | op n => ?_
  change (hepDesc₂ (A := (⊥ : D.Subcomplex)) (emptyMap D E) g₁ g₂ (botι₀ g₁) (botι₁ g₂)).app _ _ = _
  rw [hepDesc₂_app]
  split_ifs with hb h0
  · exact hb.elim
  · exact absurd ((mem_horn₁₀ _).1 h0 0) (show ¬ ((1 : Fin 2) = 0) by decide)
  · rfl

lemma pairMap_homotopy {D' : SSet.{u}} (φ : D' ⟶ D) (g₁ g₂ : D ⟶ E)
    (H₀ : SSet.Homotopy (φ ≫ g₁) (φ ≫ g₂)) :
    (φ ▷ (Kb.{u} : SSet.{u})) ≫ pairMap g₁ g₂ =
      (D' ◁ Kb.ι) ≫ (D' ◁ CartesianMonoidalCategory.snd _ _) ≫ H₀.h := by
  ext n ⟨x, ⟨⟨pt, t⟩, hk⟩⟩
  change (hepDesc₂ (A := (⊥ : D.Subcomplex)) (emptyMap D E) g₁ g₂ (botι₀ g₁) (botι₁ g₂)).app _ _ =
    H₀.h.app n (x, t)
  rw [hepDesc₂_app]
  have ht : t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := (mem_Kb_iff pt t).1 hk
  split_ifs with hb h0
  · exact hb.elim
  · rw [eq_ι₀_of_mem_horn (X := D') (x, t) h0]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app H₀.h₀ n) x).symm
  · rw [eq_ι₁_of_mem_horn (X := D') (x, t) (mem_horn₁₁_of_boundary ht h0)]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app H₀.h₁ n) x).symm

end Inj

/-! ### The germ bijection -/

/-- The unique map out of a simplicial set with no vertices. -/
def emptyFrom {Z : SSet.{u}} (h : IsEmpty (Z _⦋0⦌)) (E : SSet.{u}) : Z ⟶ E where
  app n := TypeCat.ofHom fun x => (isEmpty_obj_of_zero h n).elim x
  naturality _ _ _ := by
    ext x
    exact (isEmpty_obj_of_zero h _).elim x

variable (Ω X) in
/-- The diagonal rigid hypercover type `diag π₀ U_{•,•}` over `HRRₚ(X_•)`. -/
abbrev PD : Pro.Obj.{u + 1, u} SSet.{u} :=
  ⟨SimplicialRigidHypercover Ω X, PB Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag⟩

variable (Ω X) in
/-- The diagonal Čech type `diag π₀ Č(U_{•,0} → X_•)` over `HRRₚ(X_•)`. -/
abbrev QD : Pro.Obj.{u + 1, u} SSet.{u} :=
  ⟨SimplicialRigidHypercover Ω X, QB Ω X ⋙ StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag⟩

variable (Ω X) in
/-- **The diagonal comparison** `diag αB`, a strict pro-morphism. -/
def αD : PD Ω X ⟶ QD Ω X :=
  Pro.strict (X := PD Ω X) (Y := QD Ω X) (𝟭 _)
    (Functor.whiskerRight (αB Ω X) StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag)

lemma pre_mk_αD {E : SSet.{u}} (S : SimplicialRigidHypercover Ω X)
    (χ : toHo.obj (Fat.diag ((QB Ω X).obj S)) ⟶ toHo.obj E) :
    Pro.Hom.pre ((Pro.map toHo).map (αD Ω X)) (Pro.Germ.mk (X := Pro.mapObj toHo (QD Ω X)) S χ) =
      Pro.Germ.mk (X := Pro.mapObj toHo (PD Ω X)) S
        (toHo.map (diagMap ((αB Ω X).app S)) ≫ χ) := rfl

lemma diag_naturality {S S' : SimplicialRigidHypercover Ω X} (a : S' ⟶ S) :
    diagMap ((PB Ω X).map a) ≫ diagMap ((αB Ω X).app S) =
      diagMap ((αB Ω X).app S') ≫ diagMap ((QB Ω X).map a) := by
  simp only [diagMap, ← Functor.map_comp, (αB Ω X).naturality]

variable (hΩ₀ : ∀ p ≤ N, ∀ z : X.obj (op ⦋p⦌),
    Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
  (hT : ∀ p ≤ N, TruncCechRefine Ω (X.obj (op ⦋p⦌)) N)
  {E : SSet.{u}} [KanComplex E] [SimplicialObject.IsCoskeletal E N]

end FatSimplicial

end StableAdams.EtaleHomotopyType
