module

public import Mathlib.Topology.Homotopy.Basic
public import StableAdams.AlgebraicTopology.SimplicialComplex.Realization.WeakTopology
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.SimplicialTriadReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak simplicial replacement of a CW triad

For an arbitrary Hausdorff CW complex `Y ⊆ Z` with CW subcomplexes `U, V` (arbitrary cells,
components and dimensions; empty subcomplexes allowed), there are a pre-abstract simplicial
complex `K` with subcomplexes `L₀, L₁`, continuous maps `f : Y → P_w(K)` and `g : P_w(K) → Y`
carrying `U, V` into `P_w(L₀), P_w(L₁)` and back, and homotopies `g f ≃ 1_Y`, `f g ≃ 1_{P_w(K)}`
preserving both designated subspaces (hence their intersection) at every time.

Proof: the singular counit `|Sing Y| → Y` is a triad homotopy equivalence
(`SingularCounitTriad.singular_counit_cw_triad_equivalence`); the abstract weak replacement
`q : P_w(K) → |Sing Y|` of the singular triad (`TriadAbstract.qU`) is a triad weak equivalence
of Hausdorff CW triads, hence a triad homotopy equivalence by the triad Whitehead theorem
(`Serre.cw_triad_weak_equivalence_whitehead`). The two are composed, and the homotopies are
whiskered (`whisker`) and concatenated (`ContinuousMap.Homotopy.trans`), with the subspace
preservation tracked piece by piece (`trans_mem`).
-/

open Set Topology StableAdams.ArithmeticFractureSquare.Realization
open scoped unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.CWTriadReplacement

universe u v w x y

section Whisker

variable {X : Type v} {X' : Type w} {Y : Type x} {Y' : Type y} [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']

/-- Whiskering `a ∘ F ∘ b` of a homotopy `F : f₀ ≃ f₁`, with the endpoints given as any maps
pointwise equal to `a ∘ f₀ ∘ b` and `a ∘ f₁ ∘ b`. -/
def whisker {f₀ f₁ : C(X, Y)} (F : ContinuousMap.Homotopy f₀ f₁) (a : C(Y, Y')) (b : C(X', X))
    {g₀ g₁ : C(X', Y')} (h₀ : ∀ z, a (f₀ (b z)) = g₀ z) (h₁ : ∀ z, a (f₁ (b z)) = g₁ z) :
    ContinuousMap.Homotopy g₀ g₁ where
  toContinuousMap := a.comp (F.toContinuousMap.comp ((ContinuousMap.id I).prodMap b))
  map_zero_left z := by simpa using h₀ z
  map_one_left z := by simpa using h₁ z

theorem whisker_apply {f₀ f₁ : C(X, Y)} (F : ContinuousMap.Homotopy f₀ f₁) (a : C(Y, Y'))
    (b : C(X', X)) {g₀ g₁ : C(X', Y')} (h₀ : ∀ z, a (f₀ (b z)) = g₀ z)
    (h₁ : ∀ z, a (f₁ (b z)) = g₁ z) (t : I) (z : X') :
    whisker F a b h₀ h₁ (t, z) = a (F (t, b z)) := rfl

/-- A concatenation of homotopies preserving `S → T` at every time preserves it at every time. -/
theorem trans_mem {f₀ f₁ f₂ : C(X, Y)} (F : ContinuousMap.Homotopy f₀ f₁)
    (G : ContinuousMap.Homotopy f₁ f₂) (S : Set X) (T : Set Y)
    (hF : ∀ (t : I) (z : X), z ∈ S → F (t, z) ∈ T)
    (hG : ∀ (t : I) (z : X), z ∈ S → G (t, z) ∈ T) :
    ∀ (t : I) (z : X), z ∈ S → F.trans G (t, z) ∈ T := by
  intro t z hz
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hF _ _ hz
  · exact hG _ _ hz

end Whisker

section Triad

variable {Z : Type u} [TopologicalSpace Z] [T2Space Z] {Y : Set Z} [Topology.CWComplex Y]

/-- Let `Y` be an arbitrary Hausdorff CW
complex and `U, V` CW subcomplexes (no countability, finiteness or nonemptiness). There are a
pre-abstract simplicial complex `K` on a vertex type in the same universe, subcomplexes
`L₀, L₁ ≤ K`, maps `f : (Y; U, V) → (P_w(K); P_w(L₀), P_w(L₁))` and `g` in the reverse
direction, and ordinary homotopies `H : g f ≃ 1_Y`, `G : f g ≃ 1_{P_w(K)}` preserving each
displayed subspace, and the intersection, at every time. -/
theorem cw_triad_weak_simplicial_replacement (U V : Topology.CWComplex.Subcomplex Y) :
    ∃ (J : Type u) (K L₀ L₁ : SimplicialFiltration.AbstractSimplicialComplex J)
      (h₀ : L₀.faces ⊆ K.faces) (h₁ : L₁.faces ⊆ K.faces)
      (f : C(Y, Pw K)) (g : C(Pw K, Y))
      (H : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id Y))
      (G : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id (Pw K))),
      MapsTo f {y : Y | (y : Z) ∈ (U : Set Z)} (range (incl h₀)) ∧
      MapsTo f {y : Y | (y : Z) ∈ (V : Set Z)} (range (incl h₁)) ∧
      MapsTo f ({y : Y | (y : Z) ∈ (U : Set Z)} ∩ {y : Y | (y : Z) ∈ (V : Set Z)})
        (range (incl h₀) ∩ range (incl h₁)) ∧
      MapsTo g (range (incl h₀)) {y : Y | (y : Z) ∈ (U : Set Z)} ∧
      MapsTo g (range (incl h₁)) {y : Y | (y : Z) ∈ (V : Set Z)} ∧
      MapsTo g (range (incl h₀) ∩ range (incl h₁))
        ({y : Y | (y : Z) ∈ (U : Set Z)} ∩ {y : Y | (y : Z) ∈ (V : Set Z)}) ∧
      (∀ (t : I) (y : Y), (y : Z) ∈ (U : Set Z) → (H (t, y) : Z) ∈ (U : Set Z)) ∧
      (∀ (t : I) (y : Y), (y : Z) ∈ (V : Set Z) → (H (t, y) : Z) ∈ (V : Set Z)) ∧
      (∀ (t : I) (y : Y), (y : Z) ∈ (U : Set Z) ∩ (V : Set Z) →
        (H (t, y) : Z) ∈ (U : Set Z) ∩ (V : Set Z)) ∧
      (∀ (t : I) (x : Pw K), x ∈ range (incl h₀) → G (t, x) ∈ range (incl h₀)) ∧
      (∀ (t : I) (x : Pw K), x ∈ range (incl h₁) → G (t, x) ∈ range (incl h₁)) ∧
      (∀ (t : I) (x : Pw K), x ∈ range (incl h₀) ∩ range (incl h₁) →
        G (t, x) ∈ range (incl h₀) ∩ range (incl h₁)) := by
  classical
  obtain ⟨-, -, hcU, hcV, e₂, H₂, J₂, he₂, hgU, hgV, -, hH₂U, hH₂V, -, hJ₂U, hJ₂V, -⟩ :=
    SingularCounitTriad.singular_counit_cw_triad_equivalence U V
  let S := TopCat.toSSet.obj (TopCat.of ↥Y)
  let A : S.Subcomplex := SingularCounitTriad.singSub (TopCat.of ↥Y) (SingularCounitTriad.triadPart U)
  let B : S.Subcomplex := SingularCounitTriad.singSub (TopCat.of ↥Y) (SingularCounitTriad.triadPart V)
  obtain ⟨e₁, H₁, J₁, he₁, hiA, hiB, -, hH₁A, hH₁B, -, hJ₁A, hJ₁B, -⟩ :=
    Serre.cw_triad_weak_equivalence_whitehead (TriadAbstract.qU S) (TriadAbstract.Lsub A)
      (TriadAbstract.Lsub B) (StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.realSubcomplex A)
      (StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.realSubcomplex B) (TriadAbstract.mapsTo_qU A) (TriadAbstract.mapsTo_qU B)
      (TriadAbstract.isCubicalWeakEquivalence_qU S)
      (TriadAbstract.isCubicalWeakEquivalence_qU_restrict A)
      (TriadAbstract.isCubicalWeakEquivalence_qU_restrict B)
      (TriadAbstract.isCubicalWeakEquivalence_qU_restrict_inter A B)
  replace hcU : MapsTo e₂.toFun {x | (x : SSet.toTop.obj S) ∈
      (SingularCounitTriad.singReal U : Set _)} (SingularCounitTriad.triadPart U) := by
    rw [he₂]; exact hcU
  replace hcV : MapsTo e₂.toFun {x | (x : SSet.toTop.obj S) ∈
      (SingularCounitTriad.singReal V : Set _)} (SingularCounitTriad.triadPart V) := by
    rw [he₂]; exact hcV
  let toU : C(Pw (TriadAbstract.K S), (univ : Set (Pw (TriadAbstract.K S)))) :=
    ⟨fun z => ⟨z, trivial⟩, by fun_prop⟩
  let val : C((univ : Set (Pw (TriadAbstract.K S))), Pw (TriadAbstract.K S)) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(Pw (TriadAbstract.K S), Y) := e₂.toFun.comp (e₁.toFun.comp toU)
  let f : C(Y, Pw (TriadAbstract.K S)) := val.comp (e₁.invFun.comp e₂.invFun)
  -- forward maps of the two equivalences preserve the parts
  have qA : ∀ z : Pw (TriadAbstract.K S), z ∈ range (incl (TriadAbstract.L_le A)) →
      (e₁.toFun (toU z) : SSet.toTop.obj S) ∈
        (StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.realSubcomplex A : Set (SSet.toTop.obj S)) := by
    rw [he₁]; exact fun z hz => TriadAbstract.mapsTo_qU A (x := toU z) hz
  have qB : ∀ z : Pw (TriadAbstract.K S), z ∈ range (incl (TriadAbstract.L_le B)) →
      (e₁.toFun (toU z) : SSet.toTop.obj S) ∈
        (StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.realSubcomplex B : Set (SSet.toTop.obj S)) := by
    rw [he₁]; exact fun z hz => TriadAbstract.mapsTo_qU B (x := toU z) hz
  have fU : MapsTo f {y : Y | (y : Z) ∈ (U : Set Z)} (range (incl (TriadAbstract.L_le A))) :=
    fun _ hy => hiA (hgU hy)
  have fV : MapsTo f {y : Y | (y : Z) ∈ (V : Set Z)} (range (incl (TriadAbstract.L_le B))) :=
    fun _ hy => hiB (hgV hy)
  have gU : MapsTo g (range (incl (TriadAbstract.L_le A))) {y : Y | (y : Z) ∈ (U : Set Z)} :=
    fun z hz => hcU (qA z hz)
  have gV : MapsTo g (range (incl (TriadAbstract.L_le B))) {y : Y | (y : Z) ∈ (V : Set Z)} :=
    fun z hz => hcV (qB z hz)
  let H : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id Y) :=
    (whisker H₁ e₂.toFun e₂.invFun (g₀ := g.comp f) (g₁ := e₂.toFun.comp e₂.invFun)
      (fun _ => rfl) (fun _ => rfl)).trans H₂
  let M : C(Pw (TriadAbstract.K S), Pw (TriadAbstract.K S)) :=
    val.comp ((e₁.invFun.comp e₁.toFun).comp toU)
  let G : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id (Pw (TriadAbstract.K S))) :=
    (whisker J₂ (val.comp e₁.invFun) (e₁.toFun.comp toU) (g₀ := f.comp g) (g₁ := M)
      (fun _ => rfl) (fun _ => rfl)).trans
    (whisker J₁ val toU (g₀ := M) (g₁ := ContinuousMap.id _) (fun _ => rfl) (fun _ => rfl))
  have HU : ∀ (t : I) (y : Y), (y : Z) ∈ (U : Set Z) → (H (t, y) : Z) ∈ (U : Set Z) :=
    trans_mem _ _ {y : Y | (y : Z) ∈ (U : Set Z)} {y : Y | (y : Z) ∈ (U : Set Z)}
      (fun t _ hy => hcU (hH₁A t _ (hgU hy))) hH₂U
  have HV : ∀ (t : I) (y : Y), (y : Z) ∈ (V : Set Z) → (H (t, y) : Z) ∈ (V : Set Z) :=
    trans_mem _ _ {y : Y | (y : Z) ∈ (V : Set Z)} {y : Y | (y : Z) ∈ (V : Set Z)}
      (fun t _ hy => hcV (hH₁B t _ (hgV hy))) hH₂V
  have GA : ∀ (t : I) (z : Pw (TriadAbstract.K S)), z ∈ range (incl (TriadAbstract.L_le A)) →
      G (t, z) ∈ range (incl (TriadAbstract.L_le A)) :=
    trans_mem _ _ _ _ (fun t z hz => hiA (hJ₂U t _ (qA z hz))) (fun t z hz => hJ₁A t (toU z) hz)
  have GB : ∀ (t : I) (z : Pw (TriadAbstract.K S)), z ∈ range (incl (TriadAbstract.L_le B)) →
      G (t, z) ∈ range (incl (TriadAbstract.L_le B)) :=
    trans_mem _ _ _ _ (fun t z hz => hiB (hJ₂V t _ (qB z hz))) (fun t z hz => hJ₁B t (toU z) hz)
  exact ⟨TriadAbstract.Pos S, TriadAbstract.K S, TriadAbstract.L A, TriadAbstract.L B,
    TriadAbstract.L_le A, TriadAbstract.L_le B, f, g, H, G, fU, fV, fU.inter_inter fV, gU, gV,
    gU.inter_inter gV, HU, HV, fun t y hy => ⟨HU t y hy.1, HV t y hy.2⟩, GA, GB,
    fun t z hz => ⟨GA t z hz.1, GB t z hz.2⟩⟩

end Triad

end StableAdams.ArithmeticFractureSquare.CWTriadReplacement
