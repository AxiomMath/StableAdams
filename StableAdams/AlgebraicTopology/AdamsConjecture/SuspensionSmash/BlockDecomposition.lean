module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.PowerMap.RadialComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
import StableAdams.Topology.Category.CGWH.Smash.Iterated.Flattening
import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.NerveLevels
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive block decompositions of compact indexed suspension smashes

The block projection is a quotient map and has the same fibres as the
indexed fat-wedge quotient. This identifies the indexed smash with the
binary smash of its blocks and keeps the coordinatewise label action strict.
-/

open Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
open StableAdams.ConnectiveComplexKTheory (kspaceHomeomorph)

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {y : Y}

omit [CompactSpace Y] [T2Space Y] in
private theorem smashMk_eq_base_iff {n : ℕ} (hn : 0 < n) (x : KPi Y n) :
    Smash.mk Y y n x = Smash.base Y y n ↔ ∃ i, x i = y := by
  rw [Smash.base, Smash.mk_eq_mk_iff]
  constructor
  · rintro (h | ⟨hx, _⟩)
    · exact ⟨⟨0, hn⟩, congrFun h ⟨0, hn⟩⟩
    · exact hx
  · exact fun hx => Or.inr ⟨hx, ⟨⟨0, hn⟩, rfl⟩⟩

private def splitTuples (a b : ℕ) : KPi Y (a + b) ≃ₜ KPi Y a × KPi Y b where
  toFun x := (fun i => x (i.castAdd b), fun i => x (i.natAdd a))
  invFun x := Fin.append x.1 x.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv x := Prod.ext (funext fun i => Fin.append_left x.1 x.2 i)
    (funext fun i => Fin.append_right x.1 x.2 i)
  continuous_toFun := by
    refine (((KPi.homeomorphPi Y a).symm.continuous.comp (continuous_pi fun i => ?_)).prodMk
      ((KPi.homeomorphPi Y b).symm.continuous.comp (continuous_pi fun i => ?_)))
    · exact (continuous_apply (i.castAdd b)).comp (KPi.continuous_toPi Y (a + b))
    · exact (continuous_apply (i.natAdd a)).comp (KPi.continuous_toPi Y (a + b))
  continuous_invFun := by
    refine (KPi.homeomorphPi Y (a + b)).symm.continuous.comp (continuous_pi fun i => ?_)
    refine Fin.addCases (m := a) (n := b) ?_ ?_ i
    · intro j
      have hj : (fun p : KPi Y a × KPi Y b => Fin.append p.1 p.2 (j.castAdd b)) =
          fun p => KPi.toPi Y a p.1 j :=
        funext fun p => Fin.append_left p.1 p.2 j
      exact hj.symm ▸
        (continuous_apply j).comp ((KPi.continuous_toPi Y a).comp continuous_fst)
    · intro j
      have hj : (fun p : KPi Y a × KPi Y b => Fin.append p.1 p.2 (j.natAdd a)) =
          fun p => KPi.toPi Y b p.2 j :=
        funext fun p => Fin.append_right p.1 p.2 j
      exact hj.symm ▸
        (continuous_apply j).comp ((KPi.continuous_toPi Y b).comp continuous_snd)

private def blockQuotient (a b : ℕ) (x : KPi Y (a + b)) :
    TopSmash (Smash.base Y y a) (Smash.base Y y b) :=
  TopSmash.mk (kPair (Smash.mk Y y a (fun i => x (i.castAdd b)))
    (Smash.mk Y y b (fun i => x (i.natAdd a))))

private theorem blockQuotient_isQuotientMap (a b : ℕ) :
    IsQuotientMap (blockQuotient (Y := Y) (y := y) a b) := by
  let p : KPi Y a × KPi Y b → Smash Y y a × Smash Y y b :=
    fun x => (Smash.mk _ _ a x.1, Smash.mk _ _ b x.2)
  have hp : Continuous p := ((Smash.continuous_mk _ _ a).comp continuous_fst).prodMk
    ((Smash.continuous_mk _ _ b).comp continuous_snd)
  have hsurj : Function.Surjective p := by
    rintro ⟨x, z⟩
    obtain ⟨w, rfl⟩ := Smash.mk_surjective _ _ a x
    obtain ⟨v, rfl⟩ := Smash.mk_surjective _ _ b z
    exact ⟨(w, v), rfl⟩
  have : CompactSpace (Smash Y y a) := inferInstanceAs (CompactSpace (Quotient _))
  have : CompactSpace (Smash Y y b) := inferInstanceAs (CompactSpace (Quotient _))
  have hq : IsQuotientMap p := hp.isClosedMap.isQuotientMap hp hsurj
  have hmk : IsQuotientMap (TopSmash.mk (a₀ := Smash.base Y y a) (b₀ := Smash.base Y y b)) :=
    isQuotientMap_quot_mk
  exact hmk.comp (((kspaceHomeomorph (Smash Y y a × Smash Y y b)).symm.isQuotientMap.comp
    hq).comp (splitTuples a b).isQuotientMap)

private theorem blockQuotient_eq_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x z : KPi Y (a + b)) :
    blockQuotient (y := y) a b x = blockQuotient a b z ↔
      x = z ∨ ((∃ i, x i = y) ∧ ∃ j, z j = y) := by
  have splitFat (v : KPi Y (a + b)) :
      ((∃ i : Fin a, v (i.castAdd b) = y) ∨ ∃ j : Fin b, v (j.natAdd a) = y) ↔
        ∃ i, v i = y := by
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨i.castAdd b, hi⟩
      · exact ⟨j.natAdd a, hj⟩
    · rintro ⟨i, hi⟩
      exact Fin.addCases (m := a) (n := b) (fun j hj => Or.inl ⟨j, hj⟩)
        (fun j hj => Or.inr ⟨j, hj⟩) i hi
  unfold blockQuotient
  rw [topSmash_mk_eq_iff]
  change ((Smash.mk Y y a _ , Smash.mk Y y b _) = (Smash.mk Y y a _, Smash.mk Y y b _) ∨ _) ↔ _
  simp only [Prod.mk.injEq, smashMk_eq_base_iff ha, smashMk_eq_base_iff hb, splitFat]
  constructor
  · rintro (⟨h₁, h₂⟩ | h)
    · rw [Smash.mk_eq_mk_iff] at h₁ h₂
      rcases h₁ with e₁ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      · rcases h₂ with e₂ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        · exact Or.inl ((splitTuples a b).injective (Prod.ext e₁ e₂))
        · exact Or.inr ⟨⟨i.natAdd a, hi⟩, ⟨j.natAdd a, hj⟩⟩
      · exact Or.inr ⟨⟨i.castAdd b, hi⟩, ⟨j.castAdd b, hj⟩⟩
    · exact Or.inr h
  · rintro (rfl | h)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr h

/-- Split the literal compact indexed smash into two positive blocks. -/
def compactSmashBlockHomeomorph {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Smash Y y (a + b) ≃ₜ TopSmash (Smash.base Y y a) (Smash.base Y y b) := by
  let f : Smash Y y (a + b) → TopSmash (Smash.base Y y a) (Smash.base Y y b) :=
    Quotient.lift (blockQuotient a b) (fun x z h => (blockQuotient_eq_iff ha hb x z).2 h)
  have hq : IsQuotientMap f :=
    (Smash.isQuotientMap_mk _ _ _).of_comp_isQuotientMap (blockQuotient_isQuotientMap a b)
  have hf : Function.Injective f := by
    intro x z he
    obtain ⟨x, rfl⟩ := Smash.mk_surjective _ _ (a + b) x
    obtain ⟨z, rfl⟩ := Smash.mk_surjective _ _ (a + b) z
    exact Quotient.sound ((blockQuotient_eq_iff ha hb x z).1 he)
  let e := Equiv.ofBijective f ⟨hf, hq.surjective⟩
  have he : e.symm ∘ f = id := funext e.symm_apply_apply
  exact ⟨e, hq.continuous, hq.continuous_iff.2 (he.symm ▸ continuous_id)⟩

theorem compactSmashBlockHomeomorph_mk {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : KPi Y (a + b)) :
    compactSmashBlockHomeomorph ha hb (Smash.mk Y y (a + b) x) =
      TopSmash.mk (kPair (Smash.mk Y y a (fun i => x (i.castAdd b)))
        (Smash.mk Y y b (fun i => x (i.natAdd a)))) := rfl

/-- Splitting into blocks strictly intertwines the coordinatewise label maps. -/
theorem compactSmashBlockHomeomorph_label {G : Type} [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [One G] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (f : C(G, G)) (x : Smash (Susp G) (vMinus G) (a + b)) :
    compactSmashBlockHomeomorph ha hb (smashLabelMap (a + b) f x) =
      TopSmash.map (smashLabelContinuous a f) (smashLabelContinuous b f)
        (smashLabelMap_base a f) (smashLabelMap_base b f)
        (compactSmashBlockHomeomorph ha hb x) := by
  obtain ⟨v, rfl⟩ := Smash.mk_surjective _ _ (a + b) x
  rfl

end StableAdams.ArithmeticFractureSquare.SuspensionSmash
