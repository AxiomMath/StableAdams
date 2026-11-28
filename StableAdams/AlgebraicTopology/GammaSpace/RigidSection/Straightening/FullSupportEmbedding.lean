module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.CrossIndexLiftNaturality

@[expose] public section

/-!
# Full-support embeddings of functors on the rigid category

For any functor `F : RS n ⥤ SSet` on the rigid category (e.g. the straightened sections
`X̂_I^•(𝐧)`), `embF F S = F.map (incl (S ⊆ full))` is monic (`mono_embF`, split by `F.map retr`,
`embF_proj`), compatible with raising (`embF_incl`) and an isomorphism at full support
(`isIso_embF_full`) — the `emb`, `emb_incl`, `full` fields of a rigid-section structure with fiber
the full-support value.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

section Generic

variable {n : ℕ} (F : RS n ⥤ SSet.{u})

/-- The full-support embedding. -/
abbrev embF (S : RS n) : F.obj S ⟶ F.obj (fullRS n) := F.map (incl (le_fullRS n S))

theorem embF_proj (S : RS n) : embF F S ≫ F.map (retr (le_fullRS n S)) = 𝟙 _ := by
  rw [← F.map_comp, RigS.incl_retr_self, F.map_id]

instance mono_embF (S : RS n) : Mono (embF F S) :=
  ⟨fun g h e => by
    have := congrArg (· ≫ F.map (retr (le_fullRS n S))) e
    simpa only [Category.assoc, embF_proj, Category.comp_id] using this⟩

theorem embF_incl {S T : RS n} (h : S.carrier ⊆ T.carrier) : F.map (incl h) ≫ embF F T = embF F S := by
  rw [← F.map_comp]
  exact congrArg F.map (RigidSubset.hom_ext (by simp [incl, h]))

theorem isIso_embF_full : IsIso (embF F (fullRS n)) := by
  have : (incl (le_fullRS n (fullRS n)) : fullRS n ⟶ fullRS n) = 𝟙 _ := RigidSubset.hom_ext rfl
  rw [embF, this, F.map_id]
  infer_instance

end Generic

variable {A B D : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) {m n : ℕ}
  (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)

end StableAdams.ArithmeticFractureSquare.ModP.Et
