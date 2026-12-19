import Target
import KimParkBounded
import RemovalIntegration

open SignedForestRatioIntegration

/-- Kim–Park's two injections yield the claimed bound for the frozen forest quotient. -/
theorem wishpool_solution : wishpool_target_prop := by
  apply frozen_ratio_of_injections
  · intro n hn
    cases n with
    | zero => omega
    | succ h =>
      exact restrictBoundedMerge (KimParkBounded.boundedMerge h) (KimParkBounded.boundedMerge_size h)
  · intro n hn
    cases n with
    | zero => omega
    | succ h =>
      let lower : {f : Multiset _ // 1 < f.card ∧ SignedForestCodeHeight.forestWeight f ≤ h}
          ↪ KimParkBounded.Domain (h + 1) :=
        ⟨fun f => ⟨f.val, f.property.1, f.property.2.trans (Nat.le_succ h)⟩,
          fun _ _ eq => Subtype.ext (congrArg (fun x : KimParkBounded.Domain (h + 1) => x.val) eq)⟩
      exact SignedForestRatio.rootRemoval (by omega)
        (lower.trans (KimParkBounded.boundedMerge h))
        (fun f => KimParkBounded.boundedMerge_size h (lower f))
