import Target
import ReflexProof

theorem wishpool_solution : wishpool_target_prop :=
  fun n hn => ⟨ReflexChain.lower n hn, Peel.originalUpper n hn⟩
