import Target
import ClearPair

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact Clear.bad (h Clear.T (Clear.P 2) (Clear.P 3)
    (Clear.allCl 2 (Or.inl rfl)) (Clear.allCl 3 (Or.inr rfl)) 5 Clear.member)
