import OmegaReach

/-! Executable probes on the *native* verification path. A Boolean answer is
linked to generatedness by standard_iff. These computations exercise that
test; they are not used in the general existence or uniqueness proof. -/
open OmegaY OmegaY.Expansion OmegaY.Normalization

#check exists_unique
#check standard_iff
#check normal_iff_iso
#check below_seed

#eval standard []
#eval standard [1,1]
#eval standard [1,2,5,7]
#eval standard [1,3,4,2,5,7]
#eval standard [1,3,10,37]
#eval standard [1,3,10,38]
#eval standard [1,4,5,10,4]
#eval standard [1,5,4]
#eval standard [1,4,5,10,10]
#eval standard [1,5,5]
#eval standard [1,3,10,29,36]
#eval standard [1,4,18,48,32]
#eval standard [1,7,8,4,23,27,10,35,42,32,163,180]
#eval reachable [1,4] [1,3,10,37]
#eval reachable [1,4] [1,4,5,10]
#eval runValues [1,4] 4
#eval runValues [1,3,10,29,36] 1

#print axioms OmegaY.Normalization.spec
#print axioms OmegaY.Normalization.standard_iff
#print axioms OmegaY.Normalization.reachable_iff
#print axioms OmegaY.Normalization.below_seed
#print axioms OmegaY.Normalization.normal_iff_iso
#print axioms OmegaY.Normalization.normalizeIso
