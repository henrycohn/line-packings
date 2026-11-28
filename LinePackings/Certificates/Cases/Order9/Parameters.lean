module

public import LinePackings.Certificates.Map.GramKernel

/-! # Gram-system bounds for 9 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map

def gpar9 : GPar :=
  { loN := 63, loD := 100, hiN := 669363, hiD := 1000000 }

end LinePackings.Certificates.Map
