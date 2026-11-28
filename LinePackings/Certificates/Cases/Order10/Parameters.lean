module

public import LinePackings.Certificates.Map.GramKernel

/-! # Gram-system bounds for 10 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map

def gpar10 : GPar :=
  { loN := 13, loD := 20, hiN := 686141, hiD := 1000000 }

end LinePackings.Certificates.Map
