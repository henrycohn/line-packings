module

public import LinePackings.Certificates.Map.GramKernel

/-! # Gram-system bounds for 8 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map

def gpar8 : GPar :=
  { loN := 121, loD := 200, hiN := 647589, hiD := 1000000 }

end LinePackings.Certificates.Map
