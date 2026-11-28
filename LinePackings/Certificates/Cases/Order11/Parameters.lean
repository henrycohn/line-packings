module

public import LinePackings.Certificates.Map.GramKernel

/-! # Gram-system bounds for 11 lines

-/

@[expose] public section

namespace LinePackings.Certificates.Map

def gpar11 : GPar :=
  { loN := 69, loD := 100, hiN := 142887, hiD := 200000 }

def gpar11c : GPar :=
  { loN := 69, loD := 100, hiN := 707107, hiD := 1000000 }

end LinePackings.Certificates.Map
