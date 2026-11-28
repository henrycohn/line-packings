module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data

/-! # Gram checks for row 35042 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35042_11_start : Option (Grid 11) :=
  some (angleStart row35042Pattern row35042Cuts (199376114722296, 201095574986278))

def box35042_11_gram0 : Tree 11 := .close 1 0x5310

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35042_11_gram0_checked : box35042_11_gram0.checkToFrom row35042Orientation.signs (fun _ => false) box35042_11_start = true := by
  decide +kernel

def box35042_11 : CoherenceTree 11 := .box box35042_11_gram0

theorem box35042_11_checked : box35042_11.withAngles row35042Pattern row35042Orientation.signs row35042Cuts
    (fun _ _ => false) (199376114722296, 201095574986278) = true := box35042_11_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
