module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data

/-! # Gram checks for row 35042 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35042_10_start : Option (Grid 11) :=
  some (angleStart row35042Pattern row35042Cuts (198516384590305, 199376114722296))

def box35042_10_gram0 : Tree 11 := .close 71 0x847284a182a182714251a490a180218080a990a842a752a6a276a18571a4a593a18376a2a06282a1a281a49095a8a276a185a365a593a0838253605376a26372a0626052a28152812180325095a863a87685a365a593a1939853865382536372a3525281218032509540a27673856385a185a58395839183825376a2958175815481738152818031503121303210

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35042_10_gram0_checked : box35042_10_gram0.checkToFrom row35042Orientation.signs (fun _ => false) box35042_10_start = true := by
  decide +kernel

def box35042_10 : CoherenceTree 11 := .box box35042_10_gram0

theorem box35042_10_checked : box35042_10.withAngles row35042Pattern row35042Orientation.signs row35042Cuts
    (fun _ _ => false) (198516384590305, 199376114722296) = true := box35042_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
