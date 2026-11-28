module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part30.Row36791Data

/-! # Gram checks for row 36791 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box36791_6_start : Option (Grid 11) :=
  some (angleStart row36791Pattern row36791Cuts (198946249656300, 199376114722296))

def box36791_6_gram0 : Tree 11 := .close 20 0x9120921092a72197a296a9749254215442a7a29690867495927542757594719498549754a9419041

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box36791_6_gram0_checked : box36791_6_gram0.checkToFrom row36791Orientation.signs (fun _ => false) box36791_6_start = true := by
  decide +kernel

def box36791_6 : CoherenceTree 11 := .box box36791_6_gram0

theorem box36791_6_checked : box36791_6.withAngles row36791Pattern row36791Orientation.signs row36791Cuts
    (fun _ _ => false) (198946249656300, 199376114722296) = true := box36791_6_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
