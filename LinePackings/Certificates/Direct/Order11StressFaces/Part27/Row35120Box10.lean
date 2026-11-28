module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

/-! # Gram checks for row 35120 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35120_10_start : Option (Grid 11) :=
  some (angleStart row35120Pattern row35120Cuts (198516384590305, 199376114722296))

def box35120_10_gram0 : Tree 11 := .close 34 0xa153a592a1929532a2915290219092a696858653a2539253a1536372a5819281528121803250768573856385958392839183908382537581528186518031503121303210

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35120_10_gram0_checked : box35120_10_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_10_start = true := by
  decide +kernel

def box35120_10 : CoherenceTree 11 := .box box35120_10_gram0

theorem box35120_10_checked : box35120_10.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (198516384590305, 199376114722296) = true := box35120_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
