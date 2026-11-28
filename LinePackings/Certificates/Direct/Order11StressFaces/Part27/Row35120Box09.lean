module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

/-! # Gram checks for row 35120 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35120_9_start : Option (Grid 11) :=
  some (angleStart row35120Pattern row35120Cuts (198086519524310, 198516384590305))

def box35120_9_gram0 : Tree 11 := .split 29 0x9685865392536372528121803250768592838253a581758152817081218032507095738571859583918390838253528186518031503121303210 0 7 (113940655924291) (.close 14 0x92a6a295a25392a6a596a25352812180967060977685758182717190) (.close 10 0x9053509290729532529092a6a253a59696506072)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35120_9_gram0_checked : box35120_9_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_9_start = true := by
  decide +kernel

def box35120_9 : CoherenceTree 11 := .box box35120_9_gram0

theorem box35120_9_checked : box35120_9.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true := box35120_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
