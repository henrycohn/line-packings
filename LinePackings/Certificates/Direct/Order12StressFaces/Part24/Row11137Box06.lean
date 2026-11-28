module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11137_6_start : Option (Grid 12) := box11137_6_startRows.map Grid.ofRows
private theorem box11137_6_start_eq : (some (angleStart row11137Pattern row11137Cuts (206004498580110, 206373934487043))) = box11137_6_start := by decide +kernel

private def box11137_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_start.bind (run row11137Orientation.signs 19 0x4021a187b17581434381519751a365a8b3a895b7b3a793a753a7ba97a68493846384b184a083))).map Grid.toRows)
private def box11137_6_gram0_run0 : Option (Grid 12) := box11137_6_gram0_run0Rows.map Grid.ofRows
private theorem box11137_6_gram0_run0_eq : (box11137_6_start.bind (run row11137Orientation.signs 19 0x4021a187b17581434381519751a365a8b3a895b7b3a793a753a7ba97a68493846384b184a083)) = box11137_6_gram0_run0 := by decide +kernel

private theorem box11137_6_gram0_run : box11137_6_start.bind (run row11137Orientation.signs 19 0x4021a187b17581434381519751a365a8b3a895b7b3a793a753a7ba97a68493846384b184a083) = box11137_6_gram0_run0 :=
  box11137_6_gram0_run0_eq

private def box11137_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram0_run0 0 0 1 10 (99601173584785) false).map Grid.toRows)
private def box11137_6_gram0_left : Option (Grid 12) := box11137_6_gram0_leftRows.map Grid.ofRows
private theorem box11137_6_gram0_left_eq : splitChild? row11137Orientation.signs box11137_6_gram0_run0 0 0 1 10 (99601173584785) false = box11137_6_gram0_left := by decide +kernel

private def box11137_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram0_run0 0 0 1 10 (99601173584785) true).map Grid.toRows)
private def box11137_6_gram0_right : Option (Grid 12) := box11137_6_gram0_rightRows.map Grid.ofRows
private theorem box11137_6_gram0_right_eq : splitChild? row11137Orientation.signs box11137_6_gram0_run0 0 0 1 10 (99601173584785) true = box11137_6_gram0_right := by decide +kernel

private def box11137_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram0_left.bind (run row11137Orientation.signs 32 0x421040b8b496217672b5b0a5b694ba93b493a0937183b243814393a143a1b4814381b67190418431a031803140314310321075a950a9b3a893a7ba97b1975097b17561a4b194a964a16491a381a371a390a370a3814340a1a671a6419041a0314021214093a781a75197438661a4a964a16471a363a140a1a671a641a03191a461a4a964a16471a3a671a641))).map Grid.toRows)
private def box11137_6_gram1_run0 : Option (Grid 12) := box11137_6_gram1_run0Rows.map Grid.ofRows
private theorem box11137_6_gram1_run0_eq : (box11137_6_gram0_left.bind (run row11137Orientation.signs 32 0x421040b8b496217672b5b0a5b694ba93b493a0937183b243814393a143a1b4814381b67190418431a031803140314310321075a950a9b3a893a7ba97b1975097b17561a4b194a964a16491a381a371a390a370a3814340a1a671a6419041a0314021214093a781a75197438661a4a964a16471a363a140a1a671a641a03191a461a4a964a16471a3a671a641)) = box11137_6_gram1_run0 := by decide +kernel

private def box11137_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram1_run0.bind (run row11137Orientation.signs 32 0x421040b8b496217672b5b0a5b694ba93b493a0937183b243814393a143a1b4814381b67190418431a031803140314310321075a950a9b3a893a7ba97b1975097b17561a4b194a964a16491a3))).map Grid.toRows)
private def box11137_6_gram1_run32 : Option (Grid 12) := box11137_6_gram1_run32Rows.map Grid.ofRows
private theorem box11137_6_gram1_run32_eq : (box11137_6_gram1_run0.bind (run row11137Orientation.signs 32 0x421040b8b496217672b5b0a5b694ba93b493a0937183b243814393a143a1b4814381b67190418431a031803140314310321075a950a9b3a893a7ba97b1975097b17561a4b194a964a16491a3)) = box11137_6_gram1_run32 := by decide +kernel

private def box11137_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram1_run32.bind (run row11137Orientation.signs 6 0x421040b8b496217672b5b0a5))).map Grid.toRows)
private def box11137_6_gram1_run64 : Option (Grid 12) := box11137_6_gram1_run64Rows.map Grid.ofRows
private theorem box11137_6_gram1_run64_eq : (box11137_6_gram1_run32.bind (run row11137Orientation.signs 6 0x421040b8b496217672b5b0a5)) = box11137_6_gram1_run64 := by decide +kernel

private theorem box11137_6_gram1_run : box11137_6_gram0_left.bind (run row11137Orientation.signs 70 0x421040b8b496217672b5b0a5b694ba93b493a0937183b243814393a143a1b4814381b67190418431a031803140314310321075a950a9b3a893a7ba97b1975097b17561a4b194a964a16491a381a371a390a370a3814340a1a671a6419041a0314021214093a781a75197438661a4a964a16471a363a140a1a671a641a03191a461a4a964a16471a3a671a641) = box11137_6_gram1_run64 :=
  run_from_eq row11137Orientation.signs 32 38 0x421040b8b496217672b5b0a5b694ba93b493a0937183b243814393a143a1b4814381b67190418431a031803140314310321075a950a9b3a893a7ba97b1975097b17561a4b194a964a16491a381a371a390a370a3814340a1a671a6419041a0314021214093a781a75197438661a4a964a16471a363a140a1a671a641a03191a461a4a964a16471a3a671a641 box11137_6_gram1_run0_eq (run_from_eq row11137Orientation.signs 32 6 0x421040b8b496217672b5b0a5b694ba93b493a0937183b243814393a143a1b4814381b67190418431a031803140314310321075a950a9b3a893a7ba97b1975097b17561a4b194a964a16491a3 box11137_6_gram1_run32_eq (box11137_6_gram1_run64_eq))

def box11137_6_gram1 : Tree 12 := .close 70 0x421040b8b496217672b5b0a5b694ba93b493a0937183b243814393a143a1b4814381b67190418431a031803140314310321075a950a9b3a893a7ba97b1975097b17561a4b194a964a16491a381a371a390a370a3814340a1a671a6419041a0314021214093a781a75197438661a4a964a16471a363a140a1a671a641a03191a461a4a964a16471a3a671a641
private theorem box11137_6_gram1_checked : box11137_6_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_6_gram1_run (by decide +kernel)

private def box11137_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram0_right.bind (run row11137Orientation.signs 6 0x72a3321090412140408181a3))).map Grid.toRows)
private def box11137_6_gram2_run0 : Option (Grid 12) := box11137_6_gram2_run0Rows.map Grid.ofRows
private theorem box11137_6_gram2_run0_eq : (box11137_6_gram0_right.bind (run row11137Orientation.signs 6 0x72a3321090412140408181a3)) = box11137_6_gram2_run0 := by decide +kernel

private theorem box11137_6_gram2_run : box11137_6_gram0_right.bind (run row11137Orientation.signs 6 0x72a3321090412140408181a3) = box11137_6_gram2_run0 :=
  box11137_6_gram2_run0_eq

private def box11137_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram2_run0 0 0 1 10 (134961663671688) false).map Grid.toRows)
private def box11137_6_gram2_left : Option (Grid 12) := box11137_6_gram2_leftRows.map Grid.ofRows
private theorem box11137_6_gram2_left_eq : splitChild? row11137Orientation.signs box11137_6_gram2_run0 0 0 1 10 (134961663671688) false = box11137_6_gram2_left := by decide +kernel

private def box11137_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram2_run0 0 0 1 10 (134961663671688) true).map Grid.toRows)
private def box11137_6_gram2_right : Option (Grid 12) := box11137_6_gram2_rightRows.map Grid.ofRows
private theorem box11137_6_gram2_right_eq : splitChild? row11137Orientation.signs box11137_6_gram2_run0 0 0 1 10 (134961663671688) true = box11137_6_gram2_right := by decide +kernel

private def box11137_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram2_left.bind (run row11137Orientation.signs 2 0x51a991a4))).map Grid.toRows)
private def box11137_6_gram3_run0 : Option (Grid 12) := box11137_6_gram3_run0Rows.map Grid.ofRows
private theorem box11137_6_gram3_run0_eq : (box11137_6_gram2_left.bind (run row11137Orientation.signs 2 0x51a991a4)) = box11137_6_gram3_run0 := by decide +kernel

private theorem box11137_6_gram3_run : box11137_6_gram2_left.bind (run row11137Orientation.signs 2 0x51a991a4) = box11137_6_gram3_run0 :=
  box11137_6_gram3_run0_eq

private def box11137_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram3_run0 0 0 1 10 (117281418628236) false).map Grid.toRows)
private def box11137_6_gram3_left : Option (Grid 12) := box11137_6_gram3_leftRows.map Grid.ofRows
private theorem box11137_6_gram3_left_eq : splitChild? row11137Orientation.signs box11137_6_gram3_run0 0 0 1 10 (117281418628236) false = box11137_6_gram3_left := by decide +kernel

private def box11137_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram3_run0 0 0 1 10 (117281418628236) true).map Grid.toRows)
private def box11137_6_gram3_right : Option (Grid 12) := box11137_6_gram3_rightRows.map Grid.ofRows
private theorem box11137_6_gram3_right_eq : splitChild? row11137Orientation.signs box11137_6_gram3_run0 0 0 1 10 (117281418628236) true = box11137_6_gram3_right := by decide +kernel

private def box11137_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram3_left.bind (run row11137Orientation.signs 11 0x506250a160818671657151a081a7519771a350a1a031))).map Grid.toRows)
private def box11137_6_gram4_run0 : Option (Grid 12) := box11137_6_gram4_run0Rows.map Grid.ofRows
private theorem box11137_6_gram4_run0_eq : (box11137_6_gram3_left.bind (run row11137Orientation.signs 11 0x506250a160818671657151a081a7519771a350a1a031)) = box11137_6_gram4_run0 := by decide +kernel

private theorem box11137_6_gram4_run : box11137_6_gram3_left.bind (run row11137Orientation.signs 11 0x506250a160818671657151a081a7519771a350a1a031) = box11137_6_gram4_run0 :=
  box11137_6_gram4_run0_eq

def box11137_6_gram4 : Tree 12 := .close 11 0x506250a160818671657151a081a7519771a350a1a031
private theorem box11137_6_gram4_checked : box11137_6_gram4.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11137_6_gram4_run (by decide +kernel)

private def box11137_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram3_right.bind (run row11137Orientation.signs 3 0x7481408181a3))).map Grid.toRows)
private def box11137_6_gram5_run0 : Option (Grid 12) := box11137_6_gram5_run0Rows.map Grid.ofRows
private theorem box11137_6_gram5_run0_eq : (box11137_6_gram3_right.bind (run row11137Orientation.signs 3 0x7481408181a3)) = box11137_6_gram5_run0 := by decide +kernel

private theorem box11137_6_gram5_run : box11137_6_gram3_right.bind (run row11137Orientation.signs 3 0x7481408181a3) = box11137_6_gram5_run0 :=
  box11137_6_gram5_run0_eq

private def box11137_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram5_run0 0 0 1 10 (126121541149962) false).map Grid.toRows)
private def box11137_6_gram5_left : Option (Grid 12) := box11137_6_gram5_leftRows.map Grid.ofRows
private theorem box11137_6_gram5_left_eq : splitChild? row11137Orientation.signs box11137_6_gram5_run0 0 0 1 10 (126121541149962) false = box11137_6_gram5_left := by decide +kernel

private def box11137_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram5_run0 0 0 1 10 (126121541149962) true).map Grid.toRows)
private def box11137_6_gram5_right : Option (Grid 12) := box11137_6_gram5_rightRows.map Grid.ofRows
private theorem box11137_6_gram5_right_eq : splitChild? row11137Orientation.signs box11137_6_gram5_run0 0 0 1 10 (126121541149962) true = box11137_6_gram5_right := by decide +kernel

private def box11137_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram5_left.bind (run row11137Orientation.signs 17 0x32103276217672b5b2a5638484a3b243a24343a1438186713240b4a781a771a343a1))).map Grid.toRows)
private def box11137_6_gram6_run0 : Option (Grid 12) := box11137_6_gram6_run0Rows.map Grid.ofRows
private theorem box11137_6_gram6_run0_eq : (box11137_6_gram5_left.bind (run row11137Orientation.signs 17 0x32103276217672b5b2a5638484a3b243a24343a1438186713240b4a781a771a343a1)) = box11137_6_gram6_run0 := by decide +kernel

private theorem box11137_6_gram6_run : box11137_6_gram5_left.bind (run row11137Orientation.signs 17 0x32103276217672b5b2a5638484a3b243a24343a1438186713240b4a781a771a343a1) = box11137_6_gram6_run0 :=
  box11137_6_gram6_run0_eq

def box11137_6_gram6 : Tree 12 := .close 17 0x32103276217672b5b2a5638484a3b243a24343a1438186713240b4a781a771a343a1
private theorem box11137_6_gram6_checked : box11137_6_gram6.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11137_6_gram6_run (by decide +kernel)

private def box11137_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram5_right.bind (run row11137Orientation.signs 18 0xb496b694b496b694b496b69421303240b496b6814081867163a761a4b1a381a343a1a671))).map Grid.toRows)
private def box11137_6_gram7_run0 : Option (Grid 12) := box11137_6_gram7_run0Rows.map Grid.ofRows
private theorem box11137_6_gram7_run0_eq : (box11137_6_gram5_right.bind (run row11137Orientation.signs 18 0xb496b694b496b694b496b69421303240b496b6814081867163a761a4b1a381a343a1a671)) = box11137_6_gram7_run0 := by decide +kernel

private theorem box11137_6_gram7_run : box11137_6_gram5_right.bind (run row11137Orientation.signs 18 0xb496b694b496b694b496b69421303240b496b6814081867163a761a4b1a381a343a1a671) = box11137_6_gram7_run0 :=
  box11137_6_gram7_run0_eq

private def box11137_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram7_run0 0 0 1 10 (130541602410825) false).map Grid.toRows)
private def box11137_6_gram7_left : Option (Grid 12) := box11137_6_gram7_leftRows.map Grid.ofRows
private theorem box11137_6_gram7_left_eq : splitChild? row11137Orientation.signs box11137_6_gram7_run0 0 0 1 10 (130541602410825) false = box11137_6_gram7_left := by decide +kernel

private def box11137_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram7_run0 0 0 1 10 (130541602410825) true).map Grid.toRows)
private def box11137_6_gram7_right : Option (Grid 12) := box11137_6_gram7_rightRows.map Grid.ofRows
private theorem box11137_6_gram7_right_eq : splitChild? row11137Orientation.signs box11137_6_gram7_run0 0 0 1 10 (130541602410825) true = box11137_6_gram7_right := by decide +kernel

private def box11137_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram7_left.bind (run row11137Orientation.signs 12 0xb496b694b496b694b496b67565325362324091a4b69443a1))).map Grid.toRows)
private def box11137_6_gram8_run0 : Option (Grid 12) := box11137_6_gram8_run0Rows.map Grid.ofRows
private theorem box11137_6_gram8_run0_eq : (box11137_6_gram7_left.bind (run row11137Orientation.signs 12 0xb496b694b496b694b496b67565325362324091a4b69443a1)) = box11137_6_gram8_run0 := by decide +kernel

private theorem box11137_6_gram8_run : box11137_6_gram7_left.bind (run row11137Orientation.signs 12 0xb496b694b496b694b496b67565325362324091a4b69443a1) = box11137_6_gram8_run0 :=
  box11137_6_gram8_run0_eq

private def box11137_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram8_run0 0 0 1 10 (128331571780393) false).map Grid.toRows)
private def box11137_6_gram8_left : Option (Grid 12) := box11137_6_gram8_leftRows.map Grid.ofRows
private theorem box11137_6_gram8_left_eq : splitChild? row11137Orientation.signs box11137_6_gram8_run0 0 0 1 10 (128331571780393) false = box11137_6_gram8_left := by decide +kernel

private def box11137_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram8_run0 0 0 1 10 (128331571780393) true).map Grid.toRows)
private def box11137_6_gram8_right : Option (Grid 12) := box11137_6_gram8_rightRows.map Grid.ofRows
private theorem box11137_6_gram8_right_eq : splitChild? row11137Orientation.signs box11137_6_gram8_run0 0 0 1 10 (128331571780393) true = box11137_6_gram8_right := by decide +kernel

private def box11137_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram8_left.bind (run row11137Orientation.signs 28 0xb496a2b5b694b496b694b49651a4b694b496b675b6949164b243506265326081867163a7b4965496b67561a453626532a671324071a343a1))).map Grid.toRows)
private def box11137_6_gram9_run0 : Option (Grid 12) := box11137_6_gram9_run0Rows.map Grid.ofRows
private theorem box11137_6_gram9_run0_eq : (box11137_6_gram8_left.bind (run row11137Orientation.signs 28 0xb496a2b5b694b496b694b49651a4b694b496b675b6949164b243506265326081867163a7b4965496b67561a453626532a671324071a343a1)) = box11137_6_gram9_run0 := by decide +kernel

private theorem box11137_6_gram9_run : box11137_6_gram8_left.bind (run row11137Orientation.signs 28 0xb496a2b5b694b496b694b49651a4b694b496b675b6949164b243506265326081867163a7b4965496b67561a453626532a671324071a343a1) = box11137_6_gram9_run0 :=
  box11137_6_gram9_run0_eq

private def box11137_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram9_run0 0 0 0 10 (25455399134712) false).map Grid.toRows)
private def box11137_6_gram9_left : Option (Grid 12) := box11137_6_gram9_leftRows.map Grid.ofRows
private theorem box11137_6_gram9_left_eq : splitChild? row11137Orientation.signs box11137_6_gram9_run0 0 0 0 10 (25455399134712) false = box11137_6_gram9_left := by decide +kernel

private def box11137_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_6_gram9_run0 0 0 0 10 (25455399134712) true).map Grid.toRows)
private def box11137_6_gram9_right : Option (Grid 12) := box11137_6_gram9_rightRows.map Grid.ofRows
private theorem box11137_6_gram9_right_eq : splitChild? row11137Orientation.signs box11137_6_gram9_run0 0 0 0 10 (25455399134712) true = box11137_6_gram9_right := by decide +kernel

private def box11137_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram9_left.bind (run row11137Orientation.signs 13 0x40b8b497b0a5976484a374a38043504350a243a140a1a03143a0))).map Grid.toRows)
private def box11137_6_gram10_run0 : Option (Grid 12) := box11137_6_gram10_run0Rows.map Grid.ofRows
private theorem box11137_6_gram10_run0_eq : (box11137_6_gram9_left.bind (run row11137Orientation.signs 13 0x40b8b497b0a5976484a374a38043504350a243a140a1a03143a0)) = box11137_6_gram10_run0 := by decide +kernel

private theorem box11137_6_gram10_run : box11137_6_gram9_left.bind (run row11137Orientation.signs 13 0x40b8b497b0a5976484a374a38043504350a243a140a1a03143a0) = box11137_6_gram10_run0 :=
  box11137_6_gram10_run0_eq

def box11137_6_gram10 : Tree 12 := .close 13 0x40b8b497b0a5976484a374a38043504350a243a140a1a03143a0
private theorem box11137_6_gram10_checked : box11137_6_gram10.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box11137_6_gram10_run (by decide +kernel)

private def box11137_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram9_right.bind (run row11137Orientation.signs 15 0xa520a21050a92176a2b572b590a5a095b2439062605292a190a150a1a031))).map Grid.toRows)
private def box11137_6_gram11_run0 : Option (Grid 12) := box11137_6_gram11_run0Rows.map Grid.ofRows
private theorem box11137_6_gram11_run0_eq : (box11137_6_gram9_right.bind (run row11137Orientation.signs 15 0xa520a21050a92176a2b572b590a5a095b2439062605292a190a150a1a031)) = box11137_6_gram11_run0 := by decide +kernel

private theorem box11137_6_gram11_run : box11137_6_gram9_right.bind (run row11137Orientation.signs 15 0xa520a21050a92176a2b572b590a5a095b2439062605292a190a150a1a031) = box11137_6_gram11_run0 :=
  box11137_6_gram11_run0_eq

def box11137_6_gram11 : Tree 12 := .close 15 0xa520a21050a92176a2b572b590a5a095b2439062605292a190a150a1a031
private theorem box11137_6_gram11_checked : box11137_6_gram11.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11137_6_gram11_run (by decide +kernel)

def box11137_6_gram9 : Tree 12 := .split 28 0xb496a2b5b694b496b694b49651a4b694b496b675b6949164b243506265326081867163a7b4965496b67561a453626532a671324071a343a1 0 10 (25455399134712) box11137_6_gram10 box11137_6_gram11
private theorem box11137_6_gram9_checked : box11137_6_gram9.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box11137_6_gram9_run box11137_6_gram9_left_eq box11137_6_gram9_right_eq box11137_6_gram10_checked box11137_6_gram11_checked

private def box11137_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram8_right.bind (run row11137Orientation.signs 32 0xa3b2ba82ba32ba8082103210a2b582b582a521a4b2a3ba83b052b34250a1a2b551a4b2a3ba83b3423210b497b4965496a2b5b694a0738073b24370625062b34265326081b67186712130321063a7b197b496217672b561a4b6949164b183b2435362b6817481a671867132402130b49661a4b69474a3b1a381a371a370a343a140a1a671a041a031))).map Grid.toRows)
private def box11137_6_gram12_run0 : Option (Grid 12) := box11137_6_gram12_run0Rows.map Grid.ofRows
private theorem box11137_6_gram12_run0_eq : (box11137_6_gram8_right.bind (run row11137Orientation.signs 32 0xa3b2ba82ba32ba8082103210a2b582b582a521a4b2a3ba83b052b34250a1a2b551a4b2a3ba83b3423210b497b4965496a2b5b694a0738073b24370625062b34265326081b67186712130321063a7b197b496217672b561a4b6949164b183b2435362b6817481a671867132402130b49661a4b69474a3b1a381a371a370a343a140a1a671a041a031)) = box11137_6_gram12_run0 := by decide +kernel

private def box11137_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram12_run0.bind (run row11137Orientation.signs 32 0xa3b2ba82ba32ba8082103210a2b582b582a521a4b2a3ba83b052b34250a1a2b551a4b2a3ba83b3423210b497b4965496a2b5b694a0738073b24370625062b34265326081b6718671))).map Grid.toRows)
private def box11137_6_gram12_run32 : Option (Grid 12) := box11137_6_gram12_run32Rows.map Grid.ofRows
private theorem box11137_6_gram12_run32_eq : (box11137_6_gram12_run0.bind (run row11137Orientation.signs 32 0xa3b2ba82ba32ba8082103210a2b582b582a521a4b2a3ba83b052b34250a1a2b551a4b2a3ba83b3423210b497b4965496a2b5b694a0738073b24370625062b34265326081b6718671)) = box11137_6_gram12_run32 := by decide +kernel

private def box11137_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram12_run32.bind (run row11137Orientation.signs 4 0xa3b2ba82ba32ba80))).map Grid.toRows)
private def box11137_6_gram12_run64 : Option (Grid 12) := box11137_6_gram12_run64Rows.map Grid.ofRows
private theorem box11137_6_gram12_run64_eq : (box11137_6_gram12_run32.bind (run row11137Orientation.signs 4 0xa3b2ba82ba32ba80)) = box11137_6_gram12_run64 := by decide +kernel

private theorem box11137_6_gram12_run : box11137_6_gram8_right.bind (run row11137Orientation.signs 68 0xa3b2ba82ba32ba8082103210a2b582b582a521a4b2a3ba83b052b34250a1a2b551a4b2a3ba83b3423210b497b4965496a2b5b694a0738073b24370625062b34265326081b67186712130321063a7b197b496217672b561a4b6949164b183b2435362b6817481a671867132402130b49661a4b69474a3b1a381a371a370a343a140a1a671a041a031) = box11137_6_gram12_run64 :=
  run_from_eq row11137Orientation.signs 32 36 0xa3b2ba82ba32ba8082103210a2b582b582a521a4b2a3ba83b052b34250a1a2b551a4b2a3ba83b3423210b497b4965496a2b5b694a0738073b24370625062b34265326081b67186712130321063a7b197b496217672b561a4b6949164b183b2435362b6817481a671867132402130b49661a4b69474a3b1a381a371a370a343a140a1a671a041a031 box11137_6_gram12_run0_eq (run_from_eq row11137Orientation.signs 32 4 0xa3b2ba82ba32ba8082103210a2b582b582a521a4b2a3ba83b052b34250a1a2b551a4b2a3ba83b3423210b497b4965496a2b5b694a0738073b24370625062b34265326081b6718671 box11137_6_gram12_run32_eq (box11137_6_gram12_run64_eq))

def box11137_6_gram12 : Tree 12 := .close 68 0xa3b2ba82ba32ba8082103210a2b582b582a521a4b2a3ba83b052b34250a1a2b551a4b2a3ba83b3423210b497b4965496a2b5b694a0738073b24370625062b34265326081b67186712130321063a7b197b496217672b561a4b6949164b183b2435362b6817481a671867132402130b49661a4b69474a3b1a381a371a370a343a140a1a671a041a031
private theorem box11137_6_gram12_checked : box11137_6_gram12.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11137_6_gram12_run (by decide +kernel)

def box11137_6_gram8 : Tree 12 := .split 12 0xb496b694b496b694b496b67565325362324091a4b69443a1 1 10 (128331571780393) box11137_6_gram9 box11137_6_gram12
private theorem box11137_6_gram8_checked : box11137_6_gram8.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box11137_6_gram8_run box11137_6_gram8_left_eq box11137_6_gram8_right_eq box11137_6_gram9_checked box11137_6_gram12_checked

private def box11137_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram7_right.bind (run row11137Orientation.signs 32 0xa2b3ba83b3a2ba323210a2b521a4b2a3ba83a2535362b3426532213053203210b497b4962176a2b572b561a474a3b243b6817481a671867121303210217672b561a4b1a381a371a3b24343a1a671))).map Grid.toRows)
private def box11137_6_gram13_run0 : Option (Grid 12) := box11137_6_gram13_run0Rows.map Grid.ofRows
private theorem box11137_6_gram13_run0_eq : (box11137_6_gram7_right.bind (run row11137Orientation.signs 32 0xa2b3ba83b3a2ba323210a2b521a4b2a3ba83a2535362b3426532213053203210b497b4962176a2b572b561a474a3b243b6817481a671867121303210217672b561a4b1a381a371a3b24343a1a671)) = box11137_6_gram13_run0 := by decide +kernel

private def box11137_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram13_run0.bind (run row11137Orientation.signs 7 0xa2b3ba83b3a2ba323210a2b521a4))).map Grid.toRows)
private def box11137_6_gram13_run32 : Option (Grid 12) := box11137_6_gram13_run32Rows.map Grid.ofRows
private theorem box11137_6_gram13_run32_eq : (box11137_6_gram13_run0.bind (run row11137Orientation.signs 7 0xa2b3ba83b3a2ba323210a2b521a4)) = box11137_6_gram13_run32 := by decide +kernel

private theorem box11137_6_gram13_run : box11137_6_gram7_right.bind (run row11137Orientation.signs 39 0xa2b3ba83b3a2ba323210a2b521a4b2a3ba83a2535362b3426532213053203210b497b4962176a2b572b561a474a3b243b6817481a671867121303210217672b561a4b1a381a371a3b24343a1a671) = box11137_6_gram13_run32 :=
  run_from_eq row11137Orientation.signs 32 7 0xa2b3ba83b3a2ba323210a2b521a4b2a3ba83a2535362b3426532213053203210b497b4962176a2b572b561a474a3b243b6817481a671867121303210217672b561a4b1a381a371a3b24343a1a671 box11137_6_gram13_run0_eq (box11137_6_gram13_run32_eq)

def box11137_6_gram13 : Tree 12 := .close 39 0xa2b3ba83b3a2ba323210a2b521a4b2a3ba83a2535362b3426532213053203210b497b4962176a2b572b561a474a3b243b6817481a671867121303210217672b561a4b1a381a371a3b24343a1a671
private theorem box11137_6_gram13_checked : box11137_6_gram13.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11137_6_gram13_run (by decide +kernel)

def box11137_6_gram7 : Tree 12 := .split 18 0xb496b694b496b694b496b69421303240b496b6814081867163a761a4b1a381a343a1a671 1 10 (130541602410825) box11137_6_gram8 box11137_6_gram13
private theorem box11137_6_gram7_checked : box11137_6_gram7.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box11137_6_gram7_run box11137_6_gram7_left_eq box11137_6_gram7_right_eq box11137_6_gram8_checked box11137_6_gram13_checked

def box11137_6_gram5 : Tree 12 := .split 3 0x7481408181a3 1 10 (126121541149962) box11137_6_gram6 box11137_6_gram7
private theorem box11137_6_gram5_checked : box11137_6_gram5.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11137_6_gram5_run box11137_6_gram5_left_eq box11137_6_gram5_right_eq box11137_6_gram6_checked box11137_6_gram7_checked

def box11137_6_gram3 : Tree 12 := .split 2 0x51a991a4 1 10 (117281418628236) box11137_6_gram4 box11137_6_gram5
private theorem box11137_6_gram3_checked : box11137_6_gram3.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11137_6_gram3_run box11137_6_gram3_left_eq box11137_6_gram3_right_eq box11137_6_gram4_checked box11137_6_gram5_checked

private def box11137_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram2_right.bind (run row11137Orientation.signs 32 0x421040b8b496217672b5b694b052b6818671b24084b950a8b49661a49864b07380735062b052b68170816081408186718571b2717261b031a031214050a9a187b17561a4b1a381a371a351a390a370a340a1a671a041a031))).map Grid.toRows)
private def box11137_6_gram14_run0 : Option (Grid 12) := box11137_6_gram14_run0Rows.map Grid.ofRows
private theorem box11137_6_gram14_run0_eq : (box11137_6_gram2_right.bind (run row11137Orientation.signs 32 0x421040b8b496217672b5b694b052b6818671b24084b950a8b49661a49864b07380735062b052b68170816081408186718571b2717261b031a031214050a9a187b17561a4b1a381a371a351a390a370a340a1a671a041a031)) = box11137_6_gram14_run0 := by decide +kernel

private def box11137_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_6_gram14_run0.bind (run row11137Orientation.signs 12 0x421040b8b496217672b5b694b052b6818671b24084b950a8))).map Grid.toRows)
private def box11137_6_gram14_run32 : Option (Grid 12) := box11137_6_gram14_run32Rows.map Grid.ofRows
private theorem box11137_6_gram14_run32_eq : (box11137_6_gram14_run0.bind (run row11137Orientation.signs 12 0x421040b8b496217672b5b694b052b6818671b24084b950a8)) = box11137_6_gram14_run32 := by decide +kernel

private theorem box11137_6_gram14_run : box11137_6_gram2_right.bind (run row11137Orientation.signs 44 0x421040b8b496217672b5b694b052b6818671b24084b950a8b49661a49864b07380735062b052b68170816081408186718571b2717261b031a031214050a9a187b17561a4b1a381a371a351a390a370a340a1a671a041a031) = box11137_6_gram14_run32 :=
  run_from_eq row11137Orientation.signs 32 12 0x421040b8b496217672b5b694b052b6818671b24084b950a8b49661a49864b07380735062b052b68170816081408186718571b2717261b031a031214050a9a187b17561a4b1a381a371a351a390a370a340a1a671a041a031 box11137_6_gram14_run0_eq (box11137_6_gram14_run32_eq)

def box11137_6_gram14 : Tree 12 := .close 44 0x421040b8b496217672b5b694b052b6818671b24084b950a8b49661a49864b07380735062b052b68170816081408186718571b2717261b031a031214050a9a187b17561a4b1a381a371a351a390a370a340a1a671a041a031
private theorem box11137_6_gram14_checked : box11137_6_gram14.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box11137_6_gram14_run (by decide +kernel)

def box11137_6_gram2 : Tree 12 := .split 6 0x72a3321090412140408181a3 1 10 (134961663671688) box11137_6_gram3 box11137_6_gram14
private theorem box11137_6_gram2_checked : box11137_6_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11137_6_gram2_run box11137_6_gram2_left_eq box11137_6_gram2_right_eq box11137_6_gram3_checked box11137_6_gram14_checked

def box11137_6_gram0 : Tree 12 := .split 19 0x4021a187b17581434381519751a365a8b3a895b7b3a793a753a7ba97a68493846384b184a083 1 10 (99601173584785) box11137_6_gram1 box11137_6_gram2
private theorem box11137_6_gram0_checked : box11137_6_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_6_start = true :=
  Tree.checkToFrom_split_eq box11137_6_gram0_run box11137_6_gram0_left_eq box11137_6_gram0_right_eq box11137_6_gram1_checked box11137_6_gram2_checked

def box11137_6 : CoherenceTree 12 := .box box11137_6_gram0

theorem box11137_6_checked : box11137_6.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11137_6_gram0)
    box11137_6_start_eq box11137_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
