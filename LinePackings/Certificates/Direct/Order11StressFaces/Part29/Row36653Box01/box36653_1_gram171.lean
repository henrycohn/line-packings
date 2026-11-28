module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box01.Bounds

/-! # Gram checks for row 36653 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_1_gram171_run : box36653_1_gram101_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram101_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram101_right

private def box36653_1_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram101_right 0 0 0 5 (143241407212878) false).map Grid.toRows)
private def box36653_1_gram171_left : Option (Grid 11) := box36653_1_gram171_leftRows.map Grid.ofRows
private theorem box36653_1_gram171_left_eq : splitChild? row36653Orientation.signs box36653_1_gram101_right 0 0 0 5 (143241407212878) false = box36653_1_gram171_left := by decide +kernel

private def box36653_1_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram101_right 0 0 0 5 (143241407212878) true).map Grid.toRows)
private def box36653_1_gram171_right : Option (Grid 11) := box36653_1_gram171_rightRows.map Grid.ofRows
private theorem box36653_1_gram171_right_eq : splitChild? row36653Orientation.signs box36653_1_gram101_right 0 0 0 5 (143241407212878) true = box36653_1_gram171_right := by decide +kernel

private def box36653_1_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram171_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram172_run0 : Option (Grid 11) := box36653_1_gram172_run0Rows.map Grid.ofRows
private theorem box36653_1_gram172_run0_eq : (box36653_1_gram171_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram172_run0 := by decide +kernel

private theorem box36653_1_gram172_run : box36653_1_gram171_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram172_run0 :=
  box36653_1_gram172_run0_eq

private def box36653_1_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram172_run0 0 0 0 8 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram172_left : Option (Grid 11) := box36653_1_gram172_leftRows.map Grid.ofRows
private theorem box36653_1_gram172_left_eq : splitChild? row36653Orientation.signs box36653_1_gram172_run0 0 0 0 8 (39569293513950) false = box36653_1_gram172_left := by decide +kernel

private def box36653_1_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram172_run0 0 0 0 8 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram172_right : Option (Grid 11) := box36653_1_gram172_rightRows.map Grid.ofRows
private theorem box36653_1_gram172_right_eq : splitChild? row36653Orientation.signs box36653_1_gram172_run0 0 0 0 8 (39569293513950) true = box36653_1_gram172_right := by decide +kernel

private def box36653_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram172_left.bind (run row36653Orientation.signs 8 0xa052603253103210a2854081318082508150))).map Grid.toRows)
private def box36653_1_gram173_run0 : Option (Grid 11) := box36653_1_gram173_run0Rows.map Grid.ofRows
private theorem box36653_1_gram173_run0_eq : (box36653_1_gram172_left.bind (run row36653Orientation.signs 8 0xa052603253103210a2854081318082508150)) = box36653_1_gram173_run0 := by decide +kernel

private def box36653_1_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram173_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_1_gram173_run8 : Option (Grid 11) := box36653_1_gram173_run8Rows.map Grid.ofRows
private theorem box36653_1_gram173_run8_eq : (box36653_1_gram173_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_1_gram173_run8 := by decide +kernel

private theorem box36653_1_gram173_run : box36653_1_gram172_left.bind (run row36653Orientation.signs 9 0xa052603253103210a2854081318082508150) = box36653_1_gram173_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052603253103210a2854081318082508150 box36653_1_gram173_run0_eq (box36653_1_gram173_run8_eq)

private def box36653_1_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram173_run8 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram173_left : Option (Grid 11) := box36653_1_gram173_leftRows.map Grid.ofRows
private theorem box36653_1_gram173_left_eq : splitChild? row36653Orientation.signs box36653_1_gram173_run8 0 0 5 8 (-39569293513950) false = box36653_1_gram173_left := by decide +kernel

private def box36653_1_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram173_run8 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram173_right : Option (Grid 11) := box36653_1_gram173_rightRows.map Grid.ofRows
private theorem box36653_1_gram173_right_eq : splitChild? row36653Orientation.signs box36653_1_gram173_run8 0 0 5 8 (-39569293513950) true = box36653_1_gram173_right := by decide +kernel

private def box36653_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram173_left.bind (run row36653Orientation.signs 8 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a3654251405154806450a685608554a1405165805480a180652053a8a08560856582405154808250))).map Grid.toRows)
private def box36653_1_gram174_run0 : Option (Grid 11) := box36653_1_gram174_run0Rows.map Grid.ofRows
private theorem box36653_1_gram174_run0_eq : (box36653_1_gram173_left.bind (run row36653Orientation.signs 8 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a3654251405154806450a685608554a1405165805480a180652053a8a08560856582405154808250)) = box36653_1_gram174_run0 := by decide +kernel

private def box36653_1_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram174_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a3654251405154806450a685608554a1405165805480a180))).map Grid.toRows)
private def box36653_1_gram174_run8 : Option (Grid 11) := box36653_1_gram174_run8Rows.map Grid.ofRows
private theorem box36653_1_gram174_run8_eq : (box36653_1_gram174_run0.bind (run row36653Orientation.signs 8 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a3654251405154806450a685608554a1405165805480a180)) = box36653_1_gram174_run8 := by decide +kernel

private def box36653_1_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram174_run8.bind (run row36653Orientation.signs 8 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a365425140515480))).map Grid.toRows)
private def box36653_1_gram174_run16 : Option (Grid 11) := box36653_1_gram174_run16Rows.map Grid.ofRows
private theorem box36653_1_gram174_run16_eq : (box36653_1_gram174_run8.bind (run row36653Orientation.signs 8 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a365425140515480)) = box36653_1_gram174_run16 := by decide +kernel

private def box36653_1_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram174_run16.bind (run row36653Orientation.signs 8 0x5420541042864086608460326480642032104286316561846084653242514051548032508140))).map Grid.toRows)
private def box36653_1_gram174_run24 : Option (Grid 11) := box36653_1_gram174_run24Rows.map Grid.ofRows
private theorem box36653_1_gram174_run24_eq : (box36653_1_gram174_run16.bind (run row36653Orientation.signs 8 0x5420541042864086608460326480642032104286316561846084653242514051548032508140)) = box36653_1_gram174_run24 := by decide +kernel

private def box36653_1_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram174_run24.bind (run row36653Orientation.signs 8 0x54205410428640866084603264806420321042863165))).map Grid.toRows)
private def box36653_1_gram174_run32 : Option (Grid 11) := box36653_1_gram174_run32Rows.map Grid.ofRows
private theorem box36653_1_gram174_run32_eq : (box36653_1_gram174_run24.bind (run row36653Orientation.signs 8 0x54205410428640866084603264806420321042863165)) = box36653_1_gram174_run32 := by decide +kernel

private def box36653_1_gram174_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram174_run32.bind (run row36653Orientation.signs 3 0x542054104286))).map Grid.toRows)
private def box36653_1_gram174_run40 : Option (Grid 11) := box36653_1_gram174_run40Rows.map Grid.ofRows
private theorem box36653_1_gram174_run40_eq : (box36653_1_gram174_run32.bind (run row36653Orientation.signs 3 0x542054104286)) = box36653_1_gram174_run40 := by decide +kernel

private theorem box36653_1_gram174_run : box36653_1_gram173_left.bind (run row36653Orientation.signs 43 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a3654251405154806450a685608554a1405165805480a180652053a8a08560856582405154808250) = box36653_1_gram174_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a3654251405154806450a685608554a1405165805480a180652053a8a08560856582405154808250 box36653_1_gram174_run0_eq (run_from_eq row36653Orientation.signs 8 27 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a3654251405154806450a685608554a1405165805480a180 box36653_1_gram174_run8_eq (run_from_eq row36653Orientation.signs 8 19 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a365425140515480 box36653_1_gram174_run16_eq (run_from_eq row36653Orientation.signs 8 11 0x5420541042864086608460326480642032104286316561846084653242514051548032508140 box36653_1_gram174_run24_eq (run_from_eq row36653Orientation.signs 8 3 0x54205410428640866084603264806420321042863165 box36653_1_gram174_run32_eq (box36653_1_gram174_run40_eq)))))

def box36653_1_gram174 : Tree 11 := .close 43 0x54205410428640866084603264806420321042863165618460846532425140515480325081406420612053a84286a3654251405154806450a685608554a1405165805480a180652053a8a08560856582405154808250
private theorem box36653_1_gram174_checked : box36653_1_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram173_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram174_run (by decide +kernel)

private def box36653_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram173_right.bind (run row36653Orientation.signs 8 0x8460642042864086826580656084425140515480645065206085603254a140515480a1806520321060856582408131808150))).map Grid.toRows)
private def box36653_1_gram175_run0 : Option (Grid 11) := box36653_1_gram175_run0Rows.map Grid.ofRows
private theorem box36653_1_gram175_run0_eq : (box36653_1_gram173_right.bind (run row36653Orientation.signs 8 0x8460642042864086826580656084425140515480645065206085603254a140515480a1806520321060856582408131808150)) = box36653_1_gram175_run0 := by decide +kernel

private def box36653_1_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram175_run0.bind (run row36653Orientation.signs 8 0x8460642042864086826580656084425140515480645065206085603254a140515480))).map Grid.toRows)
private def box36653_1_gram175_run8 : Option (Grid 11) := box36653_1_gram175_run8Rows.map Grid.ofRows
private theorem box36653_1_gram175_run8_eq : (box36653_1_gram175_run0.bind (run row36653Orientation.signs 8 0x8460642042864086826580656084425140515480645065206085603254a140515480)) = box36653_1_gram175_run8 := by decide +kernel

private def box36653_1_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram175_run8.bind (run row36653Orientation.signs 8 0x846064204286408682658065608442514051))).map Grid.toRows)
private def box36653_1_gram175_run16 : Option (Grid 11) := box36653_1_gram175_run16Rows.map Grid.ofRows
private theorem box36653_1_gram175_run16_eq : (box36653_1_gram175_run8.bind (run row36653Orientation.signs 8 0x846064204286408682658065608442514051)) = box36653_1_gram175_run16 := by decide +kernel

private def box36653_1_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram175_run16.bind (run row36653Orientation.signs 1 0x8460))).map Grid.toRows)
private def box36653_1_gram175_run24 : Option (Grid 11) := box36653_1_gram175_run24Rows.map Grid.ofRows
private theorem box36653_1_gram175_run24_eq : (box36653_1_gram175_run16.bind (run row36653Orientation.signs 1 0x8460)) = box36653_1_gram175_run24 := by decide +kernel

private theorem box36653_1_gram175_run : box36653_1_gram173_right.bind (run row36653Orientation.signs 25 0x8460642042864086826580656084425140515480645065206085603254a140515480a1806520321060856582408131808150) = box36653_1_gram175_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x8460642042864086826580656084425140515480645065206085603254a140515480a1806520321060856582408131808150 box36653_1_gram175_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x8460642042864086826580656084425140515480645065206085603254a140515480 box36653_1_gram175_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x846064204286408682658065608442514051 box36653_1_gram175_run16_eq (box36653_1_gram175_run24_eq)))

def box36653_1_gram175 : Tree 11 := .close 25 0x8460642042864086826580656084425140515480645065206085603254a140515480a1806520321060856582408131808150
private theorem box36653_1_gram175_checked : box36653_1_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram173_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram175_run (by decide +kernel)

def box36653_1_gram173 : Tree 11 := .split 9 0xa052603253103210a2854081318082508150 5 8 (-39569293513950) box36653_1_gram174 box36653_1_gram175
private theorem box36653_1_gram173_checked : box36653_1_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram172_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram173_run box36653_1_gram173_left_eq box36653_1_gram173_right_eq box36653_1_gram174_checked box36653_1_gram175_checked

private def box36653_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram172_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram176_run0 : Option (Grid 11) := box36653_1_gram176_run0Rows.map Grid.ofRows
private theorem box36653_1_gram176_run0_eq : (box36653_1_gram172_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram176_run0 := by decide +kernel

private theorem box36653_1_gram176_run : box36653_1_gram172_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram176_run0 :=
  box36653_1_gram176_run0_eq

private def box36653_1_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram176_run0 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram176_left : Option (Grid 11) := box36653_1_gram176_leftRows.map Grid.ofRows
private theorem box36653_1_gram176_left_eq : splitChild? row36653Orientation.signs box36653_1_gram176_run0 0 0 5 8 (-39569293513950) false = box36653_1_gram176_left := by decide +kernel

private def box36653_1_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram176_run0 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram176_right : Option (Grid 11) := box36653_1_gram176_rightRows.map Grid.ofRows
private theorem box36653_1_gram176_right_eq : splitChild? row36653Orientation.signs box36653_1_gram176_run0 0 0 5 8 (-39569293513950) true = box36653_1_gram176_right := by decide +kernel

private theorem box36653_1_gram177_run : box36653_1_gram176_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram176_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram176_left

private def box36653_1_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram176_left 0 0 0 5 (117323378788146) false).map Grid.toRows)
private def box36653_1_gram177_left : Option (Grid 11) := box36653_1_gram177_leftRows.map Grid.ofRows
private theorem box36653_1_gram177_left_eq : splitChild? row36653Orientation.signs box36653_1_gram176_left 0 0 0 5 (117323378788146) false = box36653_1_gram177_left := by decide +kernel

private def box36653_1_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram176_left 0 0 0 5 (117323378788146) true).map Grid.toRows)
private def box36653_1_gram177_right : Option (Grid 11) := box36653_1_gram177_rightRows.map Grid.ofRows
private theorem box36653_1_gram177_right_eq : splitChild? row36653Orientation.signs box36653_1_gram176_left 0 0 0 5 (117323378788146) true = box36653_1_gram177_right := by decide +kernel

private def box36653_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram177_left.bind (run row36653Orientation.signs 8 0x5310a085a052a2853180825081502150))).map Grid.toRows)
private def box36653_1_gram178_run0 : Option (Grid 11) := box36653_1_gram178_run0Rows.map Grid.ofRows
private theorem box36653_1_gram178_run0_eq : (box36653_1_gram177_left.bind (run row36653Orientation.signs 8 0x5310a085a052a2853180825081502150)) = box36653_1_gram178_run0 := by decide +kernel

private theorem box36653_1_gram178_run : box36653_1_gram177_left.bind (run row36653Orientation.signs 8 0x5310a085a052a2853180825081502150) = box36653_1_gram178_run0 :=
  box36653_1_gram178_run0_eq

private def box36653_1_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram178_run0 0 0 0 8 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram178_left : Option (Grid 11) := box36653_1_gram178_leftRows.map Grid.ofRows
private theorem box36653_1_gram178_left_eq : splitChild? row36653Orientation.signs box36653_1_gram178_run0 0 0 0 8 (65487321938682) false = box36653_1_gram178_left := by decide +kernel

private def box36653_1_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram178_run0 0 0 0 8 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram178_right : Option (Grid 11) := box36653_1_gram178_rightRows.map Grid.ofRows
private theorem box36653_1_gram178_right_eq : splitChild? row36653Orientation.signs box36653_1_gram178_run0 0 0 0 8 (65487321938682) true = box36653_1_gram178_right := by decide +kernel

private def box36653_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram178_left.bind (run row36653Orientation.signs 8 0x4083436264324251405154a0a480438032502150321064a853a850a880a5a685a083658254a140515480a3805380a18031808250))).map Grid.toRows)
private def box36653_1_gram179_run0 : Option (Grid 11) := box36653_1_gram179_run0Rows.map Grid.ofRows
private theorem box36653_1_gram179_run0_eq : (box36653_1_gram178_left.bind (run row36653Orientation.signs 8 0x4083436264324251405154a0a480438032502150321064a853a850a880a5a685a083658254a140515480a3805380a18031808250)) = box36653_1_gram179_run0 := by decide +kernel

private def box36653_1_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram179_run0.bind (run row36653Orientation.signs 8 0x4083436264324251405154a0a480438032502150321064a853a850a880a5a685a0836582))).map Grid.toRows)
private def box36653_1_gram179_run8 : Option (Grid 11) := box36653_1_gram179_run8Rows.map Grid.ofRows
private theorem box36653_1_gram179_run8_eq : (box36653_1_gram179_run0.bind (run row36653Orientation.signs 8 0x4083436264324251405154a0a480438032502150321064a853a850a880a5a685a0836582)) = box36653_1_gram179_run8 := by decide +kernel

private def box36653_1_gram179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram179_run8.bind (run row36653Orientation.signs 8 0x4083436264324251405154a0a480438032502150))).map Grid.toRows)
private def box36653_1_gram179_run16 : Option (Grid 11) := box36653_1_gram179_run16Rows.map Grid.ofRows
private theorem box36653_1_gram179_run16_eq : (box36653_1_gram179_run8.bind (run row36653Orientation.signs 8 0x4083436264324251405154a0a480438032502150)) = box36653_1_gram179_run16 := by decide +kernel

private def box36653_1_gram179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram179_run16.bind (run row36653Orientation.signs 2 0x40834362))).map Grid.toRows)
private def box36653_1_gram179_run24 : Option (Grid 11) := box36653_1_gram179_run24Rows.map Grid.ofRows
private theorem box36653_1_gram179_run24_eq : (box36653_1_gram179_run16.bind (run row36653Orientation.signs 2 0x40834362)) = box36653_1_gram179_run24 := by decide +kernel

private theorem box36653_1_gram179_run : box36653_1_gram178_left.bind (run row36653Orientation.signs 26 0x4083436264324251405154a0a480438032502150321064a853a850a880a5a685a083658254a140515480a3805380a18031808250) = box36653_1_gram179_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x4083436264324251405154a0a480438032502150321064a853a850a880a5a685a083658254a140515480a3805380a18031808250 box36653_1_gram179_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x4083436264324251405154a0a480438032502150321064a853a850a880a5a685a0836582 box36653_1_gram179_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4083436264324251405154a0a480438032502150 box36653_1_gram179_run16_eq (box36653_1_gram179_run24_eq)))

def box36653_1_gram179 : Tree 11 := .close 26 0x4083436264324251405154a0a480438032502150321064a853a850a880a5a685a083658254a140515480a3805380a18031808250
private theorem box36653_1_gram179_checked : box36653_1_gram179.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram178_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram179_run (by decide +kernel)

private def box36653_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram178_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380))).map Grid.toRows)
private def box36653_1_gram180_run0 : Option (Grid 11) := box36653_1_gram180_run0Rows.map Grid.ofRows
private theorem box36653_1_gram180_run0_eq : (box36653_1_gram178_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380)) = box36653_1_gram180_run0 := by decide +kernel

private theorem box36653_1_gram180_run : box36653_1_gram178_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380) = box36653_1_gram180_run0 :=
  box36653_1_gram180_run0_eq

def box36653_1_gram180 : Tree 11 := .close 7 0x853053a8a3844380405154805380
private theorem box36653_1_gram180_checked : box36653_1_gram180.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram178_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram180_run (by decide +kernel)

def box36653_1_gram178 : Tree 11 := .split 8 0x5310a085a052a2853180825081502150 0 8 (65487321938682) box36653_1_gram179 box36653_1_gram180
private theorem box36653_1_gram178_checked : box36653_1_gram178.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram177_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram178_run box36653_1_gram178_left_eq box36653_1_gram178_right_eq box36653_1_gram179_checked box36653_1_gram180_checked

private def box36653_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram177_right.bind (run row36653Orientation.signs 8 0x80535380853053a880a5a083a34040515480438040515480a052405154805310a2854051318082508150))).map Grid.toRows)
private def box36653_1_gram181_run0 : Option (Grid 11) := box36653_1_gram181_run0Rows.map Grid.ofRows
private theorem box36653_1_gram181_run0_eq : (box36653_1_gram177_right.bind (run row36653Orientation.signs 8 0x80535380853053a880a5a083a34040515480438040515480a052405154805310a2854051318082508150)) = box36653_1_gram181_run0 := by decide +kernel

private def box36653_1_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram181_run0.bind (run row36653Orientation.signs 8 0x80535380853053a880a5a083a34040515480438040515480a052))).map Grid.toRows)
private def box36653_1_gram181_run8 : Option (Grid 11) := box36653_1_gram181_run8Rows.map Grid.ofRows
private theorem box36653_1_gram181_run8_eq : (box36653_1_gram181_run0.bind (run row36653Orientation.signs 8 0x80535380853053a880a5a083a34040515480438040515480a052)) = box36653_1_gram181_run8 := by decide +kernel

private def box36653_1_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram181_run8.bind (run row36653Orientation.signs 5 0x80535380853053a880a5))).map Grid.toRows)
private def box36653_1_gram181_run16 : Option (Grid 11) := box36653_1_gram181_run16Rows.map Grid.ofRows
private theorem box36653_1_gram181_run16_eq : (box36653_1_gram181_run8.bind (run row36653Orientation.signs 5 0x80535380853053a880a5)) = box36653_1_gram181_run16 := by decide +kernel

private theorem box36653_1_gram181_run : box36653_1_gram177_right.bind (run row36653Orientation.signs 21 0x80535380853053a880a5a083a34040515480438040515480a052405154805310a2854051318082508150) = box36653_1_gram181_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x80535380853053a880a5a083a34040515480438040515480a052405154805310a2854051318082508150 box36653_1_gram181_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x80535380853053a880a5a083a34040515480438040515480a052 box36653_1_gram181_run8_eq (box36653_1_gram181_run16_eq))

def box36653_1_gram181 : Tree 11 := .close 21 0x80535380853053a880a5a083a34040515480438040515480a052405154805310a2854051318082508150
private theorem box36653_1_gram181_checked : box36653_1_gram181.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram177_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram181_run (by decide +kernel)

def box36653_1_gram177 : Tree 11 := .split 0 0x0 0 5 (117323378788146) box36653_1_gram178 box36653_1_gram181
private theorem box36653_1_gram177_checked : box36653_1_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram176_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram177_run box36653_1_gram177_left_eq box36653_1_gram177_right_eq box36653_1_gram178_checked box36653_1_gram181_checked

private def box36653_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram176_right.bind (run row36653Orientation.signs 8 0x421021a54263a152405254a14051a2403240a1405420a0834263a0526432438032404286a38464834251405154804380405154803210a2854081318082508150))).map Grid.toRows)
private def box36653_1_gram182_run0 : Option (Grid 11) := box36653_1_gram182_run0Rows.map Grid.ofRows
private theorem box36653_1_gram182_run0_eq : (box36653_1_gram176_right.bind (run row36653Orientation.signs 8 0x421021a54263a152405254a14051a2403240a1405420a0834263a0526432438032404286a38464834251405154804380405154803210a2854081318082508150)) = box36653_1_gram182_run0 := by decide +kernel

private def box36653_1_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram182_run0.bind (run row36653Orientation.signs 8 0x421021a54263a152405254a14051a2403240a1405420a0834263a0526432438032404286a38464834251405154804380))).map Grid.toRows)
private def box36653_1_gram182_run8 : Option (Grid 11) := box36653_1_gram182_run8Rows.map Grid.ofRows
private theorem box36653_1_gram182_run8_eq : (box36653_1_gram182_run0.bind (run row36653Orientation.signs 8 0x421021a54263a152405254a14051a2403240a1405420a0834263a0526432438032404286a38464834251405154804380)) = box36653_1_gram182_run8 := by decide +kernel

private def box36653_1_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram182_run8.bind (run row36653Orientation.signs 8 0x421021a54263a152405254a14051a2403240a1405420a0834263a05264324380))).map Grid.toRows)
private def box36653_1_gram182_run16 : Option (Grid 11) := box36653_1_gram182_run16Rows.map Grid.ofRows
private theorem box36653_1_gram182_run16_eq : (box36653_1_gram182_run8.bind (run row36653Orientation.signs 8 0x421021a54263a152405254a14051a2403240a1405420a0834263a05264324380)) = box36653_1_gram182_run16 := by decide +kernel

private def box36653_1_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram182_run16.bind (run row36653Orientation.signs 8 0x421021a54263a152405254a14051a240))).map Grid.toRows)
private def box36653_1_gram182_run24 : Option (Grid 11) := box36653_1_gram182_run24Rows.map Grid.ofRows
private theorem box36653_1_gram182_run24_eq : (box36653_1_gram182_run16.bind (run row36653Orientation.signs 8 0x421021a54263a152405254a14051a240)) = box36653_1_gram182_run24 := by decide +kernel

private theorem box36653_1_gram182_run : box36653_1_gram176_right.bind (run row36653Orientation.signs 32 0x421021a54263a152405254a14051a2403240a1405420a0834263a0526432438032404286a38464834251405154804380405154803210a2854081318082508150) = box36653_1_gram182_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x421021a54263a152405254a14051a2403240a1405420a0834263a0526432438032404286a38464834251405154804380405154803210a2854081318082508150 box36653_1_gram182_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x421021a54263a152405254a14051a2403240a1405420a0834263a0526432438032404286a38464834251405154804380 box36653_1_gram182_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x421021a54263a152405254a14051a2403240a1405420a0834263a05264324380 box36653_1_gram182_run16_eq (box36653_1_gram182_run24_eq)))

def box36653_1_gram182 : Tree 11 := .close 32 0x421021a54263a152405254a14051a2403240a1405420a0834263a0526432438032404286a38464834251405154804380405154803210a2854081318082508150
private theorem box36653_1_gram182_checked : box36653_1_gram182.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram176_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram182_run (by decide +kernel)

def box36653_1_gram176 : Tree 11 := .split 1 0xa083 5 8 (-39569293513950) box36653_1_gram177 box36653_1_gram182
private theorem box36653_1_gram176_checked : box36653_1_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram172_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram176_run box36653_1_gram176_left_eq box36653_1_gram176_right_eq box36653_1_gram177_checked box36653_1_gram182_checked

def box36653_1_gram172 : Tree 11 := .split 1 0x2150 0 8 (39569293513950) box36653_1_gram173 box36653_1_gram176
private theorem box36653_1_gram172_checked : box36653_1_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram171_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram172_run box36653_1_gram172_left_eq box36653_1_gram172_right_eq box36653_1_gram173_checked box36653_1_gram176_checked

private def box36653_1_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram171_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram183_run0 : Option (Grid 11) := box36653_1_gram183_run0Rows.map Grid.ofRows
private theorem box36653_1_gram183_run0_eq : (box36653_1_gram171_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram183_run0 := by decide +kernel

private theorem box36653_1_gram183_run : box36653_1_gram171_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram183_run0 :=
  box36653_1_gram183_run0_eq

private def box36653_1_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram183_run0 0 0 0 8 (39569293513950) false).map Grid.toRows)
private def box36653_1_gram183_left : Option (Grid 11) := box36653_1_gram183_leftRows.map Grid.ofRows
private theorem box36653_1_gram183_left_eq : splitChild? row36653Orientation.signs box36653_1_gram183_run0 0 0 0 8 (39569293513950) false = box36653_1_gram183_left := by decide +kernel

private def box36653_1_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram183_run0 0 0 0 8 (39569293513950) true).map Grid.toRows)
private def box36653_1_gram183_right : Option (Grid 11) := box36653_1_gram183_rightRows.map Grid.ofRows
private theorem box36653_1_gram183_right_eq : splitChild? row36653Orientation.signs box36653_1_gram183_run0 0 0 0 8 (39569293513950) true = box36653_1_gram183_right := by decide +kernel

private def box36653_1_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram183_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_1_gram184_run0 : Option (Grid 11) := box36653_1_gram184_run0Rows.map Grid.ofRows
private theorem box36653_1_gram184_run0_eq : (box36653_1_gram183_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_1_gram184_run0 := by decide +kernel

private theorem box36653_1_gram184_run : box36653_1_gram183_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_1_gram184_run0 :=
  box36653_1_gram184_run0_eq

private def box36653_1_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram184_run0 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram184_left : Option (Grid 11) := box36653_1_gram184_leftRows.map Grid.ofRows
private theorem box36653_1_gram184_left_eq : splitChild? row36653Orientation.signs box36653_1_gram184_run0 0 0 5 8 (-39569293513950) false = box36653_1_gram184_left := by decide +kernel

private def box36653_1_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram184_run0 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram184_right : Option (Grid 11) := box36653_1_gram184_rightRows.map Grid.ofRows
private theorem box36653_1_gram184_right_eq : splitChild? row36653Orientation.signs box36653_1_gram184_run0 0 0 5 8 (-39569293513950) true = box36653_1_gram184_right := by decide +kernel

private def box36653_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram184_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_1_gram185_run0 : Option (Grid 11) := box36653_1_gram185_run0Rows.map Grid.ofRows
private theorem box36653_1_gram185_run0_eq : (box36653_1_gram184_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_1_gram185_run0 := by decide +kernel

private theorem box36653_1_gram185_run : box36653_1_gram184_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_1_gram185_run0 :=
  box36653_1_gram185_run0_eq

private def box36653_1_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram185_run0 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram185_left : Option (Grid 11) := box36653_1_gram185_leftRows.map Grid.ofRows
private theorem box36653_1_gram185_left_eq : splitChild? row36653Orientation.signs box36653_1_gram185_run0 0 0 0 5 (169159435637610) false = box36653_1_gram185_left := by decide +kernel

private def box36653_1_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram185_run0 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram185_right : Option (Grid 11) := box36653_1_gram185_rightRows.map Grid.ofRows
private theorem box36653_1_gram185_right_eq : splitChild? row36653Orientation.signs box36653_1_gram185_run0 0 0 0 5 (169159435637610) true = box36653_1_gram185_right := by decide +kernel

private def box36653_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram185_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a685605240515480a08560856582a05240518250))).map Grid.toRows)
private def box36653_1_gram186_run0 : Option (Grid 11) := box36653_1_gram186_run0Rows.map Grid.ofRows
private theorem box36653_1_gram186_run0_eq : (box36653_1_gram185_left.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a685605240515480a08560856582a05240518250)) = box36653_1_gram186_run0 := by decide +kernel

private def box36653_1_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram186_run0.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a6856052))).map Grid.toRows)
private def box36653_1_gram186_run8 : Option (Grid 11) := box36653_1_gram186_run8Rows.map Grid.ofRows
private theorem box36653_1_gram186_run8_eq : (box36653_1_gram186_run0.bind (run row36653Orientation.signs 8 0x408660846052405164a0a68054806520a6856052)) = box36653_1_gram186_run8 := by decide +kernel

private def box36653_1_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram186_run8.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_1_gram186_run16 : Option (Grid 11) := box36653_1_gram186_run16Rows.map Grid.ofRows
private theorem box36653_1_gram186_run16_eq : (box36653_1_gram186_run8.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_1_gram186_run16 := by decide +kernel

private theorem box36653_1_gram186_run : box36653_1_gram185_left.bind (run row36653Orientation.signs 18 0x408660846052405164a0a68054806520a685605240515480a08560856582a05240518250) = box36653_1_gram186_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x408660846052405164a0a68054806520a685605240515480a08560856582a05240518250 box36653_1_gram186_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x408660846052405164a0a68054806520a6856052 box36653_1_gram186_run8_eq (box36653_1_gram186_run16_eq))

def box36653_1_gram186 : Tree 11 := .close 18 0x408660846052405164a0a68054806520a685605240515480a08560856582a05240518250
private theorem box36653_1_gram186_checked : box36653_1_gram186.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram185_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram186_run (by decide +kernel)

private def box36653_1_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram185_right.bind (run row36653Orientation.signs 8 0xa36560856052652053a8a6856085a36560526520a685608560526520a05260525310a2856085658240813180825081502150))).map Grid.toRows)
private def box36653_1_gram187_run0 : Option (Grid 11) := box36653_1_gram187_run0Rows.map Grid.ofRows
private theorem box36653_1_gram187_run0_eq : (box36653_1_gram185_right.bind (run row36653Orientation.signs 8 0xa36560856052652053a8a6856085a36560526520a685608560526520a05260525310a2856085658240813180825081502150)) = box36653_1_gram187_run0 := by decide +kernel

private def box36653_1_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram187_run0.bind (run row36653Orientation.signs 8 0xa36560856052652053a8a6856085a36560526520a685608560526520a05260525310))).map Grid.toRows)
private def box36653_1_gram187_run8 : Option (Grid 11) := box36653_1_gram187_run8Rows.map Grid.ofRows
private theorem box36653_1_gram187_run8_eq : (box36653_1_gram187_run0.bind (run row36653Orientation.signs 8 0xa36560856052652053a8a6856085a36560526520a685608560526520a05260525310)) = box36653_1_gram187_run8 := by decide +kernel

private def box36653_1_gram187_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram187_run8.bind (run row36653Orientation.signs 8 0xa36560856052652053a8a6856085a3656052))).map Grid.toRows)
private def box36653_1_gram187_run16 : Option (Grid 11) := box36653_1_gram187_run16Rows.map Grid.ofRows
private theorem box36653_1_gram187_run16_eq : (box36653_1_gram187_run8.bind (run row36653Orientation.signs 8 0xa36560856052652053a8a6856085a3656052)) = box36653_1_gram187_run16 := by decide +kernel

private def box36653_1_gram187_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram187_run16.bind (run row36653Orientation.signs 1 0xa365))).map Grid.toRows)
private def box36653_1_gram187_run24 : Option (Grid 11) := box36653_1_gram187_run24Rows.map Grid.ofRows
private theorem box36653_1_gram187_run24_eq : (box36653_1_gram187_run16.bind (run row36653Orientation.signs 1 0xa365)) = box36653_1_gram187_run24 := by decide +kernel

private theorem box36653_1_gram187_run : box36653_1_gram185_right.bind (run row36653Orientation.signs 25 0xa36560856052652053a8a6856085a36560526520a685608560526520a05260525310a2856085658240813180825081502150) = box36653_1_gram187_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa36560856052652053a8a6856085a36560526520a685608560526520a05260525310a2856085658240813180825081502150 box36653_1_gram187_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa36560856052652053a8a6856085a36560526520a685608560526520a05260525310 box36653_1_gram187_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa36560856052652053a8a6856085a3656052 box36653_1_gram187_run16_eq (box36653_1_gram187_run24_eq)))

private def box36653_1_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram187_run24 0 0 0 8 (13651265089218) false).map Grid.toRows)
private def box36653_1_gram187_left : Option (Grid 11) := box36653_1_gram187_leftRows.map Grid.ofRows
private theorem box36653_1_gram187_left_eq : splitChild? row36653Orientation.signs box36653_1_gram187_run24 0 0 0 8 (13651265089218) false = box36653_1_gram187_left := by decide +kernel

private def box36653_1_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram187_run24 0 0 0 8 (13651265089218) true).map Grid.toRows)
private def box36653_1_gram187_right : Option (Grid 11) := box36653_1_gram187_rightRows.map Grid.ofRows
private theorem box36653_1_gram187_right_eq : splitChild? row36653Orientation.signs box36653_1_gram187_run24 0 0 0 8 (13651265089218) true = box36653_1_gram187_right := by decide +kernel

private def box36653_1_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram187_left.bind (run row36653Orientation.signs 8 0x8064405164806450541054a640a6a085608360524081a680658081508130))).map Grid.toRows)
private def box36653_1_gram188_run0 : Option (Grid 11) := box36653_1_gram188_run0Rows.map Grid.ofRows
private theorem box36653_1_gram188_run0_eq : (box36653_1_gram187_left.bind (run row36653Orientation.signs 8 0x8064405164806450541054a640a6a085608360524081a680658081508130)) = box36653_1_gram188_run0 := by decide +kernel

private def box36653_1_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram188_run0.bind (run row36653Orientation.signs 7 0x8064405164806450541054a640a6))).map Grid.toRows)
private def box36653_1_gram188_run8 : Option (Grid 11) := box36653_1_gram188_run8Rows.map Grid.ofRows
private theorem box36653_1_gram188_run8_eq : (box36653_1_gram188_run0.bind (run row36653Orientation.signs 7 0x8064405164806450541054a640a6)) = box36653_1_gram188_run8 := by decide +kernel

private theorem box36653_1_gram188_run : box36653_1_gram187_left.bind (run row36653Orientation.signs 15 0x8064405164806450541054a640a6a085608360524081a680658081508130) = box36653_1_gram188_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x8064405164806450541054a640a6a085608360524081a680658081508130 box36653_1_gram188_run0_eq (box36653_1_gram188_run8_eq)

def box36653_1_gram188 : Tree 11 := .close 15 0x8064405164806450541054a640a6a085608360524081a680658081508130
private theorem box36653_1_gram188_checked : box36653_1_gram188.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram187_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram188_run (by decide +kernel)

private def box36653_1_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram187_right.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520612053a8a36561846084405164a0548081405310a685a083605240515480318081506520))).map Grid.toRows)
private def box36653_1_gram189_run0 : Option (Grid 11) := box36653_1_gram189_run0Rows.map Grid.ofRows
private theorem box36653_1_gram189_run0_eq : (box36653_1_gram187_right.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520612053a8a36561846084405164a0548081405310a685a083605240515480318081506520)) = box36653_1_gram189_run0 := by decide +kernel

private def box36653_1_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram189_run0.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520612053a8a36561846084405164a0548081405310))).map Grid.toRows)
private def box36653_1_gram189_run8 : Option (Grid 11) := box36653_1_gram189_run8Rows.map Grid.ofRows
private theorem box36653_1_gram189_run8_eq : (box36653_1_gram189_run0.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520612053a8a36561846084405164a0548081405310)) = box36653_1_gram189_run8 := by decide +kernel

private def box36653_1_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram189_run8.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520612053a8))).map Grid.toRows)
private def box36653_1_gram189_run16 : Option (Grid 11) := box36653_1_gram189_run16Rows.map Grid.ofRows
private theorem box36653_1_gram189_run16_eq : (box36653_1_gram189_run8.bind (run row36653Orientation.signs 8 0x605265323261506160516321326061506520612053a8)) = box36653_1_gram189_run16 := by decide +kernel

private def box36653_1_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram189_run16.bind (run row36653Orientation.signs 3 0x605265323261))).map Grid.toRows)
private def box36653_1_gram189_run24 : Option (Grid 11) := box36653_1_gram189_run24Rows.map Grid.ofRows
private theorem box36653_1_gram189_run24_eq : (box36653_1_gram189_run16.bind (run row36653Orientation.signs 3 0x605265323261)) = box36653_1_gram189_run24 := by decide +kernel

private theorem box36653_1_gram189_run : box36653_1_gram187_right.bind (run row36653Orientation.signs 27 0x605265323261506160516321326061506520612053a8a36561846084405164a0548081405310a685a083605240515480318081506520) = box36653_1_gram189_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x605265323261506160516321326061506520612053a8a36561846084405164a0548081405310a685a083605240515480318081506520 box36653_1_gram189_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x605265323261506160516321326061506520612053a8a36561846084405164a0548081405310 box36653_1_gram189_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x605265323261506160516321326061506520612053a8 box36653_1_gram189_run16_eq (box36653_1_gram189_run24_eq)))

def box36653_1_gram189 : Tree 11 := .close 27 0x605265323261506160516321326061506520612053a8a36561846084405164a0548081405310a685a083605240515480318081506520
private theorem box36653_1_gram189_checked : box36653_1_gram189.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram187_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram189_run (by decide +kernel)

def box36653_1_gram187 : Tree 11 := .split 25 0xa36560856052652053a8a6856085a36560526520a685608560526520a05260525310a2856085658240813180825081502150 0 8 (13651265089218) box36653_1_gram188 box36653_1_gram189
private theorem box36653_1_gram187_checked : box36653_1_gram187.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram185_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram187_run box36653_1_gram187_left_eq box36653_1_gram187_right_eq box36653_1_gram188_checked box36653_1_gram189_checked

def box36653_1_gram185 : Tree 11 := .split 2 0xa2858250 0 5 (169159435637610) box36653_1_gram186 box36653_1_gram187
private theorem box36653_1_gram185_checked : box36653_1_gram185.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram184_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram185_run box36653_1_gram185_left_eq box36653_1_gram185_right_eq box36653_1_gram186_checked box36653_1_gram187_checked

private def box36653_1_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram184_right.bind (run row36653Orientation.signs 8 0x64806420421042866084405164a0548040515480a0526052405154a8a285a08565828250))).map Grid.toRows)
private def box36653_1_gram190_run0 : Option (Grid 11) := box36653_1_gram190_run0Rows.map Grid.ofRows
private theorem box36653_1_gram190_run0_eq : (box36653_1_gram184_right.bind (run row36653Orientation.signs 8 0x64806420421042866084405164a0548040515480a0526052405154a8a285a08565828250)) = box36653_1_gram190_run0 := by decide +kernel

private def box36653_1_gram190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram190_run0.bind (run row36653Orientation.signs 8 0x64806420421042866084405164a0548040515480))).map Grid.toRows)
private def box36653_1_gram190_run8 : Option (Grid 11) := box36653_1_gram190_run8Rows.map Grid.ofRows
private theorem box36653_1_gram190_run8_eq : (box36653_1_gram190_run0.bind (run row36653Orientation.signs 8 0x64806420421042866084405164a0548040515480)) = box36653_1_gram190_run8 := by decide +kernel

private def box36653_1_gram190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram190_run8.bind (run row36653Orientation.signs 2 0x64806420))).map Grid.toRows)
private def box36653_1_gram190_run16 : Option (Grid 11) := box36653_1_gram190_run16Rows.map Grid.ofRows
private theorem box36653_1_gram190_run16_eq : (box36653_1_gram190_run8.bind (run row36653Orientation.signs 2 0x64806420)) = box36653_1_gram190_run16 := by decide +kernel

private theorem box36653_1_gram190_run : box36653_1_gram184_right.bind (run row36653Orientation.signs 18 0x64806420421042866084405164a0548040515480a0526052405154a8a285a08565828250) = box36653_1_gram190_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x64806420421042866084405164a0548040515480a0526052405154a8a285a08565828250 box36653_1_gram190_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x64806420421042866084405164a0548040515480 box36653_1_gram190_run8_eq (box36653_1_gram190_run16_eq))

def box36653_1_gram190 : Tree 11 := .close 18 0x64806420421042866084405164a0548040515480a0526052405154a8a285a08565828250
private theorem box36653_1_gram190_checked : box36653_1_gram190.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram184_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram190_run (by decide +kernel)

def box36653_1_gram184 : Tree 11 := .split 1 0xa083 5 8 (-39569293513950) box36653_1_gram185 box36653_1_gram190
private theorem box36653_1_gram184_checked : box36653_1_gram184.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram183_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram184_run box36653_1_gram184_left_eq box36653_1_gram184_right_eq box36653_1_gram185_checked box36653_1_gram190_checked

private theorem box36653_1_gram191_run : box36653_1_gram183_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram183_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram183_right

private def box36653_1_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram183_right 0 0 5 8 (-39569293513950) false).map Grid.toRows)
private def box36653_1_gram191_left : Option (Grid 11) := box36653_1_gram191_leftRows.map Grid.ofRows
private theorem box36653_1_gram191_left_eq : splitChild? row36653Orientation.signs box36653_1_gram183_right 0 0 5 8 (-39569293513950) false = box36653_1_gram191_left := by decide +kernel

private def box36653_1_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram183_right 0 0 5 8 (-39569293513950) true).map Grid.toRows)
private def box36653_1_gram191_right : Option (Grid 11) := box36653_1_gram191_rightRows.map Grid.ofRows
private theorem box36653_1_gram191_right_eq : splitChild? row36653Orientation.signs box36653_1_gram183_right 0 0 5 8 (-39569293513950) true = box36653_1_gram191_right := by decide +kernel

private theorem box36653_1_gram192_run : box36653_1_gram191_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram191_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram191_left

private def box36653_1_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram191_left 0 0 0 5 (169159435637610) false).map Grid.toRows)
private def box36653_1_gram192_left : Option (Grid 11) := box36653_1_gram192_leftRows.map Grid.ofRows
private theorem box36653_1_gram192_left_eq : splitChild? row36653Orientation.signs box36653_1_gram191_left 0 0 0 5 (169159435637610) false = box36653_1_gram192_left := by decide +kernel

private def box36653_1_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram191_left 0 0 0 5 (169159435637610) true).map Grid.toRows)
private def box36653_1_gram192_right : Option (Grid 11) := box36653_1_gram192_rightRows.map Grid.ofRows
private theorem box36653_1_gram192_right_eq : splitChild? row36653Orientation.signs box36653_1_gram191_left 0 0 0 5 (169159435637610) true = box36653_1_gram192_right := by decide +kernel

private def box36653_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram192_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_1_gram193_run0 : Option (Grid 11) := box36653_1_gram193_run0Rows.map Grid.ofRows
private theorem box36653_1_gram193_run0_eq : (box36653_1_gram192_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_1_gram193_run0 := by decide +kernel

private theorem box36653_1_gram193_run : box36653_1_gram192_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_1_gram193_run0 :=
  box36653_1_gram193_run0_eq

private def box36653_1_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram193_run0 0 0 0 8 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram193_left : Option (Grid 11) := box36653_1_gram193_leftRows.map Grid.ofRows
private theorem box36653_1_gram193_left_eq : splitChild? row36653Orientation.signs box36653_1_gram193_run0 0 0 0 8 (65487321938682) false = box36653_1_gram193_left := by decide +kernel

private def box36653_1_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram193_run0 0 0 0 8 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram193_right : Option (Grid 11) := box36653_1_gram193_rightRows.map Grid.ofRows
private theorem box36653_1_gram193_right_eq : splitChild? row36653Orientation.signs box36653_1_gram193_run0 0 0 0 8 (65487321938682) true = box36653_1_gram193_right := by decide +kernel

private def box36653_1_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram193_left.bind (run row36653Orientation.signs 8 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085a3846043a052605240515480538043805310a285658240515480318082508150))).map Grid.toRows)
private def box36653_1_gram194_run0 : Option (Grid 11) := box36653_1_gram194_run0Rows.map Grid.ofRows
private theorem box36653_1_gram194_run0_eq : (box36653_1_gram193_left.bind (run row36653Orientation.signs 8 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085a3846043a052605240515480538043805310a285658240515480318082508150)) = box36653_1_gram194_run0 := by decide +kernel

private def box36653_1_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram194_run0.bind (run row36653Orientation.signs 8 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085a3846043a05260524051548053804380))).map Grid.toRows)
private def box36653_1_gram194_run8 : Option (Grid 11) := box36653_1_gram194_run8Rows.map Grid.ofRows
private theorem box36653_1_gram194_run8_eq : (box36653_1_gram194_run0.bind (run row36653Orientation.signs 8 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085a3846043a05260524051548053804380)) = box36653_1_gram194_run8 := by decide +kernel

private def box36653_1_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram194_run8.bind (run row36653Orientation.signs 8 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085))).map Grid.toRows)
private def box36653_1_gram194_run16 : Option (Grid 11) := box36653_1_gram194_run16Rows.map Grid.ofRows
private theorem box36653_1_gram194_run16_eq : (box36653_1_gram194_run8.bind (run row36653Orientation.signs 8 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085)) = box36653_1_gram194_run16 := by decide +kernel

private def box36653_1_gram194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram194_run16.bind (run row36653Orientation.signs 7 0x42104286408680a56084a0836453))).map Grid.toRows)
private def box36653_1_gram194_run24 : Option (Grid 11) := box36653_1_gram194_run24Rows.map Grid.ofRows
private theorem box36653_1_gram194_run24_eq : (box36653_1_gram194_run16.bind (run row36653Orientation.signs 7 0x42104286408680a56084a0836453)) = box36653_1_gram194_run24 := by decide +kernel

private theorem box36653_1_gram194_run : box36653_1_gram193_left.bind (run row36653Orientation.signs 31 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085a3846043a052605240515480538043805310a285658240515480318082508150) = box36653_1_gram194_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085a3846043a052605240515480538043805310a285658240515480318082508150 box36653_1_gram194_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085a3846043a05260524051548053804380 box36653_1_gram194_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085 box36653_1_gram194_run16_eq (box36653_1_gram194_run24_eq)))

def box36653_1_gram194 : Tree 11 := .close 31 0x42104286408680a56084a0836453605254a14380a180a340652053a8a085a3846043a052605240515480538043805310a285658240515480318082508150
private theorem box36653_1_gram194_checked : box36653_1_gram194.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram193_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram194_run (by decide +kernel)

private def box36653_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram193_right.bind (run row36653Orientation.signs 6 0xa083a3845310438031808150))).map Grid.toRows)
private def box36653_1_gram195_run0 : Option (Grid 11) := box36653_1_gram195_run0Rows.map Grid.ofRows
private theorem box36653_1_gram195_run0_eq : (box36653_1_gram193_right.bind (run row36653Orientation.signs 6 0xa083a3845310438031808150)) = box36653_1_gram195_run0 := by decide +kernel

private theorem box36653_1_gram195_run : box36653_1_gram193_right.bind (run row36653Orientation.signs 6 0xa083a3845310438031808150) = box36653_1_gram195_run0 :=
  box36653_1_gram195_run0_eq

private def box36653_1_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram195_run0 0 0 5 8 (-65487321938682) false).map Grid.toRows)
private def box36653_1_gram195_left : Option (Grid 11) := box36653_1_gram195_leftRows.map Grid.ofRows
private theorem box36653_1_gram195_left_eq : splitChild? row36653Orientation.signs box36653_1_gram195_run0 0 0 5 8 (-65487321938682) false = box36653_1_gram195_left := by decide +kernel

private def box36653_1_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram195_run0 0 0 5 8 (-65487321938682) true).map Grid.toRows)
private def box36653_1_gram195_right : Option (Grid 11) := box36653_1_gram195_rightRows.map Grid.ofRows
private theorem box36653_1_gram195_right_eq : splitChild? row36653Orientation.signs box36653_1_gram195_run0 0 0 5 8 (-65487321938682) true = box36653_1_gram195_right := by decide +kernel

private def box36653_1_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram195_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_1_gram196_run0 : Option (Grid 11) := box36653_1_gram196_run0Rows.map Grid.ofRows
private theorem box36653_1_gram196_run0_eq : (box36653_1_gram195_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_1_gram196_run0 := by decide +kernel

private theorem box36653_1_gram196_run : box36653_1_gram195_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_1_gram196_run0 :=
  box36653_1_gram196_run0_eq

def box36653_1_gram196 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_1_gram196_checked : box36653_1_gram196.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram195_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram196_run (by decide +kernel)

private def box36653_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram195_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380))).map Grid.toRows)
private def box36653_1_gram197_run0 : Option (Grid 11) := box36653_1_gram197_run0Rows.map Grid.ofRows
private theorem box36653_1_gram197_run0_eq : (box36653_1_gram195_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380)) = box36653_1_gram197_run0 := by decide +kernel

private theorem box36653_1_gram197_run : box36653_1_gram195_right.bind (run row36653Orientation.signs 7 0x853053a8a3844380405154805380) = box36653_1_gram197_run0 :=
  box36653_1_gram197_run0_eq

def box36653_1_gram197 : Tree 11 := .close 7 0x853053a8a3844380405154805380
private theorem box36653_1_gram197_checked : box36653_1_gram197.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram195_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram197_run (by decide +kernel)

def box36653_1_gram195 : Tree 11 := .split 6 0xa083a3845310438031808150 5 8 (-65487321938682) box36653_1_gram196 box36653_1_gram197
private theorem box36653_1_gram195_checked : box36653_1_gram195.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram193_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram195_run box36653_1_gram195_left_eq box36653_1_gram195_right_eq box36653_1_gram196_checked box36653_1_gram197_checked

def box36653_1_gram193 : Tree 11 := .split 2 0x40512150 0 8 (65487321938682) box36653_1_gram194 box36653_1_gram195
private theorem box36653_1_gram193_checked : box36653_1_gram193.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram192_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram193_run box36653_1_gram193_left_eq box36653_1_gram193_right_eq box36653_1_gram194_checked box36653_1_gram195_checked

private def box36653_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram192_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_1_gram198_run0 : Option (Grid 11) := box36653_1_gram198_run0Rows.map Grid.ofRows
private theorem box36653_1_gram198_run0_eq : (box36653_1_gram192_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_1_gram198_run0 := by decide +kernel

private theorem box36653_1_gram198_run : box36653_1_gram192_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_1_gram198_run0 :=
  box36653_1_gram198_run0_eq

private def box36653_1_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram198_run0 0 0 0 8 (65487321938682) false).map Grid.toRows)
private def box36653_1_gram198_left : Option (Grid 11) := box36653_1_gram198_leftRows.map Grid.ofRows
private theorem box36653_1_gram198_left_eq : splitChild? row36653Orientation.signs box36653_1_gram198_run0 0 0 0 8 (65487321938682) false = box36653_1_gram198_left := by decide +kernel

private def box36653_1_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram198_run0 0 0 0 8 (65487321938682) true).map Grid.toRows)
private def box36653_1_gram198_right : Option (Grid 11) := box36653_1_gram198_rightRows.map Grid.ofRows
private theorem box36653_1_gram198_right_eq : splitChild? row36653Orientation.signs box36653_1_gram198_run0 0 0 0 8 (65487321938682) true = box36653_1_gram198_right := by decide +kernel

private def box36653_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram198_left.bind (run row36653Orientation.signs 4 0x4051531031808150))).map Grid.toRows)
private def box36653_1_gram199_run0 : Option (Grid 11) := box36653_1_gram199_run0Rows.map Grid.ofRows
private theorem box36653_1_gram199_run0_eq : (box36653_1_gram198_left.bind (run row36653Orientation.signs 4 0x4051531031808150)) = box36653_1_gram199_run0 := by decide +kernel

private theorem box36653_1_gram199_run : box36653_1_gram198_left.bind (run row36653Orientation.signs 4 0x4051531031808150) = box36653_1_gram199_run0 :=
  box36653_1_gram199_run0_eq

private def box36653_1_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram199_run0 0 0 5 8 (-65487321938682) false).map Grid.toRows)
private def box36653_1_gram199_left : Option (Grid 11) := box36653_1_gram199_leftRows.map Grid.ofRows
private theorem box36653_1_gram199_left_eq : splitChild? row36653Orientation.signs box36653_1_gram199_run0 0 0 5 8 (-65487321938682) false = box36653_1_gram199_left := by decide +kernel

private def box36653_1_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram199_run0 0 0 5 8 (-65487321938682) true).map Grid.toRows)
private def box36653_1_gram199_right : Option (Grid 11) := box36653_1_gram199_rightRows.map Grid.ofRows
private theorem box36653_1_gram199_right_eq : splitChild? row36653Orientation.signs box36653_1_gram199_run0 0 0 5 8 (-65487321938682) true = box36653_1_gram199_right := by decide +kernel

private def box36653_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram199_left.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a14051a18053a8a085a365a052605254a153a8a386a685a285a185658253808250))).map Grid.toRows)
private def box36653_1_gram200_run0 : Option (Grid 11) := box36653_1_gram200_run0Rows.map Grid.ofRows
private theorem box36653_1_gram200_run0_eq : (box36653_1_gram199_left.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a14051a18053a8a085a365a052605254a153a8a386a685a285a185658253808250)) = box36653_1_gram200_run0 := by decide +kernel

private def box36653_1_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram200_run0.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a14051a18053a8a085a365a052605254a1))).map Grid.toRows)
private def box36653_1_gram200_run8 : Option (Grid 11) := box36653_1_gram200_run8Rows.map Grid.ofRows
private theorem box36653_1_gram200_run8_eq : (box36653_1_gram200_run0.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a14051a18053a8a085a365a052605254a1)) = box36653_1_gram200_run8 := by decide +kernel

private def box36653_1_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram200_run8.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a1))).map Grid.toRows)
private def box36653_1_gram200_run16 : Option (Grid 11) := box36653_1_gram200_run16Rows.map Grid.ofRows
private theorem box36653_1_gram200_run16_eq : (box36653_1_gram200_run8.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a1)) = box36653_1_gram200_run16 := by decide +kernel

private def box36653_1_gram200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram200_run16.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520541040a6a68560a4a083546360524051))).map Grid.toRows)
private def box36653_1_gram200_run24 : Option (Grid 11) := box36653_1_gram200_run24Rows.map Grid.ofRows
private theorem box36653_1_gram200_run24_eq : (box36653_1_gram200_run16.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520541040a6a68560a4a083546360524051)) = box36653_1_gram200_run24 := by decide +kernel

private def box36653_1_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram200_run24.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520))).map Grid.toRows)
private def box36653_1_gram200_run32 : Option (Grid 11) := box36653_1_gram200_run32Rows.map Grid.ofRows
private theorem box36653_1_gram200_run32_eq : (box36653_1_gram200_run24.bind (run row36653Orientation.signs 8 0x5420541040a64286a6856052405164a06520)) = box36653_1_gram200_run32 := by decide +kernel

private def box36653_1_gram200_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram200_run32.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_1_gram200_run40 : Option (Grid 11) := box36653_1_gram200_run40Rows.map Grid.ofRows
private theorem box36653_1_gram200_run40_eq : (box36653_1_gram200_run32.bind (run row36653Orientation.signs 1 0x5420)) = box36653_1_gram200_run40 := by decide +kernel

private theorem box36653_1_gram200_run : box36653_1_gram199_left.bind (run row36653Orientation.signs 41 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a14051a18053a8a085a365a052605254a153a8a386a685a285a185658253808250) = box36653_1_gram200_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a14051a18053a8a085a365a052605254a153a8a386a685a285a185658253808250 box36653_1_gram200_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a14051a18053a8a085a365a052605254a1 box36653_1_gram200_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a1 box36653_1_gram200_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x5420541040a64286a6856052405164a06520541040a6a68560a4a083546360524051 box36653_1_gram200_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x5420541040a64286a6856052405164a06520 box36653_1_gram200_run32_eq (box36653_1_gram200_run40_eq)))))

def box36653_1_gram200 : Tree 11 := .close 41 0x5420541040a64286a6856052405164a06520541040a6a68560a4a0835463605240514380652053a840a6a38560a4a08354a14051a18053a8a085a365a052605254a153a8a386a685a285a185658253808250
private theorem box36653_1_gram200_checked : box36653_1_gram200.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram199_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram200_run (by decide +kernel)

private def box36653_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram199_right.bind (run row36653Orientation.signs 8 0x40626052605140516520642054206120541042104286618460846453605254a1405154804380a185658240515480538082508150))).map Grid.toRows)
private def box36653_1_gram201_run0 : Option (Grid 11) := box36653_1_gram201_run0Rows.map Grid.ofRows
private theorem box36653_1_gram201_run0_eq : (box36653_1_gram199_right.bind (run row36653Orientation.signs 8 0x40626052605140516520642054206120541042104286618460846453605254a1405154804380a185658240515480538082508150)) = box36653_1_gram201_run0 := by decide +kernel

private def box36653_1_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram201_run0.bind (run row36653Orientation.signs 8 0x40626052605140516520642054206120541042104286618460846453605254a140515480))).map Grid.toRows)
private def box36653_1_gram201_run8 : Option (Grid 11) := box36653_1_gram201_run8Rows.map Grid.ofRows
private theorem box36653_1_gram201_run8_eq : (box36653_1_gram201_run0.bind (run row36653Orientation.signs 8 0x40626052605140516520642054206120541042104286618460846453605254a140515480)) = box36653_1_gram201_run8 := by decide +kernel

private def box36653_1_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram201_run8.bind (run row36653Orientation.signs 8 0x4062605260514051652064205420612054104210))).map Grid.toRows)
private def box36653_1_gram201_run16 : Option (Grid 11) := box36653_1_gram201_run16Rows.map Grid.ofRows
private theorem box36653_1_gram201_run16_eq : (box36653_1_gram201_run8.bind (run row36653Orientation.signs 8 0x4062605260514051652064205420612054104210)) = box36653_1_gram201_run16 := by decide +kernel

private def box36653_1_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram201_run16.bind (run row36653Orientation.signs 2 0x40626052))).map Grid.toRows)
private def box36653_1_gram201_run24 : Option (Grid 11) := box36653_1_gram201_run24Rows.map Grid.ofRows
private theorem box36653_1_gram201_run24_eq : (box36653_1_gram201_run16.bind (run row36653Orientation.signs 2 0x40626052)) = box36653_1_gram201_run24 := by decide +kernel

private theorem box36653_1_gram201_run : box36653_1_gram199_right.bind (run row36653Orientation.signs 26 0x40626052605140516520642054206120541042104286618460846453605254a1405154804380a185658240515480538082508150) = box36653_1_gram201_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x40626052605140516520642054206120541042104286618460846453605254a1405154804380a185658240515480538082508150 box36653_1_gram201_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x40626052605140516520642054206120541042104286618460846453605254a140515480 box36653_1_gram201_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x4062605260514051652064205420612054104210 box36653_1_gram201_run16_eq (box36653_1_gram201_run24_eq)))

def box36653_1_gram201 : Tree 11 := .close 26 0x40626052605140516520642054206120541042104286618460846453605254a1405154804380a185658240515480538082508150
private theorem box36653_1_gram201_checked : box36653_1_gram201.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram199_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram201_run (by decide +kernel)

def box36653_1_gram199 : Tree 11 := .split 4 0x4051531031808150 5 8 (-65487321938682) box36653_1_gram200 box36653_1_gram201
private theorem box36653_1_gram199_checked : box36653_1_gram199.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram198_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram199_run box36653_1_gram199_left_eq box36653_1_gram199_right_eq box36653_1_gram200_checked box36653_1_gram201_checked

private def box36653_1_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram198_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_1_gram202_run0 : Option (Grid 11) := box36653_1_gram202_run0Rows.map Grid.ofRows
private theorem box36653_1_gram202_run0_eq : (box36653_1_gram198_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_1_gram202_run0 := by decide +kernel

private theorem box36653_1_gram202_run : box36653_1_gram198_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_1_gram202_run0 :=
  box36653_1_gram202_run0_eq

private def box36653_1_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram202_run0 0 0 5 8 (-65487321938682) false).map Grid.toRows)
private def box36653_1_gram202_left : Option (Grid 11) := box36653_1_gram202_leftRows.map Grid.ofRows
private theorem box36653_1_gram202_left_eq : splitChild? row36653Orientation.signs box36653_1_gram202_run0 0 0 5 8 (-65487321938682) false = box36653_1_gram202_left := by decide +kernel

private def box36653_1_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram202_run0 0 0 5 8 (-65487321938682) true).map Grid.toRows)
private def box36653_1_gram202_right : Option (Grid 11) := box36653_1_gram202_rightRows.map Grid.ofRows
private theorem box36653_1_gram202_right_eq : splitChild? row36653Orientation.signs box36653_1_gram202_run0 0 0 5 8 (-65487321938682) true = box36653_1_gram202_right := by decide +kernel

private theorem box36653_1_gram203_run : box36653_1_gram202_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram202_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram202_left

private def box36653_1_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram202_left 0 0 0 5 (182118449849976) false).map Grid.toRows)
private def box36653_1_gram203_left : Option (Grid 11) := box36653_1_gram203_leftRows.map Grid.ofRows
private theorem box36653_1_gram203_left_eq : splitChild? row36653Orientation.signs box36653_1_gram202_left 0 0 0 5 (182118449849976) false = box36653_1_gram203_left := by decide +kernel

private def box36653_1_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram202_left 0 0 0 5 (182118449849976) true).map Grid.toRows)
private def box36653_1_gram203_right : Option (Grid 11) := box36653_1_gram203_rightRows.map Grid.ofRows
private theorem box36653_1_gram203_right_eq : splitChild? row36653Orientation.signs box36653_1_gram202_left 0 0 0 5 (182118449849976) true = box36653_1_gram203_right := by decide +kernel

private def box36653_1_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram203_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a365a05253a8a386a685a285658253808250))).map Grid.toRows)
private def box36653_1_gram204_run0 : Option (Grid 11) := box36653_1_gram204_run0Rows.map Grid.ofRows
private theorem box36653_1_gram204_run0_eq : (box36653_1_gram203_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a365a05253a8a386a685a285658253808250)) = box36653_1_gram204_run0 := by decide +kernel

private def box36653_1_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram204_run0.bind (run row36653Orientation.signs 4 0x80a5a085a083a365))).map Grid.toRows)
private def box36653_1_gram204_run8 : Option (Grid 11) := box36653_1_gram204_run8Rows.map Grid.ofRows
private theorem box36653_1_gram204_run8_eq : (box36653_1_gram204_run0.bind (run row36653Orientation.signs 4 0x80a5a085a083a365)) = box36653_1_gram204_run8 := by decide +kernel

private theorem box36653_1_gram204_run : box36653_1_gram203_left.bind (run row36653Orientation.signs 12 0x80a5a085a083a365a05253a8a386a685a285658253808250) = box36653_1_gram204_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a085a083a365a05253a8a386a685a285658253808250 box36653_1_gram204_run0_eq (box36653_1_gram204_run8_eq)

def box36653_1_gram204 : Tree 11 := .close 12 0x80a5a085a083a365a05253a8a386a685a285658253808250
private theorem box36653_1_gram204_checked : box36653_1_gram204.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram203_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram204_run (by decide +kernel)

private def box36653_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram203_right.bind (run row36653Orientation.signs 6 0x4210405154a1a18581502150))).map Grid.toRows)
private def box36653_1_gram205_run0 : Option (Grid 11) := box36653_1_gram205_run0Rows.map Grid.ofRows
private theorem box36653_1_gram205_run0_eq : (box36653_1_gram203_right.bind (run row36653Orientation.signs 6 0x4210405154a1a18581502150)) = box36653_1_gram205_run0 := by decide +kernel

private theorem box36653_1_gram205_run : box36653_1_gram203_right.bind (run row36653Orientation.signs 6 0x4210405154a1a18581502150) = box36653_1_gram205_run0 :=
  box36653_1_gram205_run0_eq

private def box36653_1_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram205_run0 0 0 0 8 (78446336151048) false).map Grid.toRows)
private def box36653_1_gram205_left : Option (Grid 11) := box36653_1_gram205_leftRows.map Grid.ofRows
private theorem box36653_1_gram205_left_eq : splitChild? row36653Orientation.signs box36653_1_gram205_run0 0 0 0 8 (78446336151048) false = box36653_1_gram205_left := by decide +kernel

private def box36653_1_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram205_run0 0 0 0 8 (78446336151048) true).map Grid.toRows)
private def box36653_1_gram205_right : Option (Grid 11) := box36653_1_gram205_rightRows.map Grid.ofRows
private theorem box36653_1_gram205_right_eq : splitChild? row36653Orientation.signs box36653_1_gram205_run0 0 0 0 8 (78446336151048) true = box36653_1_gram205_right := by decide +kernel

private def box36653_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram205_left.bind (run row36653Orientation.signs 8 0x6084406364536582603240518241324142314380321043a64286a685546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_1_gram206_run0 : Option (Grid 11) := box36653_1_gram206_run0Rows.map Grid.ofRows
private theorem box36653_1_gram206_run0_eq : (box36653_1_gram205_left.bind (run row36653Orientation.signs 8 0x6084406364536582603240518241324142314380321043a64286a685546364536582408153804380318082508150)) = box36653_1_gram206_run0 := by decide +kernel

private def box36653_1_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram206_run0.bind (run row36653Orientation.signs 8 0x6084406364536582603240518241324142314380321043a64286a6855463))).map Grid.toRows)
private def box36653_1_gram206_run8 : Option (Grid 11) := box36653_1_gram206_run8Rows.map Grid.ofRows
private theorem box36653_1_gram206_run8_eq : (box36653_1_gram206_run0.bind (run row36653Orientation.signs 8 0x6084406364536582603240518241324142314380321043a64286a6855463)) = box36653_1_gram206_run8 := by decide +kernel

private def box36653_1_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram206_run8.bind (run row36653Orientation.signs 7 0x6084406364536582603240518241))).map Grid.toRows)
private def box36653_1_gram206_run16 : Option (Grid 11) := box36653_1_gram206_run16Rows.map Grid.ofRows
private theorem box36653_1_gram206_run16_eq : (box36653_1_gram206_run8.bind (run row36653Orientation.signs 7 0x6084406364536582603240518241)) = box36653_1_gram206_run16 := by decide +kernel

private theorem box36653_1_gram206_run : box36653_1_gram205_left.bind (run row36653Orientation.signs 23 0x6084406364536582603240518241324142314380321043a64286a685546364536582408153804380318082508150) = box36653_1_gram206_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x6084406364536582603240518241324142314380321043a64286a685546364536582408153804380318082508150 box36653_1_gram206_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x6084406364536582603240518241324142314380321043a64286a6855463 box36653_1_gram206_run8_eq (box36653_1_gram206_run16_eq))

def box36653_1_gram206 : Tree 11 := .close 23 0x6084406364536582603240518241324142314380321043a64286a685546364536582408153804380318082508150
private theorem box36653_1_gram206_checked : box36653_1_gram206.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram205_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram206_run (by decide +kernel)

private def box36653_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram205_right.bind (run row36653Orientation.signs 8 0x21a6a685a285a1656184a154546364536153a643654365826152824142315480438032604286a68564536582408153804380318082508150))).map Grid.toRows)
private def box36653_1_gram207_run0 : Option (Grid 11) := box36653_1_gram207_run0Rows.map Grid.ofRows
private theorem box36653_1_gram207_run0_eq : (box36653_1_gram205_right.bind (run row36653Orientation.signs 8 0x21a6a685a285a1656184a154546364536153a643654365826152824142315480438032604286a68564536582408153804380318082508150)) = box36653_1_gram207_run0 := by decide +kernel

private def box36653_1_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram207_run0.bind (run row36653Orientation.signs 8 0x21a6a685a285a1656184a154546364536153a643654365826152824142315480438032604286a685))).map Grid.toRows)
private def box36653_1_gram207_run8 : Option (Grid 11) := box36653_1_gram207_run8Rows.map Grid.ofRows
private theorem box36653_1_gram207_run8_eq : (box36653_1_gram207_run0.bind (run row36653Orientation.signs 8 0x21a6a685a285a1656184a154546364536153a643654365826152824142315480438032604286a685)) = box36653_1_gram207_run8 := by decide +kernel

private def box36653_1_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram207_run8.bind (run row36653Orientation.signs 8 0x21a6a685a285a1656184a154546364536153a64365436582))).map Grid.toRows)
private def box36653_1_gram207_run16 : Option (Grid 11) := box36653_1_gram207_run16Rows.map Grid.ofRows
private theorem box36653_1_gram207_run16_eq : (box36653_1_gram207_run8.bind (run row36653Orientation.signs 8 0x21a6a685a285a1656184a154546364536153a64365436582)) = box36653_1_gram207_run16 := by decide +kernel

private def box36653_1_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram207_run16.bind (run row36653Orientation.signs 4 0x21a6a685a285a165))).map Grid.toRows)
private def box36653_1_gram207_run24 : Option (Grid 11) := box36653_1_gram207_run24Rows.map Grid.ofRows
private theorem box36653_1_gram207_run24_eq : (box36653_1_gram207_run16.bind (run row36653Orientation.signs 4 0x21a6a685a285a165)) = box36653_1_gram207_run24 := by decide +kernel

private theorem box36653_1_gram207_run : box36653_1_gram205_right.bind (run row36653Orientation.signs 28 0x21a6a685a285a1656184a154546364536153a643654365826152824142315480438032604286a68564536582408153804380318082508150) = box36653_1_gram207_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x21a6a685a285a1656184a154546364536153a643654365826152824142315480438032604286a68564536582408153804380318082508150 box36653_1_gram207_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x21a6a685a285a1656184a154546364536153a643654365826152824142315480438032604286a685 box36653_1_gram207_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x21a6a685a285a1656184a154546364536153a64365436582 box36653_1_gram207_run16_eq (box36653_1_gram207_run24_eq)))

def box36653_1_gram207 : Tree 11 := .close 28 0x21a6a685a285a1656184a154546364536153a643654365826152824142315480438032604286a68564536582408153804380318082508150
private theorem box36653_1_gram207_checked : box36653_1_gram207.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram205_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram207_run (by decide +kernel)

def box36653_1_gram205 : Tree 11 := .split 6 0x4210405154a1a18581502150 0 8 (78446336151048) box36653_1_gram206 box36653_1_gram207
private theorem box36653_1_gram205_checked : box36653_1_gram205.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram203_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram205_run box36653_1_gram205_left_eq box36653_1_gram205_right_eq box36653_1_gram206_checked box36653_1_gram207_checked

def box36653_1_gram203 : Tree 11 := .split 0 0x0 0 5 (182118449849976) box36653_1_gram204 box36653_1_gram205
private theorem box36653_1_gram203_checked : box36653_1_gram203.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram202_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram203_run box36653_1_gram203_left_eq box36653_1_gram203_right_eq box36653_1_gram204_checked box36653_1_gram205_checked

private def box36653_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram202_right.bind (run row36653Orientation.signs 8 0x53a8a384605254a14380a1856582408182508150))).map Grid.toRows)
private def box36653_1_gram208_run0 : Option (Grid 11) := box36653_1_gram208_run0Rows.map Grid.ofRows
private theorem box36653_1_gram208_run0_eq : (box36653_1_gram202_right.bind (run row36653Orientation.signs 8 0x53a8a384605254a14380a1856582408182508150)) = box36653_1_gram208_run0 := by decide +kernel

private def box36653_1_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram208_run0.bind (run row36653Orientation.signs 2 0x53a8a384))).map Grid.toRows)
private def box36653_1_gram208_run8 : Option (Grid 11) := box36653_1_gram208_run8Rows.map Grid.ofRows
private theorem box36653_1_gram208_run8_eq : (box36653_1_gram208_run0.bind (run row36653Orientation.signs 2 0x53a8a384)) = box36653_1_gram208_run8 := by decide +kernel

private theorem box36653_1_gram208_run : box36653_1_gram202_right.bind (run row36653Orientation.signs 10 0x53a8a384605254a14380a1856582408182508150) = box36653_1_gram208_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a384605254a14380a1856582408182508150 box36653_1_gram208_run0_eq (box36653_1_gram208_run8_eq)

private def box36653_1_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram208_run8 0 0 0 5 (182118449849976) false).map Grid.toRows)
private def box36653_1_gram208_left : Option (Grid 11) := box36653_1_gram208_leftRows.map Grid.ofRows
private theorem box36653_1_gram208_left_eq : splitChild? row36653Orientation.signs box36653_1_gram208_run8 0 0 0 5 (182118449849976) false = box36653_1_gram208_left := by decide +kernel

private def box36653_1_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram208_run8 0 0 0 5 (182118449849976) true).map Grid.toRows)
private def box36653_1_gram208_right : Option (Grid 11) := box36653_1_gram208_rightRows.map Grid.ofRows
private theorem box36653_1_gram208_right_eq : splitChild? row36653Orientation.signs box36653_1_gram208_run8 0 0 0 5 (182118449849976) true = box36653_1_gram208_right := by decide +kernel

private def box36653_1_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram208_left.bind (run row36653Orientation.signs 8 0x63213240612042103210428661846084645365824051548053803180825081502150))).map Grid.toRows)
private def box36653_1_gram209_run0 : Option (Grid 11) := box36653_1_gram209_run0Rows.map Grid.ofRows
private theorem box36653_1_gram209_run0_eq : (box36653_1_gram208_left.bind (run row36653Orientation.signs 8 0x63213240612042103210428661846084645365824051548053803180825081502150)) = box36653_1_gram209_run0 := by decide +kernel

private def box36653_1_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram209_run0.bind (run row36653Orientation.signs 8 0x632132406120421032104286618460846453))).map Grid.toRows)
private def box36653_1_gram209_run8 : Option (Grid 11) := box36653_1_gram209_run8Rows.map Grid.ofRows
private theorem box36653_1_gram209_run8_eq : (box36653_1_gram209_run0.bind (run row36653Orientation.signs 8 0x632132406120421032104286618460846453)) = box36653_1_gram209_run8 := by decide +kernel

private def box36653_1_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram209_run8.bind (run row36653Orientation.signs 1 0x6321))).map Grid.toRows)
private def box36653_1_gram209_run16 : Option (Grid 11) := box36653_1_gram209_run16Rows.map Grid.ofRows
private theorem box36653_1_gram209_run16_eq : (box36653_1_gram209_run8.bind (run row36653Orientation.signs 1 0x6321)) = box36653_1_gram209_run16 := by decide +kernel

private theorem box36653_1_gram209_run : box36653_1_gram208_left.bind (run row36653Orientation.signs 17 0x63213240612042103210428661846084645365824051548053803180825081502150) = box36653_1_gram209_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x63213240612042103210428661846084645365824051548053803180825081502150 box36653_1_gram209_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x632132406120421032104286618460846453 box36653_1_gram209_run8_eq (box36653_1_gram209_run16_eq))

def box36653_1_gram209 : Tree 11 := .close 17 0x63213240612042103210428661846084645365824051548053803180825081502150
private theorem box36653_1_gram209_checked : box36653_1_gram209.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram208_left = true :=
  Tree.checkToFrom_close_eq box36653_1_gram209_run (by decide +kernel)

private def box36653_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram208_right.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a08364536582a052603232614051824143806120421032104286a685a2856184546364536582408153803180825081502150))).map Grid.toRows)
private def box36653_1_gram210_run0 : Option (Grid 11) := box36653_1_gram210_run0Rows.map Grid.ofRows
private theorem box36653_1_gram210_run0_eq : (box36653_1_gram208_right.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a08364536582a052603232614051824143806120421032104286a685a2856184546364536582408153803180825081502150)) = box36653_1_gram210_run0 := by decide +kernel

private def box36653_1_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram210_run0.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a08364536582a052603232614051824143806120421032104286a685a28561845463))).map Grid.toRows)
private def box36653_1_gram210_run8 : Option (Grid 11) := box36653_1_gram210_run8Rows.map Grid.ofRows
private theorem box36653_1_gram210_run8_eq : (box36653_1_gram210_run0.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a08364536582a052603232614051824143806120421032104286a685a28561845463)) = box36653_1_gram210_run8 := by decide +kernel

private def box36653_1_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram210_run8.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a08364536582a05260323261405182414380))).map Grid.toRows)
private def box36653_1_gram210_run16 : Option (Grid 11) := box36653_1_gram210_run16Rows.map Grid.ofRows
private theorem box36653_1_gram210_run16_eq : (box36653_1_gram210_run8.bind (run row36653Orientation.signs 8 0x40a64086a68560a4a08364536582a05260323261405182414380)) = box36653_1_gram210_run16 := by decide +kernel

private def box36653_1_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram210_run16.bind (run row36653Orientation.signs 5 0x40a64086a68560a4a083))).map Grid.toRows)
private def box36653_1_gram210_run24 : Option (Grid 11) := box36653_1_gram210_run24Rows.map Grid.ofRows
private theorem box36653_1_gram210_run24_eq : (box36653_1_gram210_run16.bind (run row36653Orientation.signs 5 0x40a64086a68560a4a083)) = box36653_1_gram210_run24 := by decide +kernel

private theorem box36653_1_gram210_run : box36653_1_gram208_right.bind (run row36653Orientation.signs 29 0x40a64086a68560a4a08364536582a052603232614051824143806120421032104286a685a2856184546364536582408153803180825081502150) = box36653_1_gram210_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x40a64086a68560a4a08364536582a052603232614051824143806120421032104286a685a2856184546364536582408153803180825081502150 box36653_1_gram210_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x40a64086a68560a4a08364536582a052603232614051824143806120421032104286a685a28561845463 box36653_1_gram210_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x40a64086a68560a4a08364536582a05260323261405182414380 box36653_1_gram210_run16_eq (box36653_1_gram210_run24_eq)))

def box36653_1_gram210 : Tree 11 := .close 29 0x40a64086a68560a4a08364536582a052603232614051824143806120421032104286a685a2856184546364536582408153803180825081502150
private theorem box36653_1_gram210_checked : box36653_1_gram210.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram208_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram210_run (by decide +kernel)

def box36653_1_gram208 : Tree 11 := .split 10 0x53a8a384605254a14380a1856582408182508150 0 5 (182118449849976) box36653_1_gram209 box36653_1_gram210
private theorem box36653_1_gram208_checked : box36653_1_gram208.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram202_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram208_run box36653_1_gram208_left_eq box36653_1_gram208_right_eq box36653_1_gram209_checked box36653_1_gram210_checked

def box36653_1_gram202 : Tree 11 := .split 3 0x531031808150 5 8 (-65487321938682) box36653_1_gram203 box36653_1_gram208
private theorem box36653_1_gram202_checked : box36653_1_gram202.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram198_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram202_run box36653_1_gram202_left_eq box36653_1_gram202_right_eq box36653_1_gram203_checked box36653_1_gram208_checked

def box36653_1_gram198 : Tree 11 := .split 1 0x2150 0 8 (65487321938682) box36653_1_gram199 box36653_1_gram202
private theorem box36653_1_gram198_checked : box36653_1_gram198.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram192_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram198_run box36653_1_gram198_left_eq box36653_1_gram198_right_eq box36653_1_gram199_checked box36653_1_gram202_checked

def box36653_1_gram192 : Tree 11 := .split 0 0x0 0 5 (169159435637610) box36653_1_gram193 box36653_1_gram198
private theorem box36653_1_gram192_checked : box36653_1_gram192.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram191_left = true :=
  Tree.checkToFrom_split_eq box36653_1_gram192_run box36653_1_gram192_left_eq box36653_1_gram192_right_eq box36653_1_gram193_checked box36653_1_gram198_checked

private def box36653_1_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram191_right.bind (run row36653Orientation.signs 8 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a3406520a08360434380421040515480a052605254a1405154a8a285a18582508150))).map Grid.toRows)
private def box36653_1_gram211_run0 : Option (Grid 11) := box36653_1_gram211_run0Rows.map Grid.ofRows
private theorem box36653_1_gram211_run0_eq : (box36653_1_gram191_right.bind (run row36653Orientation.signs 8 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a3406520a08360434380421040515480a052605254a1405154a8a285a18582508150)) = box36653_1_gram211_run0 := by decide +kernel

private def box36653_1_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram211_run0.bind (run row36653Orientation.signs 8 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a3406520a08360434380421040515480a052))).map Grid.toRows)
private def box36653_1_gram211_run8 : Option (Grid 11) := box36653_1_gram211_run8Rows.map Grid.ofRows
private theorem box36653_1_gram211_run8_eq : (box36653_1_gram211_run0.bind (run row36653Orientation.signs 8 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a3406520a08360434380421040515480a052)) = box36653_1_gram211_run8 := by decide +kernel

private def box36653_1_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram211_run8.bind (run row36653Orientation.signs 8 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a340))).map Grid.toRows)
private def box36653_1_gram211_run16 : Option (Grid 11) := box36653_1_gram211_run16Rows.map Grid.ofRows
private theorem box36653_1_gram211_run16_eq : (box36653_1_gram211_run8.bind (run row36653Orientation.signs 8 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a340)) = box36653_1_gram211_run16 := by decide +kernel

private def box36653_1_gram211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram211_run16.bind (run row36653Orientation.signs 8 0x5041542042634051504132405420426364323240428664323240428664a0a0526052))).map Grid.toRows)
private def box36653_1_gram211_run24 : Option (Grid 11) := box36653_1_gram211_run24Rows.map Grid.ofRows
private theorem box36653_1_gram211_run24_eq : (box36653_1_gram211_run16.bind (run row36653Orientation.signs 8 0x5041542042634051504132405420426364323240428664323240428664a0a0526052)) = box36653_1_gram211_run24 := by decide +kernel

private def box36653_1_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram211_run24.bind (run row36653Orientation.signs 8 0x504154204263405150413240542042636432))).map Grid.toRows)
private def box36653_1_gram211_run32 : Option (Grid 11) := box36653_1_gram211_run32Rows.map Grid.ofRows
private theorem box36653_1_gram211_run32_eq : (box36653_1_gram211_run24.bind (run row36653Orientation.signs 8 0x504154204263405150413240542042636432)) = box36653_1_gram211_run32 := by decide +kernel

private def box36653_1_gram211_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram211_run32.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_1_gram211_run40 : Option (Grid 11) := box36653_1_gram211_run40Rows.map Grid.ofRows
private theorem box36653_1_gram211_run40_eq : (box36653_1_gram211_run32.bind (run row36653Orientation.signs 1 0x5041)) = box36653_1_gram211_run40 := by decide +kernel

private theorem box36653_1_gram211_run : box36653_1_gram191_right.bind (run row36653Orientation.signs 41 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a3406520a08360434380421040515480a052605254a1405154a8a285a18582508150) = box36653_1_gram211_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a3406520a08360434380421040515480a052605254a1405154a8a285a18582508150 box36653_1_gram211_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a3406520a08360434380421040515480a052 box36653_1_gram211_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a340 box36653_1_gram211_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x5041542042634051504132405420426364323240428664323240428664a0a0526052 box36653_1_gram211_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x504154204263405150413240542042636432 box36653_1_gram211_run32_eq (box36653_1_gram211_run40_eq)))))

def box36653_1_gram211 : Tree 11 := .close 41 0x5041542042634051504132405420426364323240428664323240428664a0a05260523260a2406520428664a0a0836052a3406520a08360434380421040515480a052605254a1405154a8a285a18582508150
private theorem box36653_1_gram211_checked : box36653_1_gram211.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram191_right = true :=
  Tree.checkToFrom_close_eq box36653_1_gram211_run (by decide +kernel)

def box36653_1_gram191 : Tree 11 := .split 0 0x0 5 8 (-39569293513950) box36653_1_gram192 box36653_1_gram211
private theorem box36653_1_gram191_checked : box36653_1_gram191.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram183_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram191_run box36653_1_gram191_left_eq box36653_1_gram191_right_eq box36653_1_gram192_checked box36653_1_gram211_checked

def box36653_1_gram183 : Tree 11 := .split 1 0x2150 0 8 (39569293513950) box36653_1_gram184 box36653_1_gram191
private theorem box36653_1_gram183_checked : box36653_1_gram183.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram171_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram183_run box36653_1_gram183_left_eq box36653_1_gram183_right_eq box36653_1_gram184_checked box36653_1_gram191_checked

def box36653_1_gram171 : Tree 11 := .split 0 0x0 0 5 (143241407212878) box36653_1_gram172 box36653_1_gram183
theorem box36653_1_gram171_checked : box36653_1_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_1_gram101_right = true :=
  Tree.checkToFrom_split_eq box36653_1_gram171_run box36653_1_gram171_left_eq box36653_1_gram171_right_eq box36653_1_gram172_checked box36653_1_gram183_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
