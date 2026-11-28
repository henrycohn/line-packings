module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1121_left.bind (run row17503Orientation.signs 4 0x903191a8a28587a1))).map Grid.toRows)
private def box17503_14_gram1122_run0 : Option (Grid 11) := box17503_14_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1122_run0_eq : (box17503_14_gram1121_left.bind (run row17503Orientation.signs 4 0x903191a8a28587a1)) = box17503_14_gram1122_run0 := by decide +kernel

private theorem box17503_14_gram1122_run : box17503_14_gram1121_left.bind (run row17503Orientation.signs 4 0x903191a8a28587a1) = box17503_14_gram1122_run0 :=
  box17503_14_gram1122_run0_eq

private def box17503_14_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1122_run0 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram1122_left : Option (Grid 11) := box17503_14_gram1122_leftRows.map Grid.ofRows
private theorem box17503_14_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1122_run0 0 0 1 8 (176708850399454) false = box17503_14_gram1122_left := by decide +kernel

private def box17503_14_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1122_run0 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram1122_right : Option (Grid 11) := box17503_14_gram1122_rightRows.map Grid.ofRows
private theorem box17503_14_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1122_run0 0 0 1 8 (176708850399454) true = box17503_14_gram1122_right := by decide +kernel

private def box17503_14_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1122_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_14_gram1123_run0 : Option (Grid 11) := box17503_14_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1123_run0_eq : (box17503_14_gram1122_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_14_gram1123_run0 := by decide +kernel

private theorem box17503_14_gram1123_run : box17503_14_gram1122_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_14_gram1123_run0 :=
  box17503_14_gram1123_run0_eq

private def box17503_14_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1123_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1123_left : Option (Grid 11) := box17503_14_gram1123_leftRows.map Grid.ofRows
private theorem box17503_14_gram1123_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1123_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1123_left := by decide +kernel

private def box17503_14_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1123_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1123_right : Option (Grid 11) := box17503_14_gram1123_rightRows.map Grid.ofRows
private theorem box17503_14_gram1123_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1123_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1123_right := by decide +kernel

private def box17503_14_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1123_left.bind (run row17503Orientation.signs 6 0x90a1a0414031438184a1a941))).map Grid.toRows)
private def box17503_14_gram1124_run0 : Option (Grid 11) := box17503_14_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1124_run0_eq : (box17503_14_gram1123_left.bind (run row17503Orientation.signs 6 0x90a1a0414031438184a1a941)) = box17503_14_gram1124_run0 := by decide +kernel

private theorem box17503_14_gram1124_run : box17503_14_gram1123_left.bind (run row17503Orientation.signs 6 0x90a1a0414031438184a1a941) = box17503_14_gram1124_run0 :=
  box17503_14_gram1124_run0_eq

private def box17503_14_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1124_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1124_left : Option (Grid 11) := box17503_14_gram1124_leftRows.map Grid.ofRows
private theorem box17503_14_gram1124_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1124_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram1124_left := by decide +kernel

private def box17503_14_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1124_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1124_right : Option (Grid 11) := box17503_14_gram1124_rightRows.map Grid.ofRows
private theorem box17503_14_gram1124_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1124_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram1124_right := by decide +kernel

private def box17503_14_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1124_left.bind (run row17503Orientation.signs 8 0x619464a961a9a94195a853a891a887a1a381))).map Grid.toRows)
private def box17503_14_gram1125_run0 : Option (Grid 11) := box17503_14_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1125_run0_eq : (box17503_14_gram1124_left.bind (run row17503Orientation.signs 8 0x619464a961a9a94195a853a891a887a1a381)) = box17503_14_gram1125_run0 := by decide +kernel

private def box17503_14_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1125_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_14_gram1125_run8 : Option (Grid 11) := box17503_14_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1125_run8_eq : (box17503_14_gram1125_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_14_gram1125_run8 := by decide +kernel

private theorem box17503_14_gram1125_run : box17503_14_gram1124_left.bind (run row17503Orientation.signs 9 0x619464a961a9a94195a853a891a887a1a381) = box17503_14_gram1125_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x619464a961a9a94195a853a891a887a1a381 box17503_14_gram1125_run0_eq (box17503_14_gram1125_run8_eq)

private def box17503_14_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1125_run8 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1125_left : Option (Grid 11) := box17503_14_gram1125_leftRows.map Grid.ofRows
private theorem box17503_14_gram1125_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1125_run8 0 0 1 8 (164730420639040) false = box17503_14_gram1125_left := by decide +kernel

private def box17503_14_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1125_run8 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1125_right : Option (Grid 11) := box17503_14_gram1125_rightRows.map Grid.ofRows
private theorem box17503_14_gram1125_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1125_run8 0 0 1 8 (164730420639040) true = box17503_14_gram1125_right := by decide +kernel

private def box17503_14_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1125_left.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a154a170a14381867153a851a8519895a3718384a140a1a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram1126_run0 : Option (Grid 11) := box17503_14_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1126_run0_eq : (box17503_14_gram1125_left.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a154a170a14381867153a851a8519895a3718384a140a1a3819381a08190818031)) = box17503_14_gram1126_run0 := by decide +kernel

private def box17503_14_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1126_run0.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a154a170a14381867153a851a8519895a3))).map Grid.toRows)
private def box17503_14_gram1126_run8 : Option (Grid 11) := box17503_14_gram1126_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1126_run8_eq : (box17503_14_gram1126_run0.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a154a170a14381867153a851a8519895a3)) = box17503_14_gram1126_run8 := by decide +kernel

private def box17503_14_gram1126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1126_run8.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a1))).map Grid.toRows)
private def box17503_14_gram1126_run16 : Option (Grid 11) := box17503_14_gram1126_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1126_run16_eq : (box17503_14_gram1126_run8.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a1)) = box17503_14_gram1126_run16 := by decide +kernel

private def box17503_14_gram1126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1126_run16.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a1))).map Grid.toRows)
private def box17503_14_gram1126_run24 : Option (Grid 11) := box17503_14_gram1126_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1126_run24_eq : (box17503_14_gram1126_run16.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a1)) = box17503_14_gram1126_run24 := by decide +kernel

private def box17503_14_gram1126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1126_run24.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480))).map Grid.toRows)
private def box17503_14_gram1126_run32 : Option (Grid 11) := box17503_14_gram1126_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1126_run32_eq : (box17503_14_gram1126_run24.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480)) = box17503_14_gram1126_run32 := by decide +kernel

private def box17503_14_gram1126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1126_run32.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a064806120))).map Grid.toRows)
private def box17503_14_gram1126_run40 : Option (Grid 11) := box17503_14_gram1126_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1126_run40_eq : (box17503_14_gram1126_run32.bind (run row17503Orientation.signs 8 0x40969076609460849062605292a160a1a67186716571a25121a064806120)) = box17503_14_gram1126_run40 := by decide +kernel

private def box17503_14_gram1126_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1126_run40.bind (run row17503Orientation.signs 7 0x40969076609460849062605292a1))).map Grid.toRows)
private def box17503_14_gram1126_run48 : Option (Grid 11) := box17503_14_gram1126_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1126_run48_eq : (box17503_14_gram1126_run40.bind (run row17503Orientation.signs 7 0x40969076609460849062605292a1)) = box17503_14_gram1126_run48 := by decide +kernel

private theorem box17503_14_gram1126_run : box17503_14_gram1125_left.bind (run row17503Orientation.signs 55 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a154a170a14381867153a851a8519895a3718384a140a1a3819381a08190818031) = box17503_14_gram1126_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a154a170a14381867153a851a8519895a3718384a140a1a3819381a08190818031 box17503_14_gram1126_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a154a170a14381867153a851a8519895a3 box17503_14_gram1126_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a1 box17503_14_gram1126_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a1 box17503_14_gram1126_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480 box17503_14_gram1126_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x40969076609460849062605292a160a1a67186716571a25121a064806120 box17503_14_gram1126_run40_eq (box17503_14_gram1126_run48_eq))))))

def box17503_14_gram1126 : Tree 11 := .close 55 0x40969076609460849062605292a160a1a67186716571a25121a0648061209276619460526571a251725121a06480605275a16571a25121a05198504375a154a1a041403195a85198a697954397a154a170a14381867153a851a8519895a3718384a140a1a3819381a08190818031
private theorem box17503_14_gram1126_checked : box17503_14_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1125_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1126_run (by decide +kernel)

private def box17503_14_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1125_right.bind (run row17503Orientation.signs 8 0x8132328182312130321032a882a521a0a210a098a381a08190818031))).map Grid.toRows)
private def box17503_14_gram1127_run0 : Option (Grid 11) := box17503_14_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1127_run0_eq : (box17503_14_gram1125_right.bind (run row17503Orientation.signs 8 0x8132328182312130321032a882a521a0a210a098a381a08190818031)) = box17503_14_gram1127_run0 := by decide +kernel

private def box17503_14_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1127_run0.bind (run row17503Orientation.signs 6 0x8132328182312130321032a8))).map Grid.toRows)
private def box17503_14_gram1127_run8 : Option (Grid 11) := box17503_14_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1127_run8_eq : (box17503_14_gram1127_run0.bind (run row17503Orientation.signs 6 0x8132328182312130321032a8)) = box17503_14_gram1127_run8 := by decide +kernel

private theorem box17503_14_gram1127_run : box17503_14_gram1125_right.bind (run row17503Orientation.signs 14 0x8132328182312130321032a882a521a0a210a098a381a08190818031) = box17503_14_gram1127_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8132328182312130321032a882a521a0a210a098a381a08190818031 box17503_14_gram1127_run0_eq (box17503_14_gram1127_run8_eq)

def box17503_14_gram1127 : Tree 11 := .close 14 0x8132328182312130321032a882a521a0a210a098a381a08190818031
private theorem box17503_14_gram1127_checked : box17503_14_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1125_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1127_run (by decide +kernel)

def box17503_14_gram1125 : Tree 11 := .split 9 0x619464a961a9a94195a853a891a887a1a381 1 8 (164730420639040) box17503_14_gram1126 box17503_14_gram1127
private theorem box17503_14_gram1125_checked : box17503_14_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1124_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1125_run box17503_14_gram1125_left_eq box17503_14_gram1125_right_eq box17503_14_gram1126_checked box17503_14_gram1127_checked

private theorem box17503_14_gram1128_run : box17503_14_gram1124_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1124_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1124_right

private def box17503_14_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1124_right 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1128_left : Option (Grid 11) := box17503_14_gram1128_leftRows.map Grid.ofRows
private theorem box17503_14_gram1128_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1124_right 0 0 1 8 (164730420639040) false = box17503_14_gram1128_left := by decide +kernel

private def box17503_14_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1124_right 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1128_right : Option (Grid 11) := box17503_14_gram1128_rightRows.map Grid.ofRows
private theorem box17503_14_gram1128_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1124_right 0 0 1 8 (164730420639040) true = box17503_14_gram1128_right := by decide +kernel

private def box17503_14_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1128_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a14031438153a851a8718384a1a38193818031))).map Grid.toRows)
private def box17503_14_gram1129_run0 : Option (Grid 11) := box17503_14_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1129_run0_eq : (box17503_14_gram1128_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a14031438153a851a8718384a1a38193818031)) = box17503_14_gram1129_run0 := by decide +kernel

private def box17503_14_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1129_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a14031))).map Grid.toRows)
private def box17503_14_gram1129_run8 : Option (Grid 11) := box17503_14_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1129_run8_eq : (box17503_14_gram1129_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a14031)) = box17503_14_gram1129_run8 := by decide +kernel

private def box17503_14_gram1129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1129_run8.bind (run row17503Orientation.signs 2 0x51989543))).map Grid.toRows)
private def box17503_14_gram1129_run16 : Option (Grid 11) := box17503_14_gram1129_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1129_run16_eq : (box17503_14_gram1129_run8.bind (run row17503Orientation.signs 2 0x51989543)) = box17503_14_gram1129_run16 := by decide +kernel

private theorem box17503_14_gram1129_run : box17503_14_gram1128_left.bind (run row17503Orientation.signs 18 0x5198954354a15198954354a15198954354a14031438153a851a8718384a1a38193818031) = box17503_14_gram1129_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x5198954354a15198954354a15198954354a14031438153a851a8718384a1a38193818031 box17503_14_gram1129_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x5198954354a15198954354a15198954354a14031 box17503_14_gram1129_run8_eq (box17503_14_gram1129_run16_eq))

private def box17503_14_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1129_run16 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1129_left : Option (Grid 11) := box17503_14_gram1129_leftRows.map Grid.ofRows
private theorem box17503_14_gram1129_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1129_run16 0 0 1 10 (108203419743134) false = box17503_14_gram1129_left := by decide +kernel

private def box17503_14_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1129_run16 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1129_right : Option (Grid 11) := box17503_14_gram1129_rightRows.map Grid.ofRows
private theorem box17503_14_gram1129_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1129_run16 0 0 1 10 (108203419743134) true = box17503_14_gram1129_right := by decide +kernel

private def box17503_14_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1129_left.bind (run row17503Orientation.signs 8 0xa25121305120a210321032a921a9927692a1a251725121a075a1a25121a051a850a85198954397a154a1a081a941a041))).map Grid.toRows)
private def box17503_14_gram1130_run0 : Option (Grid 11) := box17503_14_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1130_run0_eq : (box17503_14_gram1129_left.bind (run row17503Orientation.signs 8 0xa25121305120a210321032a921a9927692a1a251725121a075a1a25121a051a850a85198954397a154a1a081a941a041)) = box17503_14_gram1130_run0 := by decide +kernel

private def box17503_14_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1130_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321032a921a9927692a1a251725121a075a1a25121a051a8))).map Grid.toRows)
private def box17503_14_gram1130_run8 : Option (Grid 11) := box17503_14_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1130_run8_eq : (box17503_14_gram1130_run0.bind (run row17503Orientation.signs 8 0xa25121305120a210321032a921a9927692a1a251725121a075a1a25121a051a8)) = box17503_14_gram1130_run8 := by decide +kernel

private def box17503_14_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1130_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321032a921a99276))).map Grid.toRows)
private def box17503_14_gram1130_run16 : Option (Grid 11) := box17503_14_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1130_run16_eq : (box17503_14_gram1130_run8.bind (run row17503Orientation.signs 8 0xa25121305120a210321032a921a99276)) = box17503_14_gram1130_run16 := by decide +kernel

private theorem box17503_14_gram1130_run : box17503_14_gram1129_left.bind (run row17503Orientation.signs 24 0xa25121305120a210321032a921a9927692a1a251725121a075a1a25121a051a850a85198954397a154a1a081a941a041) = box17503_14_gram1130_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa25121305120a210321032a921a9927692a1a251725121a075a1a25121a051a850a85198954397a154a1a081a941a041 box17503_14_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121305120a210321032a921a9927692a1a251725121a075a1a25121a051a8 box17503_14_gram1130_run8_eq (box17503_14_gram1130_run16_eq))

def box17503_14_gram1130 : Tree 11 := .close 24 0xa25121305120a210321032a921a9927692a1a251725121a075a1a25121a051a850a85198954397a154a1a081a941a041
private theorem box17503_14_gram1130_checked : box17503_14_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1129_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1130_run (by decide +kernel)

private def box17503_14_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1129_right.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781938143819081a94153a891a8519891a47183954387a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1131_run0 : Option (Grid 11) := box17503_14_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1131_run0_eq : (box17503_14_gram1129_right.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781938143819081a94153a891a8519891a47183954387a184a154a140a1a381a081)) = box17503_14_gram1131_run0 := by decide +kernel

private def box17503_14_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1131_run0.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781938143819081a94153a891a8519891a4))).map Grid.toRows)
private def box17503_14_gram1131_run8 : Option (Grid 11) := box17503_14_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1131_run8_eq : (box17503_14_gram1131_run0.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781938143819081a94153a891a8519891a4)) = box17503_14_gram1131_run8 := by decide +kernel

private def box17503_14_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1131_run8.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781))).map Grid.toRows)
private def box17503_14_gram1131_run16 : Option (Grid 11) := box17503_14_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1131_run16_eq : (box17503_14_gram1131_run8.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781)) = box17503_14_gram1131_run16 := by decide +kernel

private def box17503_14_gram1131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1131_run16.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a8))).map Grid.toRows)
private def box17503_14_gram1131_run24 : Option (Grid 11) := box17503_14_gram1131_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1131_run24_eq : (box17503_14_gram1131_run16.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a8)) = box17503_14_gram1131_run24 := by decide +kernel

private def box17503_14_gram1131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1131_run24.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194))).map Grid.toRows)
private def box17503_14_gram1131_run32 : Option (Grid 11) := box17503_14_gram1131_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1131_run32_eq : (box17503_14_gram1131_run24.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194)) = box17503_14_gram1131_run32 := by decide +kernel

private def box17503_14_gram1131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1131_run32.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a671657161206194))).map Grid.toRows)
private def box17503_14_gram1131_run40 : Option (Grid 11) := box17503_14_gram1131_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1131_run40_eq : (box17503_14_gram1131_run32.bind (run row17503Orientation.signs 8 0x86408630631061a960a990766052a671657161206194)) = box17503_14_gram1131_run40 := by decide +kernel

private def box17503_14_gram1131_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1131_run40.bind (run row17503Orientation.signs 3 0x864086306310))).map Grid.toRows)
private def box17503_14_gram1131_run48 : Option (Grid 11) := box17503_14_gram1131_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1131_run48_eq : (box17503_14_gram1131_run40.bind (run row17503Orientation.signs 3 0x864086306310)) = box17503_14_gram1131_run48 := by decide +kernel

private theorem box17503_14_gram1131_run : box17503_14_gram1129_right.bind (run row17503Orientation.signs 51 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781938143819081a94153a891a8519891a47183954387a184a154a140a1a381a081) = box17503_14_gram1131_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781938143819081a94153a891a8519891a47183954387a184a154a140a1a381a081 box17503_14_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781938143819081a94153a891a8519891a4 box17503_14_gram1131_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781 box17503_14_gram1131_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a8 box17503_14_gram1131_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194 box17503_14_gram1131_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x86408630631061a960a990766052a671657161206194 box17503_14_gram1131_run40_eq (box17503_14_gram1131_run48_eq))))))

def box17503_14_gram1131 : Tree 11 := .close 51 0x86408630631061a960a990766052a6716571612061946480605275a18671657121a051986194504375a154a1a041403164a961a995a851a85198a697954397a154a170a19781938143819081a94153a891a8519891a47183954387a184a154a140a1a381a081
private theorem box17503_14_gram1131_checked : box17503_14_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1129_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1131_run (by decide +kernel)

def box17503_14_gram1129 : Tree 11 := .split 18 0x5198954354a15198954354a15198954354a14031438153a851a8718384a1a38193818031 1 10 (108203419743134) box17503_14_gram1130 box17503_14_gram1131
private theorem box17503_14_gram1129_checked : box17503_14_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1128_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1129_run box17503_14_gram1129_left_eq box17503_14_gram1129_right_eq box17503_14_gram1130_checked box17503_14_gram1131_checked

private def box17503_14_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1128_right.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031))).map Grid.toRows)
private def box17503_14_gram1132_run0 : Option (Grid 11) := box17503_14_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1132_run0_eq : (box17503_14_gram1128_right.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031)) = box17503_14_gram1132_run0 := by decide +kernel

private def box17503_14_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1132_run0.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a8))).map Grid.toRows)
private def box17503_14_gram1132_run8 : Option (Grid 11) := box17503_14_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1132_run8_eq : (box17503_14_gram1132_run0.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a8)) = box17503_14_gram1132_run8 := by decide +kernel

private def box17503_14_gram1132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1132_run8.bind (run row17503Orientation.signs 4 0x5198a041403195a8))).map Grid.toRows)
private def box17503_14_gram1132_run16 : Option (Grid 11) := box17503_14_gram1132_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1132_run16_eq : (box17503_14_gram1132_run8.bind (run row17503Orientation.signs 4 0x5198a041403195a8)) = box17503_14_gram1132_run16 := by decide +kernel

private theorem box17503_14_gram1132_run : box17503_14_gram1128_right.bind (run row17503Orientation.signs 20 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031) = box17503_14_gram1132_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031 box17503_14_gram1132_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x5198a041403195a8954354a193814381a94153a891a851a8 box17503_14_gram1132_run8_eq (box17503_14_gram1132_run16_eq))

private def box17503_14_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1132_run16 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1132_left : Option (Grid 11) := box17503_14_gram1132_leftRows.map Grid.ofRows
private theorem box17503_14_gram1132_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1132_run16 0 0 1 10 (108203419743134) false = box17503_14_gram1132_left := by decide +kernel

private def box17503_14_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1132_run16 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1132_right : Option (Grid 11) := box17503_14_gram1132_rightRows.map Grid.ofRows
private theorem box17503_14_gram1132_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1132_run16 0 0 1 10 (108203419743134) true = box17503_14_gram1132_right := by decide +kernel

private def box17503_14_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1132_left.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a953a851a8729697a175a184a174a154a192a140a1a381a251a941a341a04121a0))).map Grid.toRows)
private def box17503_14_gram1133_run0 : Option (Grid 11) := box17503_14_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1133_run0_eq : (box17503_14_gram1132_left.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a953a851a8729697a175a184a174a154a192a140a1a381a251a941a341a04121a0)) = box17503_14_gram1133_run0 := by decide +kernel

private def box17503_14_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1133_run0.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a953a851a8729697a175a184a174a154a1))).map Grid.toRows)
private def box17503_14_gram1133_run8 : Option (Grid 11) := box17503_14_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1133_run8_eq : (box17503_14_gram1133_run0.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a953a851a8729697a175a184a174a154a1)) = box17503_14_gram1133_run8 := by decide +kernel

private def box17503_14_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1133_run8.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a9))).map Grid.toRows)
private def box17503_14_gram1133_run16 : Option (Grid 11) := box17503_14_gram1133_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1133_run16_eq : (box17503_14_gram1133_run8.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a9)) = box17503_14_gram1133_run16 := by decide +kernel

private def box17503_14_gram1133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1133_run16.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a0321042766194))).map Grid.toRows)
private def box17503_14_gram1133_run24 : Option (Grid 11) := box17503_14_gram1133_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1133_run24_eq : (box17503_14_gram1133_run16.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a0321042766194)) = box17503_14_gram1133_run24 := by decide +kernel

private def box17503_14_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1133_run24.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a18671))).map Grid.toRows)
private def box17503_14_gram1133_run32 : Option (Grid 11) := box17503_14_gram1133_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1133_run32_eq : (box17503_14_gram1133_run24.bind (run row17503Orientation.signs 8 0x217661947251648021306120321032a99276a2858243605242a18671)) = box17503_14_gram1133_run32 := by decide +kernel

private def box17503_14_gram1133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1133_run32.bind (run row17503Orientation.signs 6 0x217661947251648021306120))).map Grid.toRows)
private def box17503_14_gram1133_run40 : Option (Grid 11) := box17503_14_gram1133_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1133_run40_eq : (box17503_14_gram1133_run32.bind (run row17503Orientation.signs 6 0x217661947251648021306120)) = box17503_14_gram1133_run40 := by decide +kernel

private theorem box17503_14_gram1133_run : box17503_14_gram1132_left.bind (run row17503Orientation.signs 46 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a953a851a8729697a175a184a174a154a192a140a1a381a251a941a341a04121a0) = box17503_14_gram1133_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a953a851a8729697a175a184a174a154a192a140a1a381a251a941a341a04121a0 box17503_14_gram1133_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a953a851a8729697a175a184a174a154a1 box17503_14_gram1133_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a9 box17503_14_gram1133_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a0321042766194 box17503_14_gram1133_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x217661947251648021306120321032a99276a2858243605242a18671 box17503_14_gram1133_run32_eq (box17503_14_gram1133_run40_eq)))))

def box17503_14_gram1133 : Tree 11 := .close 46 0x217661947251648021306120321032a99276a2858243605242a186716571a2517251403121a032104276619450434381a2517251425121a064a961a953a851a8729697a175a184a174a154a192a140a1a381a251a941a341a04121a0
private theorem box17503_14_gram1133_checked : box17503_14_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1132_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1133_run (by decide +kernel)

private def box17503_14_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1132_right.bind (run row17503Orientation.signs 8 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a5619497a175a193813251a94121a0a21064a961a953a891a851a8519891a4a381a081))).map Grid.toRows)
private def box17503_14_gram1134_run0 : Option (Grid 11) := box17503_14_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1134_run0_eq : (box17503_14_gram1132_right.bind (run row17503Orientation.signs 8 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a5619497a175a193813251a94121a0a21064a961a953a891a851a8519891a4a381a081)) = box17503_14_gram1134_run0 := by decide +kernel

private def box17503_14_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1134_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a5619497a175a193813251a94121a0a21064a9))).map Grid.toRows)
private def box17503_14_gram1134_run8 : Option (Grid 11) := box17503_14_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1134_run8_eq : (box17503_14_gram1134_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a5619497a175a193813251a94121a0a21064a9)) = box17503_14_gram1134_run8 := by decide +kernel

private def box17503_14_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1134_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a56194))).map Grid.toRows)
private def box17503_14_gram1134_run16 : Option (Grid 11) := box17503_14_gram1134_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1134_run16_eq : (box17503_14_gram1134_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a56194)) = box17503_14_gram1134_run16 := by decide +kernel

private def box17503_14_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1134_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a2969276a28592a1a671a251))).map Grid.toRows)
private def box17503_14_gram1134_run24 : Option (Grid 11) := box17503_14_gram1134_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1134_run24_eq : (box17503_14_gram1134_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a2969276a28592a1a671a251)) = box17503_14_gram1134_run24 := by decide +kernel

private def box17503_14_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1134_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_14_gram1134_run32 : Option (Grid 11) := box17503_14_gram1134_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1134_run32_eq : (box17503_14_gram1134_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_14_gram1134_run32 := by decide +kernel

private theorem box17503_14_gram1134_run : box17503_14_gram1132_right.bind (run row17503Orientation.signs 33 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a5619497a175a193813251a94121a0a21064a961a953a891a851a8519891a4a381a081) = box17503_14_gram1134_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a5619497a175a193813251a94121a0a21064a961a953a891a851a8519891a4a381a081 box17503_14_gram1134_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a5619497a175a193813251a94121a0a21064a9 box17503_14_gram1134_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a56194 box17503_14_gram1134_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9a2969276a28592a1a671a251 box17503_14_gram1134_run24_eq (box17503_14_gram1134_run32_eq))))

def box17503_14_gram1134 : Tree 11 := .close 33 0x321032a921a9a2969276a28592a1a671a25172518231218021303210a69782a5619497a175a193813251a94121a0a21064a961a953a891a851a8519891a4a381a081
private theorem box17503_14_gram1134_checked : box17503_14_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1132_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1134_run (by decide +kernel)

def box17503_14_gram1132 : Tree 11 := .split 20 0x5198a041403195a8954354a193814381a94153a891a851a87483718387a184a1a381a08184318031 1 10 (108203419743134) box17503_14_gram1133 box17503_14_gram1134
private theorem box17503_14_gram1132_checked : box17503_14_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1128_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1132_run box17503_14_gram1132_left_eq box17503_14_gram1132_right_eq box17503_14_gram1133_checked box17503_14_gram1134_checked

def box17503_14_gram1128 : Tree 11 := .split 0 0x0 1 8 (164730420639040) box17503_14_gram1129 box17503_14_gram1132
private theorem box17503_14_gram1128_checked : box17503_14_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1124_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1128_run box17503_14_gram1128_left_eq box17503_14_gram1128_right_eq box17503_14_gram1129_checked box17503_14_gram1132_checked

def box17503_14_gram1124 : Tree 11 := .split 6 0x90a1a0414031438184a1a941 8 10 (-139024183135517) box17503_14_gram1125 box17503_14_gram1128
private theorem box17503_14_gram1124_checked : box17503_14_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1123_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1124_run box17503_14_gram1124_left_eq box17503_14_gram1124_right_eq box17503_14_gram1125_checked box17503_14_gram1128_checked

private def box17503_14_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1123_right.bind (run row17503Orientation.signs 8 0x619495a364a961a953a89381a371a941903191a891a4718387a184a1))).map Grid.toRows)
private def box17503_14_gram1135_run0 : Option (Grid 11) := box17503_14_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1135_run0_eq : (box17503_14_gram1123_right.bind (run row17503Orientation.signs 8 0x619495a364a961a953a89381a371a941903191a891a4718387a184a1)) = box17503_14_gram1135_run0 := by decide +kernel

private def box17503_14_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1135_run0.bind (run row17503Orientation.signs 6 0x619495a364a961a953a89381))).map Grid.toRows)
private def box17503_14_gram1135_run8 : Option (Grid 11) := box17503_14_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1135_run8_eq : (box17503_14_gram1135_run0.bind (run row17503Orientation.signs 6 0x619495a364a961a953a89381)) = box17503_14_gram1135_run8 := by decide +kernel

private theorem box17503_14_gram1135_run : box17503_14_gram1123_right.bind (run row17503Orientation.signs 14 0x619495a364a961a953a89381a371a941903191a891a4718387a184a1) = box17503_14_gram1135_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619495a364a961a953a89381a371a941903191a891a4718387a184a1 box17503_14_gram1135_run0_eq (box17503_14_gram1135_run8_eq)

private def box17503_14_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1135_run8 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram1135_left : Option (Grid 11) := box17503_14_gram1135_leftRows.map Grid.ofRows
private theorem box17503_14_gram1135_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1135_run8 0 0 8 10 (-139024183135517) false = box17503_14_gram1135_left := by decide +kernel

private def box17503_14_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1135_run8 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram1135_right : Option (Grid 11) := box17503_14_gram1135_rightRows.map Grid.ofRows
private theorem box17503_14_gram1135_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1135_run8 0 0 8 10 (-139024183135517) true = box17503_14_gram1135_right := by decide +kernel

private def box17503_14_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1135_left.bind (run row17503Orientation.signs 8 0x321032a8218682a5a285619421a086906480a210a09660846052a6718671657151985098619464a961a995a8a697a941903175a893a891a887a184a140a1a381))).map Grid.toRows)
private def box17503_14_gram1136_run0 : Option (Grid 11) := box17503_14_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1136_run0_eq : (box17503_14_gram1135_left.bind (run row17503Orientation.signs 8 0x321032a8218682a5a285619421a086906480a210a09660846052a6718671657151985098619464a961a995a8a697a941903175a893a891a887a184a140a1a381)) = box17503_14_gram1136_run0 := by decide +kernel

private def box17503_14_gram1136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1136_run0.bind (run row17503Orientation.signs 8 0x321032a8218682a5a285619421a086906480a210a09660846052a6718671657151985098619464a961a995a8a697a941))).map Grid.toRows)
private def box17503_14_gram1136_run8 : Option (Grid 11) := box17503_14_gram1136_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1136_run8_eq : (box17503_14_gram1136_run0.bind (run row17503Orientation.signs 8 0x321032a8218682a5a285619421a086906480a210a09660846052a6718671657151985098619464a961a995a8a697a941)) = box17503_14_gram1136_run8 := by decide +kernel

private def box17503_14_gram1136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1136_run8.bind (run row17503Orientation.signs 8 0x321032a8218682a5a285619421a086906480a210a09660846052a67186716571))).map Grid.toRows)
private def box17503_14_gram1136_run16 : Option (Grid 11) := box17503_14_gram1136_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1136_run16_eq : (box17503_14_gram1136_run8.bind (run row17503Orientation.signs 8 0x321032a8218682a5a285619421a086906480a210a09660846052a67186716571)) = box17503_14_gram1136_run16 := by decide +kernel

private def box17503_14_gram1136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1136_run16.bind (run row17503Orientation.signs 8 0x321032a8218682a5a285619421a08690))).map Grid.toRows)
private def box17503_14_gram1136_run24 : Option (Grid 11) := box17503_14_gram1136_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1136_run24_eq : (box17503_14_gram1136_run16.bind (run row17503Orientation.signs 8 0x321032a8218682a5a285619421a08690)) = box17503_14_gram1136_run24 := by decide +kernel

private theorem box17503_14_gram1136_run : box17503_14_gram1135_left.bind (run row17503Orientation.signs 32 0x321032a8218682a5a285619421a086906480a210a09660846052a6718671657151985098619464a961a995a8a697a941903175a893a891a887a184a140a1a381) = box17503_14_gram1136_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a8218682a5a285619421a086906480a210a09660846052a6718671657151985098619464a961a995a8a697a941903175a893a891a887a184a140a1a381 box17503_14_gram1136_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a8218682a5a285619421a086906480a210a09660846052a6718671657151985098619464a961a995a8a697a941 box17503_14_gram1136_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a8218682a5a285619421a086906480a210a09660846052a67186716571 box17503_14_gram1136_run16_eq (box17503_14_gram1136_run24_eq)))

def box17503_14_gram1136 : Tree 11 := .close 32 0x321032a8218682a5a285619421a086906480a210a09660846052a6718671657151985098619464a961a995a8a697a941903175a893a891a887a184a140a1a381
private theorem box17503_14_gram1136_checked : box17503_14_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1135_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1136_run (by decide +kernel)

private def box17503_14_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1135_right.bind (run row17503Orientation.signs 3 0x75a1519895a8))).map Grid.toRows)
private def box17503_14_gram1137_run0 : Option (Grid 11) := box17503_14_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1137_run0_eq : (box17503_14_gram1135_right.bind (run row17503Orientation.signs 3 0x75a1519895a8)) = box17503_14_gram1137_run0 := by decide +kernel

private theorem box17503_14_gram1137_run : box17503_14_gram1135_right.bind (run row17503Orientation.signs 3 0x75a1519895a8) = box17503_14_gram1137_run0 :=
  box17503_14_gram1137_run0_eq

private def box17503_14_gram1137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1137_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram1137_left : Option (Grid 11) := box17503_14_gram1137_leftRows.map Grid.ofRows
private theorem box17503_14_gram1137_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1137_run0 0 0 1 8 (164730420639040) false = box17503_14_gram1137_left := by decide +kernel

private def box17503_14_gram1137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1137_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram1137_right : Option (Grid 11) := box17503_14_gram1137_rightRows.map Grid.ofRows
private theorem box17503_14_gram1137_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1137_run0 0 0 1 8 (164730420639040) true = box17503_14_gram1137_right := by decide +kernel

private def box17503_14_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1137_left.bind (run row17503Orientation.signs 8 0x94616480618086106194608460528690648050989076605265714031504397a175a154a170a143818671403153a85198718384a140a1a3814381a08190818031))).map Grid.toRows)
private def box17503_14_gram1138_run0 : Option (Grid 11) := box17503_14_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1138_run0_eq : (box17503_14_gram1137_left.bind (run row17503Orientation.signs 8 0x94616480618086106194608460528690648050989076605265714031504397a175a154a170a143818671403153a85198718384a140a1a3814381a08190818031)) = box17503_14_gram1138_run0 := by decide +kernel

private def box17503_14_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1138_run0.bind (run row17503Orientation.signs 8 0x94616480618086106194608460528690648050989076605265714031504397a175a154a170a143818671403153a85198))).map Grid.toRows)
private def box17503_14_gram1138_run8 : Option (Grid 11) := box17503_14_gram1138_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1138_run8_eq : (box17503_14_gram1138_run0.bind (run row17503Orientation.signs 8 0x94616480618086106194608460528690648050989076605265714031504397a175a154a170a143818671403153a85198)) = box17503_14_gram1138_run8 := by decide +kernel

private def box17503_14_gram1138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1138_run8.bind (run row17503Orientation.signs 8 0x94616480618086106194608460528690648050989076605265714031504397a1))).map Grid.toRows)
private def box17503_14_gram1138_run16 : Option (Grid 11) := box17503_14_gram1138_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1138_run16_eq : (box17503_14_gram1138_run8.bind (run row17503Orientation.signs 8 0x94616480618086106194608460528690648050989076605265714031504397a1)) = box17503_14_gram1138_run16 := by decide +kernel

private def box17503_14_gram1138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1138_run16.bind (run row17503Orientation.signs 8 0x94616480618086106194608460528690))).map Grid.toRows)
private def box17503_14_gram1138_run24 : Option (Grid 11) := box17503_14_gram1138_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1138_run24_eq : (box17503_14_gram1138_run16.bind (run row17503Orientation.signs 8 0x94616480618086106194608460528690)) = box17503_14_gram1138_run24 := by decide +kernel

private theorem box17503_14_gram1138_run : box17503_14_gram1137_left.bind (run row17503Orientation.signs 32 0x94616480618086106194608460528690648050989076605265714031504397a175a154a170a143818671403153a85198718384a140a1a3814381a08190818031) = box17503_14_gram1138_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x94616480618086106194608460528690648050989076605265714031504397a175a154a170a143818671403153a85198718384a140a1a3814381a08190818031 box17503_14_gram1138_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x94616480618086106194608460528690648050989076605265714031504397a175a154a170a143818671403153a85198 box17503_14_gram1138_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x94616480618086106194608460528690648050989076605265714031504397a1 box17503_14_gram1138_run16_eq (box17503_14_gram1138_run24_eq)))

def box17503_14_gram1138 : Tree 11 := .close 32 0x94616480618086106194608460528690648050989076605265714031504397a175a154a170a143818671403153a85198718384a140a1a3814381a08190818031
private theorem box17503_14_gram1138_checked : box17503_14_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1137_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1138_run (by decide +kernel)

private def box17503_14_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1137_right.bind (run row17503Orientation.signs 8 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0a21053a891a851a890a85198a09887a184a140a1a3814381a081908184318031))).map Grid.toRows)
private def box17503_14_gram1139_run0 : Option (Grid 11) := box17503_14_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1139_run0_eq : (box17503_14_gram1137_right.bind (run row17503Orientation.signs 8 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0a21053a891a851a890a85198a09887a184a140a1a3814381a081908184318031)) = box17503_14_gram1139_run0 := by decide +kernel

private def box17503_14_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1139_run0.bind (run row17503Orientation.signs 8 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0a21053a891a851a890a85198a09887a1))).map Grid.toRows)
private def box17503_14_gram1139_run8 : Option (Grid 11) := box17503_14_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1139_run8_eq : (box17503_14_gram1139_run0.bind (run row17503Orientation.signs 8 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0a21053a891a851a890a85198a09887a1)) = box17503_14_gram1139_run8 := by decide +kernel

private def box17503_14_gram1139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1139_run8.bind (run row17503Orientation.signs 8 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0))).map Grid.toRows)
private def box17503_14_gram1139_run16 : Option (Grid 11) := box17503_14_gram1139_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1139_run16_eq : (box17503_14_gram1139_run8.bind (run row17503Orientation.signs 8 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0)) = box17503_14_gram1139_run16 := by decide +kernel

private def box17503_14_gram1139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1139_run16.bind (run row17503Orientation.signs 8 0x8064865454a360826521869064802130321061a932a8a39882a560529381))).map Grid.toRows)
private def box17503_14_gram1139_run24 : Option (Grid 11) := box17503_14_gram1139_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1139_run24_eq : (box17503_14_gram1139_run16.bind (run row17503Orientation.signs 8 0x8064865454a360826521869064802130321061a932a8a39882a560529381)) = box17503_14_gram1139_run24 := by decide +kernel

private def box17503_14_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1139_run24.bind (run row17503Orientation.signs 7 0x8064865454a36082652186906480))).map Grid.toRows)
private def box17503_14_gram1139_run32 : Option (Grid 11) := box17503_14_gram1139_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1139_run32_eq : (box17503_14_gram1139_run24.bind (run row17503Orientation.signs 7 0x8064865454a36082652186906480)) = box17503_14_gram1139_run32 := by decide +kernel

private theorem box17503_14_gram1139_run : box17503_14_gram1137_right.bind (run row17503Orientation.signs 39 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0a21053a891a851a890a85198a09887a184a140a1a3814381a081908184318031) = box17503_14_gram1139_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0a21053a891a851a890a85198a09887a184a140a1a3814381a081908184318031 box17503_14_gram1139_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0a21053a891a851a890a85198a09887a1 box17503_14_gram1139_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0 box17503_14_gram1139_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8064865454a360826521869064802130321061a932a8a39882a560529381 box17503_14_gram1139_run24_eq (box17503_14_gram1139_run32_eq))))

def box17503_14_gram1139 : Tree 11 := .close 39 0x8064865454a360826521869064802130321061a932a8a39882a560529381438186716571a251a9415031403121a0a21053a891a851a890a85198a09887a184a140a1a3814381a081908184318031
private theorem box17503_14_gram1139_checked : box17503_14_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1137_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1139_run (by decide +kernel)

def box17503_14_gram1137 : Tree 11 := .split 3 0x75a1519895a8 1 8 (164730420639040) box17503_14_gram1138 box17503_14_gram1139
private theorem box17503_14_gram1137_checked : box17503_14_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1135_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1137_run box17503_14_gram1137_left_eq box17503_14_gram1137_right_eq box17503_14_gram1138_checked box17503_14_gram1139_checked

def box17503_14_gram1135 : Tree 11 := .split 14 0x619495a364a961a953a89381a371a941903191a891a4718387a184a1 8 10 (-139024183135517) box17503_14_gram1136 box17503_14_gram1137
private theorem box17503_14_gram1135_checked : box17503_14_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1123_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1135_run box17503_14_gram1135_left_eq box17503_14_gram1135_right_eq box17503_14_gram1136_checked box17503_14_gram1137_checked

def box17503_14_gram1123 : Tree 11 := .split 2 0xa0818031 1 10 (114367572421611) box17503_14_gram1124 box17503_14_gram1135
private theorem box17503_14_gram1123_checked : box17503_14_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1122_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1123_run box17503_14_gram1123_left_eq box17503_14_gram1123_right_eq box17503_14_gram1124_checked box17503_14_gram1135_checked

private def box17503_14_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1122_right.bind (run row17503Orientation.signs 8 0x4031438191a851a887a184a1a0818431))).map Grid.toRows)
private def box17503_14_gram1140_run0 : Option (Grid 11) := box17503_14_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1140_run0_eq : (box17503_14_gram1122_right.bind (run row17503Orientation.signs 8 0x4031438191a851a887a184a1a0818431)) = box17503_14_gram1140_run0 := by decide +kernel

private theorem box17503_14_gram1140_run : box17503_14_gram1122_right.bind (run row17503Orientation.signs 8 0x4031438191a851a887a184a1a0818431) = box17503_14_gram1140_run0 :=
  box17503_14_gram1140_run0_eq

private def box17503_14_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1140_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram1140_left : Option (Grid 11) := box17503_14_gram1140_leftRows.map Grid.ofRows
private theorem box17503_14_gram1140_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1140_run0 0 0 1 10 (114367572421611) false = box17503_14_gram1140_left := by decide +kernel

private def box17503_14_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1140_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram1140_right : Option (Grid 11) := box17503_14_gram1140_rightRows.map Grid.ofRows
private theorem box17503_14_gram1140_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1140_run0 0 0 1 10 (114367572421611) true = box17503_14_gram1140_right := by decide +kernel

private def box17503_14_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1140_left.bind (run row17503Orientation.signs 8 0xa421213032104296a2853284824364828671823142802130321032a84296619492a14381a2514251213064a961a932a882a584a154a140a1a941a310a210))).map Grid.toRows)
private def box17503_14_gram1141_run0 : Option (Grid 11) := box17503_14_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1141_run0_eq : (box17503_14_gram1140_left.bind (run row17503Orientation.signs 8 0xa421213032104296a2853284824364828671823142802130321032a84296619492a14381a2514251213064a961a932a882a584a154a140a1a941a310a210)) = box17503_14_gram1141_run0 := by decide +kernel

private def box17503_14_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1141_run0.bind (run row17503Orientation.signs 8 0xa421213032104296a2853284824364828671823142802130321032a84296619492a14381a2514251213064a961a9))).map Grid.toRows)
private def box17503_14_gram1141_run8 : Option (Grid 11) := box17503_14_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1141_run8_eq : (box17503_14_gram1141_run0.bind (run row17503Orientation.signs 8 0xa421213032104296a2853284824364828671823142802130321032a84296619492a14381a2514251213064a961a9)) = box17503_14_gram1141_run8 := by decide +kernel

private def box17503_14_gram1141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1141_run8.bind (run row17503Orientation.signs 8 0xa421213032104296a2853284824364828671823142802130321032a84296))).map Grid.toRows)
private def box17503_14_gram1141_run16 : Option (Grid 11) := box17503_14_gram1141_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1141_run16_eq : (box17503_14_gram1141_run8.bind (run row17503Orientation.signs 8 0xa421213032104296a2853284824364828671823142802130321032a84296)) = box17503_14_gram1141_run16 := by decide +kernel

private def box17503_14_gram1141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1141_run16.bind (run row17503Orientation.signs 7 0xa421213032104296a28532848243))).map Grid.toRows)
private def box17503_14_gram1141_run24 : Option (Grid 11) := box17503_14_gram1141_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1141_run24_eq : (box17503_14_gram1141_run16.bind (run row17503Orientation.signs 7 0xa421213032104296a28532848243)) = box17503_14_gram1141_run24 := by decide +kernel

private theorem box17503_14_gram1141_run : box17503_14_gram1140_left.bind (run row17503Orientation.signs 31 0xa421213032104296a2853284824364828671823142802130321032a84296619492a14381a2514251213064a961a932a882a584a154a140a1a941a310a210) = box17503_14_gram1141_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa421213032104296a2853284824364828671823142802130321032a84296619492a14381a2514251213064a961a932a882a584a154a140a1a941a310a210 box17503_14_gram1141_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa421213032104296a2853284824364828671823142802130321032a84296619492a14381a2514251213064a961a9 box17503_14_gram1141_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa421213032104296a2853284824364828671823142802130321032a84296 box17503_14_gram1141_run16_eq (box17503_14_gram1141_run24_eq)))

def box17503_14_gram1141 : Tree 11 := .close 31 0xa421213032104296a2853284824364828671823142802130321032a84296619492a14381a2514251213064a961a932a882a584a154a140a1a941a310a210
private theorem box17503_14_gram1141_checked : box17503_14_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1140_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1141_run (by decide +kernel)

private def box17503_14_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1140_right.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_14_gram1142_run0 : Option (Grid 11) := box17503_14_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1142_run0_eq : (box17503_14_gram1140_right.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_14_gram1142_run0 := by decide +kernel

private theorem box17503_14_gram1142_run : box17503_14_gram1140_right.bind (run row17503Orientation.signs 1 0x41a8) = box17503_14_gram1142_run0 :=
  box17503_14_gram1142_run0_eq

def box17503_14_gram1142 : Tree 11 := .close 1 0x41a8
private theorem box17503_14_gram1142_checked : box17503_14_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1140_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1142_run (by decide +kernel)

def box17503_14_gram1140 : Tree 11 := .split 8 0x4031438191a851a887a184a1a0818431 1 10 (114367572421611) box17503_14_gram1141 box17503_14_gram1142
private theorem box17503_14_gram1140_checked : box17503_14_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1122_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1140_run box17503_14_gram1140_left_eq box17503_14_gram1140_right_eq box17503_14_gram1141_checked box17503_14_gram1142_checked

def box17503_14_gram1122 : Tree 11 := .split 4 0x903191a8a28587a1 1 8 (176708850399454) box17503_14_gram1123 box17503_14_gram1140
theorem box17503_14_gram1122_checked : box17503_14_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1121_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1122_run box17503_14_gram1122_left_eq box17503_14_gram1122_right_eq box17503_14_gram1123_checked box17503_14_gram1140_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
