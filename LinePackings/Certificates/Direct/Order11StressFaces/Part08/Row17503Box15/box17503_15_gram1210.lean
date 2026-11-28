module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1209_left.bind (run row17503Orientation.signs 4 0x903191a8a28587a1))).map Grid.toRows)
private def box17503_15_gram1210_run0 : Option (Grid 11) := box17503_15_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1210_run0_eq : (box17503_15_gram1209_left.bind (run row17503Orientation.signs 4 0x903191a8a28587a1)) = box17503_15_gram1210_run0 := by decide +kernel

private theorem box17503_15_gram1210_run : box17503_15_gram1209_left.bind (run row17503Orientation.signs 4 0x903191a8a28587a1) = box17503_15_gram1210_run0 :=
  box17503_15_gram1210_run0_eq

private def box17503_15_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1210_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram1210_left : Option (Grid 11) := box17503_15_gram1210_leftRows.map Grid.ofRows
private theorem box17503_15_gram1210_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1210_run0 0 0 1 8 (177226635255925) false = box17503_15_gram1210_left := by decide +kernel

private def box17503_15_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1210_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram1210_right : Option (Grid 11) := box17503_15_gram1210_rightRows.map Grid.ofRows
private theorem box17503_15_gram1210_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1210_run0 0 0 1 8 (177226635255925) true = box17503_15_gram1210_right := by decide +kernel

private theorem box17503_15_gram1211_run : box17503_15_gram1210_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1210_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1210_left

private def box17503_15_gram1211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1210_left 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1211_left : Option (Grid 11) := box17503_15_gram1211_leftRows.map Grid.ofRows
private theorem box17503_15_gram1211_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1210_left 0 0 1 10 (115145091884018) false = box17503_15_gram1211_left := by decide +kernel

private def box17503_15_gram1211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1210_left 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1211_right : Option (Grid 11) := box17503_15_gram1211_rightRows.map Grid.ofRows
private theorem box17503_15_gram1211_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1210_left 0 0 1 10 (115145091884018) true = box17503_15_gram1211_right := by decide +kernel

private def box17503_15_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1211_left.bind (run row17503Orientation.signs 2 0x90a1a941))).map Grid.toRows)
private def box17503_15_gram1212_run0 : Option (Grid 11) := box17503_15_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1212_run0_eq : (box17503_15_gram1211_left.bind (run row17503Orientation.signs 2 0x90a1a941)) = box17503_15_gram1212_run0 := by decide +kernel

private theorem box17503_15_gram1212_run : box17503_15_gram1211_left.bind (run row17503Orientation.signs 2 0x90a1a941) = box17503_15_gram1212_run0 :=
  box17503_15_gram1212_run0_eq

private def box17503_15_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1212_run0 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1212_left : Option (Grid 11) := box17503_15_gram1212_leftRows.map Grid.ofRows
private theorem box17503_15_gram1212_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1212_run0 0 0 8 10 (-139702372770378) false = box17503_15_gram1212_left := by decide +kernel

private def box17503_15_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1212_run0 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1212_right : Option (Grid 11) := box17503_15_gram1212_rightRows.map Grid.ofRows
private theorem box17503_15_gram1212_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1212_run0 0 0 8 10 (-139702372770378) true = box17503_15_gram1212_right := by decide +kernel

private def box17503_15_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1212_left.bind (run row17503Orientation.signs 8 0x619464a961a9a94195a853a891a887a1a381))).map Grid.toRows)
private def box17503_15_gram1213_run0 : Option (Grid 11) := box17503_15_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1213_run0_eq : (box17503_15_gram1212_left.bind (run row17503Orientation.signs 8 0x619464a961a9a94195a853a891a887a1a381)) = box17503_15_gram1213_run0 := by decide +kernel

private def box17503_15_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1213_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_15_gram1213_run8 : Option (Grid 11) := box17503_15_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1213_run8_eq : (box17503_15_gram1213_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_15_gram1213_run8 := by decide +kernel

private theorem box17503_15_gram1213_run : box17503_15_gram1212_left.bind (run row17503Orientation.signs 9 0x619464a961a9a94195a853a891a887a1a381) = box17503_15_gram1213_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x619464a961a9a94195a853a891a887a1a381 box17503_15_gram1213_run0_eq (box17503_15_gram1213_run8_eq)

private def box17503_15_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1213_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1213_left : Option (Grid 11) := box17503_15_gram1213_leftRows.map Grid.ofRows
private theorem box17503_15_gram1213_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1213_run8 0 0 1 8 (165292165390749) false = box17503_15_gram1213_left := by decide +kernel

private def box17503_15_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1213_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1213_right : Option (Grid 11) := box17503_15_gram1213_rightRows.map Grid.ofRows
private theorem box17503_15_gram1213_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1213_run8 0 0 1 8 (165292165390749) true = box17503_15_gram1213_right := by decide +kernel

private def box17503_15_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1213_left.bind (run row17503Orientation.signs 8 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a197814381867195a853a851a8519895a3718384a140a1a3819381a081908140818031))).map Grid.toRows)
private def box17503_15_gram1214_run0 : Option (Grid 11) := box17503_15_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1214_run0_eq : (box17503_15_gram1213_left.bind (run row17503Orientation.signs 8 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a197814381867195a853a851a8519895a3718384a140a1a3819381a081908140818031)) = box17503_15_gram1214_run0 := by decide +kernel

private def box17503_15_gram1214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1214_run0.bind (run row17503Orientation.signs 8 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a197814381867195a853a851a8519895a37183))).map Grid.toRows)
private def box17503_15_gram1214_run8 : Option (Grid 11) := box17503_15_gram1214_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1214_run8_eq : (box17503_15_gram1214_run0.bind (run row17503Orientation.signs 8 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a197814381867195a853a851a8519895a37183)) = box17503_15_gram1214_run8 := by decide +kernel

private def box17503_15_gram1214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1214_run8.bind (run row17503Orientation.signs 8 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a19781))).map Grid.toRows)
private def box17503_15_gram1214_run16 : Option (Grid 11) := box17503_15_gram1214_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1214_run16_eq : (box17503_15_gram1214_run8.bind (run row17503Orientation.signs 8 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a19781)) = box17503_15_gram1214_run16 := by decide +kernel

private def box17503_15_gram1214_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1214_run16.bind (run row17503Orientation.signs 8 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a67165714031))).map Grid.toRows)
private def box17503_15_gram1214_run24 : Option (Grid 11) := box17503_15_gram1214_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1214_run24_eq : (box17503_15_gram1214_run16.bind (run row17503Orientation.signs 8 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a67165714031)) = box17503_15_gram1214_run24 := by decide +kernel

private def box17503_15_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1214_run24.bind (run row17503Orientation.signs 8 0x806460526571869064906480509890766194605265716480))).map Grid.toRows)
private def box17503_15_gram1214_run32 : Option (Grid 11) := box17503_15_gram1214_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1214_run32_eq : (box17503_15_gram1214_run24.bind (run row17503Orientation.signs 8 0x806460526571869064906480509890766194605265716480)) = box17503_15_gram1214_run32 := by decide +kernel

private def box17503_15_gram1214_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1214_run32.bind (run row17503Orientation.signs 4 0x8064605265718690))).map Grid.toRows)
private def box17503_15_gram1214_run40 : Option (Grid 11) := box17503_15_gram1214_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1214_run40_eq : (box17503_15_gram1214_run32.bind (run row17503Orientation.signs 4 0x8064605265718690)) = box17503_15_gram1214_run40 := by decide +kernel

private theorem box17503_15_gram1214_run : box17503_15_gram1213_left.bind (run row17503Orientation.signs 44 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a197814381867195a853a851a8519895a3718384a140a1a3819381a081908140818031) = box17503_15_gram1214_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a197814381867195a853a851a8519895a3718384a140a1a3819381a081908140818031 box17503_15_gram1214_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a197814381867195a853a851a8519895a37183 box17503_15_gram1214_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a19781 box17503_15_gram1214_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a67165714031 box17503_15_gram1214_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x806460526571869064906480509890766194605265716480 box17503_15_gram1214_run32_eq (box17503_15_gram1214_run40_eq)))))

def box17503_15_gram1214 : Tree 11 := .close 44 0x80646052657186906490648050989076619460526571648061a95043605275a154a1a671657140315198a697504397a175a154a170a197814381867195a853a851a8519895a3718384a140a1a3819381a081908140818031
private theorem box17503_15_gram1214_checked : box17503_15_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1213_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1214_run (by decide +kernel)

private def box17503_15_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1213_right.bind (run row17503Orientation.signs 8 0x312032a8a39882a59381a25121a0a21091a851a85198a09895a3a3819381a08190818031))).map Grid.toRows)
private def box17503_15_gram1215_run0 : Option (Grid 11) := box17503_15_gram1215_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1215_run0_eq : (box17503_15_gram1213_right.bind (run row17503Orientation.signs 8 0x312032a8a39882a59381a25121a0a21091a851a85198a09895a3a3819381a08190818031)) = box17503_15_gram1215_run0 := by decide +kernel

private def box17503_15_gram1215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1215_run0.bind (run row17503Orientation.signs 8 0x312032a8a39882a59381a25121a0a21091a851a8))).map Grid.toRows)
private def box17503_15_gram1215_run8 : Option (Grid 11) := box17503_15_gram1215_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1215_run8_eq : (box17503_15_gram1215_run0.bind (run row17503Orientation.signs 8 0x312032a8a39882a59381a25121a0a21091a851a8)) = box17503_15_gram1215_run8 := by decide +kernel

private def box17503_15_gram1215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1215_run8.bind (run row17503Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box17503_15_gram1215_run16 : Option (Grid 11) := box17503_15_gram1215_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1215_run16_eq : (box17503_15_gram1215_run8.bind (run row17503Orientation.signs 2 0x312032a8)) = box17503_15_gram1215_run16 := by decide +kernel

private theorem box17503_15_gram1215_run : box17503_15_gram1213_right.bind (run row17503Orientation.signs 18 0x312032a8a39882a59381a25121a0a21091a851a85198a09895a3a3819381a08190818031) = box17503_15_gram1215_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a8a39882a59381a25121a0a21091a851a85198a09895a3a3819381a08190818031 box17503_15_gram1215_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a8a39882a59381a25121a0a21091a851a8 box17503_15_gram1215_run8_eq (box17503_15_gram1215_run16_eq))

def box17503_15_gram1215 : Tree 11 := .close 18 0x312032a8a39882a59381a25121a0a21091a851a85198a09895a3a3819381a08190818031
private theorem box17503_15_gram1215_checked : box17503_15_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1213_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1215_run (by decide +kernel)

def box17503_15_gram1213 : Tree 11 := .split 9 0x619464a961a9a94195a853a891a887a1a381 1 8 (165292165390749) box17503_15_gram1214 box17503_15_gram1215
private theorem box17503_15_gram1213_checked : box17503_15_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1212_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1213_run box17503_15_gram1213_left_eq box17503_15_gram1213_right_eq box17503_15_gram1214_checked box17503_15_gram1215_checked

private def box17503_15_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1212_right.bind (run row17503Orientation.signs 2 0x95a891a8))).map Grid.toRows)
private def box17503_15_gram1216_run0 : Option (Grid 11) := box17503_15_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1216_run0_eq : (box17503_15_gram1212_right.bind (run row17503Orientation.signs 2 0x95a891a8)) = box17503_15_gram1216_run0 := by decide +kernel

private theorem box17503_15_gram1216_run : box17503_15_gram1212_right.bind (run row17503Orientation.signs 2 0x95a891a8) = box17503_15_gram1216_run0 :=
  box17503_15_gram1216_run0_eq

private def box17503_15_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1216_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1216_left : Option (Grid 11) := box17503_15_gram1216_leftRows.map Grid.ofRows
private theorem box17503_15_gram1216_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1216_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1216_left := by decide +kernel

private def box17503_15_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1216_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1216_right : Option (Grid 11) := box17503_15_gram1216_rightRows.map Grid.ofRows
private theorem box17503_15_gram1216_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1216_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1216_right := by decide +kernel

private def box17503_15_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1216_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1438153a851a8718384a1a38193818031))).map Grid.toRows)
private def box17503_15_gram1217_run0 : Option (Grid 11) := box17503_15_gram1217_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1217_run0_eq : (box17503_15_gram1216_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1438153a851a8718384a1a38193818031)) = box17503_15_gram1217_run0 := by decide +kernel

private def box17503_15_gram1217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1217_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_15_gram1217_run8 : Option (Grid 11) := box17503_15_gram1217_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1217_run8_eq : (box17503_15_gram1217_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a1)) = box17503_15_gram1217_run8 := by decide +kernel

private def box17503_15_gram1217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1217_run8.bind (run row17503Orientation.signs 7 0x5198954354a15198954354a15198))).map Grid.toRows)
private def box17503_15_gram1217_run16 : Option (Grid 11) := box17503_15_gram1217_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1217_run16_eq : (box17503_15_gram1217_run8.bind (run row17503Orientation.signs 7 0x5198954354a15198954354a15198)) = box17503_15_gram1217_run16 := by decide +kernel

private theorem box17503_15_gram1217_run : box17503_15_gram1216_left.bind (run row17503Orientation.signs 23 0x5198954354a15198954354a15198954354a15198954354a15198954354a1438153a851a8718384a1a38193818031) = box17503_15_gram1217_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x5198954354a15198954354a15198954354a15198954354a15198954354a1438153a851a8718384a1a38193818031 box17503_15_gram1217_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x5198954354a15198954354a15198954354a15198954354a15198954354a1 box17503_15_gram1217_run8_eq (box17503_15_gram1217_run16_eq))

private def box17503_15_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1217_run16 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1217_left : Option (Grid 11) := box17503_15_gram1217_leftRows.map Grid.ofRows
private theorem box17503_15_gram1217_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1217_run16 0 0 1 10 (109005771662428) false = box17503_15_gram1217_left := by decide +kernel

private def box17503_15_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1217_run16 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1217_right : Option (Grid 11) := box17503_15_gram1217_rightRows.map Grid.ofRows
private theorem box17503_15_gram1217_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1217_run16 0 0 1 10 (109005771662428) true = box17503_15_gram1217_right := by decide +kernel

private def box17503_15_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1217_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a575a1a25121a051a85198954354a14381a081a03164a953a897a184a1a381a941))).map Grid.toRows)
private def box17503_15_gram1218_run0 : Option (Grid 11) := box17503_15_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1218_run0_eq : (box17503_15_gram1217_left.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a575a1a25121a051a85198954354a14381a081a03164a953a897a184a1a381a941)) = box17503_15_gram1218_run0 := by decide +kernel

private def box17503_15_gram1218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1218_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a575a1a25121a051a85198954354a14381))).map Grid.toRows)
private def box17503_15_gram1218_run8 : Option (Grid 11) := box17503_15_gram1218_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1218_run8_eq : (box17503_15_gram1218_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a575a1a25121a051a85198954354a14381)) = box17503_15_gram1218_run8 := by decide +kernel

private def box17503_15_gram1218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1218_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a5))).map Grid.toRows)
private def box17503_15_gram1218_run16 : Option (Grid 11) := box17503_15_gram1218_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1218_run16_eq : (box17503_15_gram1218_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a5)) = box17503_15_gram1218_run16 := by decide +kernel

private def box17503_15_gram1218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1218_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a972964296))).map Grid.toRows)
private def box17503_15_gram1218_run24 : Option (Grid 11) := box17503_15_gram1218_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1218_run24_eq : (box17503_15_gram1218_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a972964296)) = box17503_15_gram1218_run24 := by decide +kernel

private def box17503_15_gram1218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1218_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a1))).map Grid.toRows)
private def box17503_15_gram1218_run32 : Option (Grid 11) := box17503_15_gram1218_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1218_run32_eq : (box17503_15_gram1218_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824397a192a1)) = box17503_15_gram1218_run32 := by decide +kernel

private def box17503_15_gram1218_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1218_run32.bind (run row17503Orientation.signs 1 0x2198))).map Grid.toRows)
private def box17503_15_gram1218_run40 : Option (Grid 11) := box17503_15_gram1218_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1218_run40_eq : (box17503_15_gram1218_run32.bind (run row17503Orientation.signs 1 0x2198)) = box17503_15_gram1218_run40 := by decide +kernel

private theorem box17503_15_gram1218_run : box17503_15_gram1217_left.bind (run row17503Orientation.signs 41 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a575a1a25121a051a85198954354a14381a081a03164a953a897a184a1a381a941) = box17503_15_gram1218_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a575a1a25121a051a85198954354a14381a081a03164a953a897a184a1a381a941 box17503_15_gram1218_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a575a1a25121a051a85198954354a14381 box17503_15_gram1218_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a5 box17503_15_gram1218_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a972964296 box17503_15_gram1218_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x219821a77296927682a5a285824397a192a1 box17503_15_gram1218_run32_eq (box17503_15_gram1218_run40_eq)))))

def box17503_15_gram1218 : Tree 11 := .close 41 0x219821a77296927682a5a285824397a192a142a1a271725121a0321021a9729642969276718392a1a2517251425121a087a575a1a25121a051a85198954354a14381a081a03164a953a897a184a1a381a941
private theorem box17503_15_gram1218_checked : box17503_15_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1217_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1218_run (by decide +kernel)

private def box17503_15_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1217_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a19781938143819081a94153a891a851a8519891a47183954397a187a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1219_run0 : Option (Grid 11) := box17503_15_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1219_run0_eq : (box17503_15_gram1217_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a19781938143819081a94153a891a851a8519891a47183954397a187a184a154a140a1a381a081)) = box17503_15_gram1219_run0 := by decide +kernel

private def box17503_15_gram1219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1219_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a19781938143819081a94153a891a851a8519891a47183))).map Grid.toRows)
private def box17503_15_gram1219_run8 : Option (Grid 11) := box17503_15_gram1219_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1219_run8_eq : (box17503_15_gram1219_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a19781938143819081a94153a891a851a8519891a47183)) = box17503_15_gram1219_run8 := by decide +kernel

private def box17503_15_gram1219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1219_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a1978193814381))).map Grid.toRows)
private def box17503_15_gram1219_run16 : Option (Grid 11) := box17503_15_gram1219_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1219_run16_eq : (box17503_15_gram1219_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a1978193814381)) = box17503_15_gram1219_run16 := by decide +kernel

private def box17503_15_gram1219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1219_run16.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a9))).map Grid.toRows)
private def box17503_15_gram1219_run24 : Option (Grid 11) := box17503_15_gram1219_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1219_run24_eq : (box17503_15_gram1219_run16.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a9)) = box17503_15_gram1219_run24 := by decide +kernel

private def box17503_15_gram1219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1219_run24.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a05198))).map Grid.toRows)
private def box17503_15_gram1219_run32 : Option (Grid 11) := box17503_15_gram1219_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1219_run32_eq : (box17503_15_gram1219_run24.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a05198)) = box17503_15_gram1219_run32 := by decide +kernel

private def box17503_15_gram1219_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1219_run32.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a671657161206194605265716480))).map Grid.toRows)
private def box17503_15_gram1219_run40 : Option (Grid 11) := box17503_15_gram1219_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1219_run40_eq : (box17503_15_gram1219_run32.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a170a1a671657161206194605265716480)) = box17503_15_gram1219_run40 := by decide +kernel

private def box17503_15_gram1219_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1219_run40.bind (run row17503Orientation.signs 6 0x10a7a09670969076605297a1))).map Grid.toRows)
private def box17503_15_gram1219_run48 : Option (Grid 11) := box17503_15_gram1219_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1219_run48_eq : (box17503_15_gram1219_run40.bind (run row17503Orientation.signs 6 0x10a7a09670969076605297a1)) = box17503_15_gram1219_run48 := by decide +kernel

private theorem box17503_15_gram1219_run : box17503_15_gram1217_right.bind (run row17503Orientation.signs 54 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a19781938143819081a94153a891a851a8519891a47183954397a187a184a154a140a1a381a081) = box17503_15_gram1219_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a19781938143819081a94153a891a851a8519891a47183954397a187a184a154a140a1a381a081 box17503_15_gram1219_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a19781938143819081a94153a891a851a8519891a47183 box17503_15_gram1219_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a1978193814381 box17503_15_gram1219_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a9 box17503_15_gram1219_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a05198 box17503_15_gram1219_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x10a7a09670969076605297a170a1a671657161206194605265716480 box17503_15_gram1219_run40_eq (box17503_15_gram1219_run48_eq))))))

def box17503_15_gram1219 : Tree 11 := .close 54 0x10a7a09670969076605297a170a1a6716571612061946052657164805043605275a154a18671657121a051986194504375a154a1a041403164a961a995a85198a697954354a19781938143819081a94153a891a851a8519891a47183954397a187a184a154a140a1a381a081
private theorem box17503_15_gram1219_checked : box17503_15_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1217_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1219_run (by decide +kernel)

def box17503_15_gram1217 : Tree 11 := .split 23 0x5198954354a15198954354a15198954354a15198954354a15198954354a1438153a851a8718384a1a38193818031 1 10 (109005771662428) box17503_15_gram1218 box17503_15_gram1219
private theorem box17503_15_gram1217_checked : box17503_15_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1216_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1217_run box17503_15_gram1217_left_eq box17503_15_gram1217_right_eq box17503_15_gram1218_checked box17503_15_gram1219_checked

private def box17503_15_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1216_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a85198954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_15_gram1220_run0 : Option (Grid 11) := box17503_15_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1220_run0_eq : (box17503_15_gram1216_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a85198954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031)) = box17503_15_gram1220_run0 := by decide +kernel

private def box17503_15_gram1220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1220_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a85198954354a193814381a94153a891a851a87483))).map Grid.toRows)
private def box17503_15_gram1220_run8 : Option (Grid 11) := box17503_15_gram1220_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1220_run8_eq : (box17503_15_gram1220_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a85198954354a193814381a94153a891a851a87483)) = box17503_15_gram1220_run8 := by decide +kernel

private def box17503_15_gram1220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1220_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a851989543))).map Grid.toRows)
private def box17503_15_gram1220_run16 : Option (Grid 11) := box17503_15_gram1220_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1220_run16_eq : (box17503_15_gram1220_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a851989543)) = box17503_15_gram1220_run16 := by decide +kernel

private def box17503_15_gram1220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1220_run16.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a05198))).map Grid.toRows)
private def box17503_15_gram1220_run24 : Option (Grid 11) := box17503_15_gram1220_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1220_run24_eq : (box17503_15_gram1220_run16.bind (run row17503Orientation.signs 7 0xa25121a0a25121a0a25121a05198)) = box17503_15_gram1220_run24 := by decide +kernel

private theorem box17503_15_gram1220_run : box17503_15_gram1216_right.bind (run row17503Orientation.signs 31 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a85198954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031) = box17503_15_gram1220_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a85198954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031 box17503_15_gram1220_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a85198954354a193814381a94153a891a851a87483 box17503_15_gram1220_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a851989543 box17503_15_gram1220_run16_eq (box17503_15_gram1220_run24_eq)))

private def box17503_15_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1220_run24 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram1220_left : Option (Grid 11) := box17503_15_gram1220_leftRows.map Grid.ofRows
private theorem box17503_15_gram1220_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1220_run24 0 0 1 10 (109005771662428) false = box17503_15_gram1220_left := by decide +kernel

private def box17503_15_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1220_run24 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram1220_right : Option (Grid 11) := box17503_15_gram1220_rightRows.map Grid.ofRows
private theorem box17503_15_gram1220_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1220_run24 0 0 1 10 (109005771662428) true = box17503_15_gram1220_right := by decide +kernel

private def box17503_15_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1220_left.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a951a87296504397a175a184a174a154a192a140a1a381a2514251a941a04121a0))).map Grid.toRows)
private def box17503_15_gram1221_run0 : Option (Grid 11) := box17503_15_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1221_run0_eq : (box17503_15_gram1220_left.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a951a87296504397a175a184a174a154a192a140a1a381a2514251a941a04121a0)) = box17503_15_gram1221_run0 := by decide +kernel

private def box17503_15_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1221_run0.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a951a87296504397a175a184a174a154a1))).map Grid.toRows)
private def box17503_15_gram1221_run8 : Option (Grid 11) := box17503_15_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1221_run8_eq : (box17503_15_gram1221_run0.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a951a87296504397a175a184a174a154a1)) = box17503_15_gram1221_run8 := by decide +kernel

private def box17503_15_gram1221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1221_run8.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a9))).map Grid.toRows)
private def box17503_15_gram1221_run16 : Option (Grid 11) := box17503_15_gram1221_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1221_run16_eq : (box17503_15_gram1221_run8.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a9)) = box17503_15_gram1221_run16 := by decide +kernel

private def box17503_15_gram1221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1221_run16.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1))).map Grid.toRows)
private def box17503_15_gram1221_run24 : Option (Grid 11) := box17503_15_gram1221_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1221_run24_eq : (box17503_15_gram1221_run16.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1)) = box17503_15_gram1221_run24 := by decide +kernel

private def box17503_15_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1221_run24.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a0))).map Grid.toRows)
private def box17503_15_gram1221_run32 : Option (Grid 11) := box17503_15_gram1221_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1221_run32_eq : (box17503_15_gram1221_run24.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a0)) = box17503_15_gram1221_run32 := by decide +kernel

private def box17503_15_gram1221_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1221_run32.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a285))).map Grid.toRows)
private def box17503_15_gram1221_run40 : Option (Grid 11) := box17503_15_gram1221_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1221_run40_eq : (box17503_15_gram1221_run32.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a285)) = box17503_15_gram1221_run40 := by decide +kernel

private def box17503_15_gram1221_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1221_run40.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261))).map Grid.toRows)
private def box17503_15_gram1221_run48 : Option (Grid 11) := box17503_15_gram1221_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1221_run48_eq : (box17503_15_gram1221_run40.bind (run row17503Orientation.signs 8 0x74a27462645272a142a16571a2717261)) = box17503_15_gram1221_run48 := by decide +kernel

private theorem box17503_15_gram1221_run : box17503_15_gram1220_left.bind (run row17503Orientation.signs 56 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a951a87296504397a175a184a174a154a192a140a1a381a2514251a941a04121a0) = box17503_15_gram1221_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a951a87296504397a175a184a174a154a192a140a1a381a2514251a941a04121a0 box17503_15_gram1221_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a951a87296504397a175a184a174a154a1 box17503_15_gram1221_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a9 box17503_15_gram1221_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1 box17503_15_gram1221_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a0 box17503_15_gram1221_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x74a27462645272a142a16571a2717261652121306120321032a992764276a285 box17503_15_gram1221_run40_eq (box17503_15_gram1221_run48_eq))))))

def box17503_15_gram1221 : Tree 11 := .close 56 0x74a27462645272a142a16571a2717261652121306120321032a992764276a28561948243605242a16571a251725121a064803210729642766194605254a192a1438186716571a251725121a064a961a951a87296504397a175a184a174a154a192a140a1a381a2514251a941a04121a0
private theorem box17503_15_gram1221_checked : box17503_15_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1220_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1221_run (by decide +kernel)

private def box17503_15_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1220_right.bind (run row17503Orientation.signs 8 0x42969276648292a186717251823142802130321064a932a8429682a5619497a175a192a1a2514251a94121a0a21051a8519891a487a1a081))).map Grid.toRows)
private def box17503_15_gram1222_run0 : Option (Grid 11) := box17503_15_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1222_run0_eq : (box17503_15_gram1220_right.bind (run row17503Orientation.signs 8 0x42969276648292a186717251823142802130321064a932a8429682a5619497a175a192a1a2514251a94121a0a21051a8519891a487a1a081)) = box17503_15_gram1222_run0 := by decide +kernel

private def box17503_15_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1222_run0.bind (run row17503Orientation.signs 8 0x42969276648292a186717251823142802130321064a932a8429682a5619497a175a192a1a2514251))).map Grid.toRows)
private def box17503_15_gram1222_run8 : Option (Grid 11) := box17503_15_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1222_run8_eq : (box17503_15_gram1222_run0.bind (run row17503Orientation.signs 8 0x42969276648292a186717251823142802130321064a932a8429682a5619497a175a192a1a2514251)) = box17503_15_gram1222_run8 := by decide +kernel

private def box17503_15_gram1222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1222_run8.bind (run row17503Orientation.signs 8 0x42969276648292a186717251823142802130321064a932a8))).map Grid.toRows)
private def box17503_15_gram1222_run16 : Option (Grid 11) := box17503_15_gram1222_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1222_run16_eq : (box17503_15_gram1222_run8.bind (run row17503Orientation.signs 8 0x42969276648292a186717251823142802130321064a932a8)) = box17503_15_gram1222_run16 := by decide +kernel

private def box17503_15_gram1222_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1222_run16.bind (run row17503Orientation.signs 4 0x42969276648292a1))).map Grid.toRows)
private def box17503_15_gram1222_run24 : Option (Grid 11) := box17503_15_gram1222_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1222_run24_eq : (box17503_15_gram1222_run16.bind (run row17503Orientation.signs 4 0x42969276648292a1)) = box17503_15_gram1222_run24 := by decide +kernel

private theorem box17503_15_gram1222_run : box17503_15_gram1220_right.bind (run row17503Orientation.signs 28 0x42969276648292a186717251823142802130321064a932a8429682a5619497a175a192a1a2514251a94121a0a21051a8519891a487a1a081) = box17503_15_gram1222_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x42969276648292a186717251823142802130321064a932a8429682a5619497a175a192a1a2514251a94121a0a21051a8519891a487a1a081 box17503_15_gram1222_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x42969276648292a186717251823142802130321064a932a8429682a5619497a175a192a1a2514251 box17503_15_gram1222_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x42969276648292a186717251823142802130321064a932a8 box17503_15_gram1222_run16_eq (box17503_15_gram1222_run24_eq)))

def box17503_15_gram1222 : Tree 11 := .close 28 0x42969276648292a186717251823142802130321064a932a8429682a5619497a175a192a1a2514251a94121a0a21051a8519891a487a1a081
private theorem box17503_15_gram1222_checked : box17503_15_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1220_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1222_run (by decide +kernel)

def box17503_15_gram1220 : Tree 11 := .split 31 0xa25121a0a25121a0a25121a05198619454a1a041403164a995a85198954354a193814381a94153a891a851a87483718387a184a1a3814381a08184318031 1 10 (109005771662428) box17503_15_gram1221 box17503_15_gram1222
private theorem box17503_15_gram1220_checked : box17503_15_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1216_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1220_run box17503_15_gram1220_left_eq box17503_15_gram1220_right_eq box17503_15_gram1221_checked box17503_15_gram1222_checked

def box17503_15_gram1216 : Tree 11 := .split 2 0x95a891a8 1 8 (165292165390749) box17503_15_gram1217 box17503_15_gram1220
private theorem box17503_15_gram1216_checked : box17503_15_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1212_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1216_run box17503_15_gram1216_left_eq box17503_15_gram1216_right_eq box17503_15_gram1217_checked box17503_15_gram1220_checked

def box17503_15_gram1212 : Tree 11 := .split 2 0x90a1a941 8 10 (-139702372770378) box17503_15_gram1213 box17503_15_gram1216
private theorem box17503_15_gram1212_checked : box17503_15_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1211_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1212_run box17503_15_gram1212_left_eq box17503_15_gram1212_right_eq box17503_15_gram1213_checked box17503_15_gram1216_checked

private def box17503_15_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1211_right.bind (run row17503Orientation.signs 8 0x619464a961a953a89381a371a941903191a891a4718387a1))).map Grid.toRows)
private def box17503_15_gram1223_run0 : Option (Grid 11) := box17503_15_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1223_run0_eq : (box17503_15_gram1211_right.bind (run row17503Orientation.signs 8 0x619464a961a953a89381a371a941903191a891a4718387a1)) = box17503_15_gram1223_run0 := by decide +kernel

private def box17503_15_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1223_run0.bind (run row17503Orientation.signs 4 0x619464a961a953a8))).map Grid.toRows)
private def box17503_15_gram1223_run8 : Option (Grid 11) := box17503_15_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1223_run8_eq : (box17503_15_gram1223_run0.bind (run row17503Orientation.signs 4 0x619464a961a953a8)) = box17503_15_gram1223_run8 := by decide +kernel

private theorem box17503_15_gram1223_run : box17503_15_gram1211_right.bind (run row17503Orientation.signs 12 0x619464a961a953a89381a371a941903191a891a4718387a1) = box17503_15_gram1223_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x619464a961a953a89381a371a941903191a891a4718387a1 box17503_15_gram1223_run0_eq (box17503_15_gram1223_run8_eq)

private def box17503_15_gram1223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1223_run8 0 0 8 10 (-139702372770378) false).map Grid.toRows)
private def box17503_15_gram1223_left : Option (Grid 11) := box17503_15_gram1223_leftRows.map Grid.ofRows
private theorem box17503_15_gram1223_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1223_run8 0 0 8 10 (-139702372770378) false = box17503_15_gram1223_left := by decide +kernel

private def box17503_15_gram1223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1223_run8 0 0 8 10 (-139702372770378) true).map Grid.toRows)
private def box17503_15_gram1223_right : Option (Grid 11) := box17503_15_gram1223_rightRows.map Grid.ofRows
private theorem box17503_15_gram1223_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1223_run8 0 0 8 10 (-139702372770378) true = box17503_15_gram1223_right := by decide +kernel

private def box17503_15_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1223_left.bind (run row17503Orientation.signs 8 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a893a853a8a398519843919381a94195a875a893a891a851a895a387a1a381a081))).map Grid.toRows)
private def box17503_15_gram1224_run0 : Option (Grid 11) := box17503_15_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1224_run0_eq : (box17503_15_gram1223_left.bind (run row17503Orientation.signs 8 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a893a853a8a398519843919381a94195a875a893a891a851a895a387a1a381a081)) = box17503_15_gram1224_run0 := by decide +kernel

private def box17503_15_gram1224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1224_run0.bind (run row17503Orientation.signs 8 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a893a853a8a398519843919381a94195a8))).map Grid.toRows)
private def box17503_15_gram1224_run8 : Option (Grid 11) := box17503_15_gram1224_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1224_run8_eq : (box17503_15_gram1224_run0.bind (run row17503Orientation.signs 8 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a893a853a8a398519843919381a94195a8)) = box17503_15_gram1224_run8 := by decide +kernel

private def box17503_15_gram1224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1224_run8.bind (run row17503Orientation.signs 8 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a8))).map Grid.toRows)
private def box17503_15_gram1224_run16 : Option (Grid 11) := box17503_15_gram1224_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1224_run16_eq : (box17503_15_gram1224_run8.bind (run row17503Orientation.signs 8 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a8)) = box17503_15_gram1224_run16 := by decide +kernel

private def box17503_15_gram1224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1224_run16.bind (run row17503Orientation.signs 8 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571))).map Grid.toRows)
private def box17503_15_gram1224_run24 : Option (Grid 11) := box17503_15_gram1224_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1224_run24_eq : (box17503_15_gram1224_run16.bind (run row17503Orientation.signs 8 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571)) = box17503_15_gram1224_run24 := by decide +kernel

private def box17503_15_gram1224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1224_run24.bind (run row17503Orientation.signs 8 0x86106194608460526571869064806520519850986194))).map Grid.toRows)
private def box17503_15_gram1224_run32 : Option (Grid 11) := box17503_15_gram1224_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1224_run32_eq : (box17503_15_gram1224_run24.bind (run row17503Orientation.signs 8 0x86106194608460526571869064806520519850986194)) = box17503_15_gram1224_run32 := by decide +kernel

private def box17503_15_gram1224_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1224_run32.bind (run row17503Orientation.signs 3 0x861061946084))).map Grid.toRows)
private def box17503_15_gram1224_run40 : Option (Grid 11) := box17503_15_gram1224_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1224_run40_eq : (box17503_15_gram1224_run32.bind (run row17503Orientation.signs 3 0x861061946084)) = box17503_15_gram1224_run40 := by decide +kernel

private theorem box17503_15_gram1224_run : box17503_15_gram1223_left.bind (run row17503Orientation.signs 43 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a893a853a8a398519843919381a94195a875a893a891a851a895a387a1a381a081) = box17503_15_gram1224_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a893a853a8a398519843919381a94195a875a893a891a851a895a387a1a381a081 box17503_15_gram1224_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a893a853a8a398519843919381a94195a8 box17503_15_gram1224_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a8 box17503_15_gram1224_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571 box17503_15_gram1224_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x86106194608460526571869064806520519850986194 box17503_15_gram1224_run32_eq (box17503_15_gram1224_run40_eq)))))

def box17503_15_gram1224 : Tree 11 := .close 43 0x8610619460846052657186906480652051985098619460847183605284a140a1849186716571903180315031403164a981a961a995a893a853a8a398519843919381a94195a875a893a891a851a895a387a1a381a081
private theorem box17503_15_gram1224_checked : box17503_15_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1223_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1224_run (by decide +kernel)

private def box17503_15_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1223_right.bind (run row17503Orientation.signs 2 0x95a895a3))).map Grid.toRows)
private def box17503_15_gram1225_run0 : Option (Grid 11) := box17503_15_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1225_run0_eq : (box17503_15_gram1223_right.bind (run row17503Orientation.signs 2 0x95a895a3)) = box17503_15_gram1225_run0 := by decide +kernel

private theorem box17503_15_gram1225_run : box17503_15_gram1223_right.bind (run row17503Orientation.signs 2 0x95a895a3) = box17503_15_gram1225_run0 :=
  box17503_15_gram1225_run0_eq

private def box17503_15_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1225_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1225_left : Option (Grid 11) := box17503_15_gram1225_leftRows.map Grid.ofRows
private theorem box17503_15_gram1225_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1225_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1225_left := by decide +kernel

private def box17503_15_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1225_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1225_right : Option (Grid 11) := box17503_15_gram1225_rightRows.map Grid.ofRows
private theorem box17503_15_gram1225_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1225_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1225_right := by decide +kernel

private def box17503_15_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1225_left.bind (run row17503Orientation.signs 8 0x605260816571618061306194608486906480638090766052657197a175a170a150a85198a0985098718384a1a0819081408186718031))).map Grid.toRows)
private def box17503_15_gram1226_run0 : Option (Grid 11) := box17503_15_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1226_run0_eq : (box17503_15_gram1225_left.bind (run row17503Orientation.signs 8 0x605260816571618061306194608486906480638090766052657197a175a170a150a85198a0985098718384a1a0819081408186718031)) = box17503_15_gram1226_run0 := by decide +kernel

private def box17503_15_gram1226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1226_run0.bind (run row17503Orientation.signs 8 0x605260816571618061306194608486906480638090766052657197a175a170a150a85198a098))).map Grid.toRows)
private def box17503_15_gram1226_run8 : Option (Grid 11) := box17503_15_gram1226_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1226_run8_eq : (box17503_15_gram1226_run0.bind (run row17503Orientation.signs 8 0x605260816571618061306194608486906480638090766052657197a175a170a150a85198a098)) = box17503_15_gram1226_run8 := by decide +kernel

private def box17503_15_gram1226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1226_run8.bind (run row17503Orientation.signs 8 0x60526081657161806130619460848690648063809076))).map Grid.toRows)
private def box17503_15_gram1226_run16 : Option (Grid 11) := box17503_15_gram1226_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1226_run16_eq : (box17503_15_gram1226_run8.bind (run row17503Orientation.signs 8 0x60526081657161806130619460848690648063809076)) = box17503_15_gram1226_run16 := by decide +kernel

private def box17503_15_gram1226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1226_run16.bind (run row17503Orientation.signs 3 0x605260816571))).map Grid.toRows)
private def box17503_15_gram1226_run24 : Option (Grid 11) := box17503_15_gram1226_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1226_run24_eq : (box17503_15_gram1226_run16.bind (run row17503Orientation.signs 3 0x605260816571)) = box17503_15_gram1226_run24 := by decide +kernel

private theorem box17503_15_gram1226_run : box17503_15_gram1225_left.bind (run row17503Orientation.signs 27 0x605260816571618061306194608486906480638090766052657197a175a170a150a85198a0985098718384a1a0819081408186718031) = box17503_15_gram1226_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x605260816571618061306194608486906480638090766052657197a175a170a150a85198a0985098718384a1a0819081408186718031 box17503_15_gram1226_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x605260816571618061306194608486906480638090766052657197a175a170a150a85198a098 box17503_15_gram1226_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x60526081657161806130619460848690648063809076 box17503_15_gram1226_run16_eq (box17503_15_gram1226_run24_eq)))

def box17503_15_gram1226 : Tree 11 := .close 27 0x605260816571618061306194608486906480638090766052657197a175a170a150a85198a0985098718384a1a0819081408186718031
private theorem box17503_15_gram1226_checked : box17503_15_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1225_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1226_run (by decide +kernel)

private def box17503_15_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1225_right.bind (run row17503Orientation.signs 8 0xa852a2717261a25182312130321061a932a8a39882a561949381a25121a0a21064a991a85198a098a981a381a08190818031))).map Grid.toRows)
private def box17503_15_gram1227_run0 : Option (Grid 11) := box17503_15_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1227_run0_eq : (box17503_15_gram1225_right.bind (run row17503Orientation.signs 8 0xa852a2717261a25182312130321061a932a8a39882a561949381a25121a0a21064a991a85198a098a981a381a08190818031)) = box17503_15_gram1227_run0 := by decide +kernel

private def box17503_15_gram1227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1227_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a25182312130321061a932a8a39882a561949381a25121a0a21064a9))).map Grid.toRows)
private def box17503_15_gram1227_run8 : Option (Grid 11) := box17503_15_gram1227_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1227_run8_eq : (box17503_15_gram1227_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a25182312130321061a932a8a39882a561949381a25121a0a21064a9)) = box17503_15_gram1227_run8 := by decide +kernel

private def box17503_15_gram1227_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1227_run8.bind (run row17503Orientation.signs 8 0xa852a2717261a25182312130321061a932a8))).map Grid.toRows)
private def box17503_15_gram1227_run16 : Option (Grid 11) := box17503_15_gram1227_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1227_run16_eq : (box17503_15_gram1227_run8.bind (run row17503Orientation.signs 8 0xa852a2717261a25182312130321061a932a8)) = box17503_15_gram1227_run16 := by decide +kernel

private def box17503_15_gram1227_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1227_run16.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_15_gram1227_run24 : Option (Grid 11) := box17503_15_gram1227_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1227_run24_eq : (box17503_15_gram1227_run16.bind (run row17503Orientation.signs 1 0xa852)) = box17503_15_gram1227_run24 := by decide +kernel

private theorem box17503_15_gram1227_run : box17503_15_gram1225_right.bind (run row17503Orientation.signs 25 0xa852a2717261a25182312130321061a932a8a39882a561949381a25121a0a21064a991a85198a098a981a381a08190818031) = box17503_15_gram1227_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa852a2717261a25182312130321061a932a8a39882a561949381a25121a0a21064a991a85198a098a981a381a08190818031 box17503_15_gram1227_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa852a2717261a25182312130321061a932a8a39882a561949381a25121a0a21064a9 box17503_15_gram1227_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a2717261a25182312130321061a932a8 box17503_15_gram1227_run16_eq (box17503_15_gram1227_run24_eq)))

def box17503_15_gram1227 : Tree 11 := .close 25 0xa852a2717261a25182312130321061a932a8a39882a561949381a25121a0a21064a991a85198a098a981a381a08190818031
private theorem box17503_15_gram1227_checked : box17503_15_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1225_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1227_run (by decide +kernel)

def box17503_15_gram1225 : Tree 11 := .split 2 0x95a895a3 1 8 (165292165390749) box17503_15_gram1226 box17503_15_gram1227
private theorem box17503_15_gram1225_checked : box17503_15_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1223_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1225_run box17503_15_gram1225_left_eq box17503_15_gram1225_right_eq box17503_15_gram1226_checked box17503_15_gram1227_checked

def box17503_15_gram1223 : Tree 11 := .split 12 0x619464a961a953a89381a371a941903191a891a4718387a1 8 10 (-139702372770378) box17503_15_gram1224 box17503_15_gram1225
private theorem box17503_15_gram1223_checked : box17503_15_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1211_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1223_run box17503_15_gram1223_left_eq box17503_15_gram1223_right_eq box17503_15_gram1224_checked box17503_15_gram1225_checked

def box17503_15_gram1211 : Tree 11 := .split 0 0x0 1 10 (115145091884018) box17503_15_gram1212 box17503_15_gram1223
private theorem box17503_15_gram1211_checked : box17503_15_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1210_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1211_run box17503_15_gram1211_left_eq box17503_15_gram1211_right_eq box17503_15_gram1212_checked box17503_15_gram1223_checked

private def box17503_15_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1210_right.bind (run row17503Orientation.signs 8 0x403164a94381a94191a884a1a0818431))).map Grid.toRows)
private def box17503_15_gram1228_run0 : Option (Grid 11) := box17503_15_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1228_run0_eq : (box17503_15_gram1210_right.bind (run row17503Orientation.signs 8 0x403164a94381a94191a884a1a0818431)) = box17503_15_gram1228_run0 := by decide +kernel

private theorem box17503_15_gram1228_run : box17503_15_gram1210_right.bind (run row17503Orientation.signs 8 0x403164a94381a94191a884a1a0818431) = box17503_15_gram1228_run0 :=
  box17503_15_gram1228_run0_eq

private def box17503_15_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1228_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1228_left : Option (Grid 11) := box17503_15_gram1228_leftRows.map Grid.ofRows
private theorem box17503_15_gram1228_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1228_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1228_left := by decide +kernel

private def box17503_15_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1228_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1228_right : Option (Grid 11) := box17503_15_gram1228_rightRows.map Grid.ofRows
private theorem box17503_15_gram1228_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1228_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1228_right := by decide +kernel

private def box17503_15_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1228_left.bind (run row17503Orientation.signs 8 0x84323281823143214280213032104296328492a142a142a02130321064a932a8429682a584a192a140a1a941a04121a0a310a210))).map Grid.toRows)
private def box17503_15_gram1229_run0 : Option (Grid 11) := box17503_15_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1229_run0_eq : (box17503_15_gram1228_left.bind (run row17503Orientation.signs 8 0x84323281823143214280213032104296328492a142a142a02130321064a932a8429682a584a192a140a1a941a04121a0a310a210)) = box17503_15_gram1229_run0 := by decide +kernel

private def box17503_15_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1229_run0.bind (run row17503Orientation.signs 8 0x84323281823143214280213032104296328492a142a142a02130321064a932a8429682a5))).map Grid.toRows)
private def box17503_15_gram1229_run8 : Option (Grid 11) := box17503_15_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1229_run8_eq : (box17503_15_gram1229_run0.bind (run row17503Orientation.signs 8 0x84323281823143214280213032104296328492a142a142a02130321064a932a8429682a5)) = box17503_15_gram1229_run8 := by decide +kernel

private def box17503_15_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1229_run8.bind (run row17503Orientation.signs 8 0x84323281823143214280213032104296328492a1))).map Grid.toRows)
private def box17503_15_gram1229_run16 : Option (Grid 11) := box17503_15_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1229_run16_eq : (box17503_15_gram1229_run8.bind (run row17503Orientation.signs 8 0x84323281823143214280213032104296328492a1)) = box17503_15_gram1229_run16 := by decide +kernel

private def box17503_15_gram1229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1229_run16.bind (run row17503Orientation.signs 2 0x84323281))).map Grid.toRows)
private def box17503_15_gram1229_run24 : Option (Grid 11) := box17503_15_gram1229_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1229_run24_eq : (box17503_15_gram1229_run16.bind (run row17503Orientation.signs 2 0x84323281)) = box17503_15_gram1229_run24 := by decide +kernel

private theorem box17503_15_gram1229_run : box17503_15_gram1228_left.bind (run row17503Orientation.signs 26 0x84323281823143214280213032104296328492a142a142a02130321064a932a8429682a584a192a140a1a941a04121a0a310a210) = box17503_15_gram1229_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x84323281823143214280213032104296328492a142a142a02130321064a932a8429682a584a192a140a1a941a04121a0a310a210 box17503_15_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x84323281823143214280213032104296328492a142a142a02130321064a932a8429682a5 box17503_15_gram1229_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x84323281823143214280213032104296328492a1 box17503_15_gram1229_run16_eq (box17503_15_gram1229_run24_eq)))

def box17503_15_gram1229 : Tree 11 := .close 26 0x84323281823143214280213032104296328492a142a142a02130321064a932a8429682a584a192a140a1a941a04121a0a310a210
private theorem box17503_15_gram1229_checked : box17503_15_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1228_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1229_run (by decide +kernel)

private def box17503_15_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1228_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_15_gram1230_run0 : Option (Grid 11) := box17503_15_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1230_run0_eq : (box17503_15_gram1228_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_15_gram1230_run0 := by decide +kernel

private theorem box17503_15_gram1230_run : box17503_15_gram1228_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_15_gram1230_run0 :=
  box17503_15_gram1230_run0_eq

def box17503_15_gram1230 : Tree 11 := .close 1 0xa081
private theorem box17503_15_gram1230_checked : box17503_15_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1228_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1230_run (by decide +kernel)

def box17503_15_gram1228 : Tree 11 := .split 8 0x403164a94381a94191a884a1a0818431 1 10 (115145091884018) box17503_15_gram1229 box17503_15_gram1230
private theorem box17503_15_gram1228_checked : box17503_15_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1210_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1228_run box17503_15_gram1228_left_eq box17503_15_gram1228_right_eq box17503_15_gram1229_checked box17503_15_gram1230_checked

def box17503_15_gram1210 : Tree 11 := .split 4 0x903191a8a28587a1 1 8 (177226635255925) box17503_15_gram1211 box17503_15_gram1228
theorem box17503_15_gram1210_checked : box17503_15_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1209_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1210_run box17503_15_gram1210_left_eq box17503_15_gram1210_right_eq box17503_15_gram1211_checked box17503_15_gram1228_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
