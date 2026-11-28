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
private def box17503_15_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1208_right.bind (run row17503Orientation.signs 3 0x91a451a487a1))).map Grid.toRows)
private def box17503_15_gram1304_run0 : Option (Grid 11) := box17503_15_gram1304_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1304_run0_eq : (box17503_15_gram1208_right.bind (run row17503Orientation.signs 3 0x91a451a487a1)) = box17503_15_gram1304_run0 := by decide +kernel

private theorem box17503_15_gram1304_run : box17503_15_gram1208_right.bind (run row17503Orientation.signs 3 0x91a451a487a1) = box17503_15_gram1304_run0 :=
  box17503_15_gram1304_run0_eq

private def box17503_15_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1304_run0 0 0 8 10 (-127423732327198) false).map Grid.toRows)
private def box17503_15_gram1304_left : Option (Grid 11) := box17503_15_gram1304_leftRows.map Grid.ofRows
private theorem box17503_15_gram1304_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1304_run0 0 0 8 10 (-127423732327198) false = box17503_15_gram1304_left := by decide +kernel

private def box17503_15_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1304_run0 0 0 8 10 (-127423732327198) true).map Grid.toRows)
private def box17503_15_gram1304_right : Option (Grid 11) := box17503_15_gram1304_rightRows.map Grid.ofRows
private theorem box17503_15_gram1304_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1304_run0 0 0 8 10 (-127423732327198) true = box17503_15_gram1304_right := by decide +kernel

private def box17503_15_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1304_left.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a39143919381a9419031803164a981a995a8a19495a3a3919381a94175a853a891a887a1))).map Grid.toRows)
private def box17503_15_gram1305_run0 : Option (Grid 11) := box17503_15_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1305_run0_eq : (box17503_15_gram1304_left.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a39143919381a9419031803164a981a995a8a19495a3a3919381a94175a853a891a887a1)) = box17503_15_gram1305_run0 := by decide +kernel

private def box17503_15_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1305_run0.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a39143919381a9419031803164a981a995a8a194))).map Grid.toRows)
private def box17503_15_gram1305_run8 : Option (Grid 11) := box17503_15_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1305_run8_eq : (box17503_15_gram1305_run0.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a39143919381a9419031803164a981a995a8a194)) = box17503_15_gram1305_run8 := by decide +kernel

private def box17503_15_gram1305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1305_run8.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a3914391))).map Grid.toRows)
private def box17503_15_gram1305_run16 : Option (Grid 11) := box17503_15_gram1305_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1305_run16_eq : (box17503_15_gram1305_run8.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a3914391)) = box17503_15_gram1305_run16 := by decide +kernel

private def box17503_15_gram1305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1305_run16.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a8))).map Grid.toRows)
private def box17503_15_gram1305_run24 : Option (Grid 11) := box17503_15_gram1305_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1305_run24_eq : (box17503_15_gram1305_run16.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a8)) = box17503_15_gram1305_run24 := by decide +kernel

private def box17503_15_gram1305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1305_run24.bind (run row17503Orientation.signs 8 0x605265715061605150316521618051602160615021506520619450626052608165718690648051985098619460847183605286716571))).map Grid.toRows)
private def box17503_15_gram1305_run32 : Option (Grid 11) := box17503_15_gram1305_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1305_run32_eq : (box17503_15_gram1305_run24.bind (run row17503Orientation.signs 8 0x605265715061605150316521618051602160615021506520619450626052608165718690648051985098619460847183605286716571)) = box17503_15_gram1305_run32 := by decide +kernel

private def box17503_15_gram1305_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1305_run32.bind (run row17503Orientation.signs 8 0x6052657150616051503165216180516021606150215065206194506260526081657186906480))).map Grid.toRows)
private def box17503_15_gram1305_run40 : Option (Grid 11) := box17503_15_gram1305_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1305_run40_eq : (box17503_15_gram1305_run32.bind (run row17503Orientation.signs 8 0x6052657150616051503165216180516021606150215065206194506260526081657186906480)) = box17503_15_gram1305_run40 := by decide +kernel

private def box17503_15_gram1305_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1305_run40.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150))).map Grid.toRows)
private def box17503_15_gram1305_run48 : Option (Grid 11) := box17503_15_gram1305_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1305_run48_eq : (box17503_15_gram1305_run40.bind (run row17503Orientation.signs 8 0x60526571506160515031652161805160216061502150)) = box17503_15_gram1305_run48 := by decide +kernel

private def box17503_15_gram1305_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1305_run48.bind (run row17503Orientation.signs 3 0x605265715061))).map Grid.toRows)
private def box17503_15_gram1305_run56 : Option (Grid 11) := box17503_15_gram1305_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1305_run56_eq : (box17503_15_gram1305_run48.bind (run row17503Orientation.signs 3 0x605265715061)) = box17503_15_gram1305_run56 := by decide +kernel

private theorem box17503_15_gram1305_run : box17503_15_gram1304_left.bind (run row17503Orientation.signs 59 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a39143919381a9419031803164a981a995a8a19495a3a3919381a94175a853a891a887a1) = box17503_15_gram1305_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a39143919381a9419031803164a981a995a8a19495a3a3919381a94175a853a891a887a1 box17503_15_gram1305_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a39143919381a9419031803164a981a995a8a194 box17503_15_gram1305_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a3914391 box17503_15_gram1305_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a8 box17503_15_gram1305_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x605265715061605150316521618051602160615021506520619450626052608165718690648051985098619460847183605286716571 box17503_15_gram1305_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x6052657150616051503165216180516021606150215065206194506260526081657186906480 box17503_15_gram1305_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x60526571506160515031652161805160216061502150 box17503_15_gram1305_run48_eq (box17503_15_gram1305_run56_eq)))))))

def box17503_15_gram1305 : Tree 11 := .close 59 0x60526571506160515031652161805160216061502150652061945062605260816571869064805198509861946084718360528671657190318031403164a981a961a995a893a853a8519850986194718384a1a39143919381a9419031803164a981a995a8a19495a3a3919381a94175a853a891a887a1
private theorem box17503_15_gram1305_checked : box17503_15_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1304_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1305_run (by decide +kernel)

private def box17503_15_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1304_right.bind (run row17503Orientation.signs 2 0x903191a8))).map Grid.toRows)
private def box17503_15_gram1306_run0 : Option (Grid 11) := box17503_15_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1306_run0_eq : (box17503_15_gram1304_right.bind (run row17503Orientation.signs 2 0x903191a8)) = box17503_15_gram1306_run0 := by decide +kernel

private theorem box17503_15_gram1306_run : box17503_15_gram1304_right.bind (run row17503Orientation.signs 2 0x903191a8) = box17503_15_gram1306_run0 :=
  box17503_15_gram1306_run0_eq

private def box17503_15_gram1306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1306_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram1306_left : Option (Grid 11) := box17503_15_gram1306_leftRows.map Grid.ofRows
private theorem box17503_15_gram1306_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1306_run0 0 0 1 8 (177226635255925) false = box17503_15_gram1306_left := by decide +kernel

private def box17503_15_gram1306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1306_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram1306_right : Option (Grid 11) := box17503_15_gram1306_rightRows.map Grid.ofRows
private theorem box17503_15_gram1306_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1306_run0 0 0 1 8 (177226635255925) true = box17503_15_gram1306_right := by decide +kernel

private theorem box17503_15_gram1307_run : box17503_15_gram1306_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1306_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1306_left

private def box17503_15_gram1307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1306_left 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1307_left : Option (Grid 11) := box17503_15_gram1307_leftRows.map Grid.ofRows
private theorem box17503_15_gram1307_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1306_left 0 0 1 10 (139702372770378) false = box17503_15_gram1307_left := by decide +kernel

private def box17503_15_gram1307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1306_left 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1307_right : Option (Grid 11) := box17503_15_gram1307_rightRows.map Grid.ofRows
private theorem box17503_15_gram1307_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1306_left 0 0 1 10 (139702372770378) true = box17503_15_gram1307_right := by decide +kernel

private def box17503_15_gram1308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1307_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_15_gram1308_run0 : Option (Grid 11) := box17503_15_gram1308_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1308_run0_eq : (box17503_15_gram1307_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_15_gram1308_run0 := by decide +kernel

private theorem box17503_15_gram1308_run : box17503_15_gram1307_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_15_gram1308_run0 :=
  box17503_15_gram1308_run0_eq

private def box17503_15_gram1308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1308_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1308_left : Option (Grid 11) := box17503_15_gram1308_leftRows.map Grid.ofRows
private theorem box17503_15_gram1308_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1308_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1308_left := by decide +kernel

private def box17503_15_gram1308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1308_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1308_right : Option (Grid 11) := box17503_15_gram1308_rightRows.map Grid.ofRows
private theorem box17503_15_gram1308_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1308_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1308_right := by decide +kernel

private def box17503_15_gram1309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1308_left.bind (run row17503Orientation.signs 8 0x4031435154a15198619464a961a995a895a393814381a941903153a891a8718387a1a381))).map Grid.toRows)
private def box17503_15_gram1309_run0 : Option (Grid 11) := box17503_15_gram1309_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1309_run0_eq : (box17503_15_gram1308_left.bind (run row17503Orientation.signs 8 0x4031435154a15198619464a961a995a895a393814381a941903153a891a8718387a1a381)) = box17503_15_gram1309_run0 := by decide +kernel

private def box17503_15_gram1309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1309_run0.bind (run row17503Orientation.signs 8 0x4031435154a15198619464a961a995a895a39381))).map Grid.toRows)
private def box17503_15_gram1309_run8 : Option (Grid 11) := box17503_15_gram1309_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1309_run8_eq : (box17503_15_gram1309_run0.bind (run row17503Orientation.signs 8 0x4031435154a15198619464a961a995a895a39381)) = box17503_15_gram1309_run8 := by decide +kernel

private def box17503_15_gram1309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1309_run8.bind (run row17503Orientation.signs 2 0x40314351))).map Grid.toRows)
private def box17503_15_gram1309_run16 : Option (Grid 11) := box17503_15_gram1309_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1309_run16_eq : (box17503_15_gram1309_run8.bind (run row17503Orientation.signs 2 0x40314351)) = box17503_15_gram1309_run16 := by decide +kernel

private theorem box17503_15_gram1309_run : box17503_15_gram1308_left.bind (run row17503Orientation.signs 18 0x4031435154a15198619464a961a995a895a393814381a941903153a891a8718387a1a381) = box17503_15_gram1309_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4031435154a15198619464a961a995a895a393814381a941903153a891a8718387a1a381 box17503_15_gram1309_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4031435154a15198619464a961a995a895a39381 box17503_15_gram1309_run8_eq (box17503_15_gram1309_run16_eq))

private def box17503_15_gram1309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1309_run16 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1309_left : Option (Grid 11) := box17503_15_gram1309_leftRows.map Grid.ofRows
private theorem box17503_15_gram1309_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1309_run16 0 0 1 8 (165292165390749) false = box17503_15_gram1309_left := by decide +kernel

private def box17503_15_gram1309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1309_run16 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1309_right : Option (Grid 11) := box17503_15_gram1309_rightRows.map Grid.ofRows
private theorem box17503_15_gram1309_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1309_run16 0 0 1 8 (165292165390749) true = box17503_15_gram1309_right := by decide +kernel

private def box17503_15_gram1310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1309_left.bind (run row17503Orientation.signs 8 0x605260816571506161808630613065206310619460846052657140318690648063806120605265714351215075a154a1867190a850a85198a0987183504384a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1310_run0 : Option (Grid 11) := box17503_15_gram1310_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1310_run0_eq : (box17503_15_gram1309_left.bind (run row17503Orientation.signs 8 0x605260816571506161808630613065206310619460846052657140318690648063806120605265714351215075a154a1867190a850a85198a0987183504384a1a08190818031)) = box17503_15_gram1310_run0 := by decide +kernel

private def box17503_15_gram1310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1310_run0.bind (run row17503Orientation.signs 8 0x605260816571506161808630613065206310619460846052657140318690648063806120605265714351215075a154a1867190a850a8))).map Grid.toRows)
private def box17503_15_gram1310_run8 : Option (Grid 11) := box17503_15_gram1310_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1310_run8_eq : (box17503_15_gram1310_run0.bind (run row17503Orientation.signs 8 0x605260816571506161808630613065206310619460846052657140318690648063806120605265714351215075a154a1867190a850a8)) = box17503_15_gram1310_run8 := by decide +kernel

private def box17503_15_gram1310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1310_run8.bind (run row17503Orientation.signs 8 0x6052608165715061618086306130652063106194608460526571403186906480638061206052))).map Grid.toRows)
private def box17503_15_gram1310_run16 : Option (Grid 11) := box17503_15_gram1310_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1310_run16_eq : (box17503_15_gram1310_run8.bind (run row17503Orientation.signs 8 0x6052608165715061618086306130652063106194608460526571403186906480638061206052)) = box17503_15_gram1310_run16 := by decide +kernel

private def box17503_15_gram1310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1310_run16.bind (run row17503Orientation.signs 8 0x60526081657150616180863061306520631061946084))).map Grid.toRows)
private def box17503_15_gram1310_run24 : Option (Grid 11) := box17503_15_gram1310_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1310_run24_eq : (box17503_15_gram1310_run16.bind (run row17503Orientation.signs 8 0x60526081657150616180863061306520631061946084)) = box17503_15_gram1310_run24 := by decide +kernel

private def box17503_15_gram1310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1310_run24.bind (run row17503Orientation.signs 3 0x605260816571))).map Grid.toRows)
private def box17503_15_gram1310_run32 : Option (Grid 11) := box17503_15_gram1310_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1310_run32_eq : (box17503_15_gram1310_run24.bind (run row17503Orientation.signs 3 0x605260816571)) = box17503_15_gram1310_run32 := by decide +kernel

private theorem box17503_15_gram1310_run : box17503_15_gram1309_left.bind (run row17503Orientation.signs 35 0x605260816571506161808630613065206310619460846052657140318690648063806120605265714351215075a154a1867190a850a85198a0987183504384a1a08190818031) = box17503_15_gram1310_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x605260816571506161808630613065206310619460846052657140318690648063806120605265714351215075a154a1867190a850a85198a0987183504384a1a08190818031 box17503_15_gram1310_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x605260816571506161808630613065206310619460846052657140318690648063806120605265714351215075a154a1867190a850a8 box17503_15_gram1310_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x6052608165715061618086306130652063106194608460526571403186906480638061206052 box17503_15_gram1310_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x60526081657150616180863061306520631061946084 box17503_15_gram1310_run24_eq (box17503_15_gram1310_run32_eq))))

def box17503_15_gram1310 : Tree 11 := .close 35 0x605260816571506161808630613065206310619460846052657140318690648063806120605265714351215075a154a1867190a850a85198a0987183504384a1a08190818031
private theorem box17503_15_gram1310_checked : box17503_15_gram1310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1309_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1310_run (by decide +kernel)

private def box17503_15_gram1311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1309_right.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a851a85198a0986084708387a184a170a140a1a981a381a0819081867184318031))).map Grid.toRows)
private def box17503_15_gram1311_run0 : Option (Grid 11) := box17503_15_gram1311_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1311_run0_eq : (box17503_15_gram1309_right.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a851a85198a0986084708387a184a170a140a1a981a381a0819081867184318031)) = box17503_15_gram1311_run0 := by decide +kernel

private def box17503_15_gram1311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1311_run0.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a851a85198a0986084708387a184a170a1))).map Grid.toRows)
private def box17503_15_gram1311_run8 : Option (Grid 11) := box17503_15_gram1311_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1311_run8_eq : (box17503_15_gram1311_run0.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a851a85198a0986084708387a184a170a1)) = box17503_15_gram1311_run8 := by decide +kernel

private def box17503_15_gram1311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1311_run8.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram1311_run16 : Option (Grid 11) := box17503_15_gram1311_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1311_run16_eq : (box17503_15_gram1311_run8.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a8)) = box17503_15_gram1311_run16 := by decide +kernel

private def box17503_15_gram1311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1311_run16.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0))).map Grid.toRows)
private def box17503_15_gram1311_run24 : Option (Grid 11) := box17503_15_gram1311_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1311_run24_eq : (box17503_15_gram1311_run16.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0)) = box17503_15_gram1311_run24 := by decide +kernel

private def box17503_15_gram1311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1311_run24.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a1))).map Grid.toRows)
private def box17503_15_gram1311_run32 : Option (Grid 11) := box17503_15_gram1311_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1311_run32_eq : (box17503_15_gram1311_run24.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a1)) = box17503_15_gram1311_run32 := by decide +kernel

private def box17503_15_gram1311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1311_run32.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a85198))).map Grid.toRows)
private def box17503_15_gram1311_run40 : Option (Grid 11) := box17503_15_gram1311_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1311_run40_eq : (box17503_15_gram1311_run32.bind (run row17503Orientation.signs 8 0x90626052608165719271903186215021618021308620321086a932a85198)) = box17503_15_gram1311_run40 := by decide +kernel

private def box17503_15_gram1311_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1311_run40.bind (run row17503Orientation.signs 7 0x9062605260816571927190318621))).map Grid.toRows)
private def box17503_15_gram1311_run48 : Option (Grid 11) := box17503_15_gram1311_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1311_run48_eq : (box17503_15_gram1311_run40.bind (run row17503Orientation.signs 7 0x9062605260816571927190318621)) = box17503_15_gram1311_run48 := by decide +kernel

private theorem box17503_15_gram1311_run : box17503_15_gram1309_right.bind (run row17503Orientation.signs 55 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a851a85198a0986084708387a184a170a140a1a981a381a0819081867184318031) = box17503_15_gram1311_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a851a85198a0986084708387a184a170a140a1a981a381a0819081867184318031 box17503_15_gram1311_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a851a85198a0986084708387a184a170a1 box17503_15_gram1311_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a8 box17503_15_gram1311_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0 box17503_15_gram1311_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a1 box17503_15_gram1311_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x90626052608165719271903186215021618021308620321086a932a85198 box17503_15_gram1311_run40_eq (box17503_15_gram1311_run48_eq))))))

def box17503_15_gram1311 : Tree 11 := .close 55 0x90626052608165719271903186215021618021308620321086a932a851985098a69782a561949062605297a192a19381867165716071a251a941503121a0a21064a961a995a875a893a853a891a851a85198a0986084708387a184a170a140a1a981a381a0819081867184318031
private theorem box17503_15_gram1311_checked : box17503_15_gram1311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1309_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1311_run (by decide +kernel)

def box17503_15_gram1309 : Tree 11 := .split 18 0x4031435154a15198619464a961a995a895a393814381a941903153a891a8718387a1a381 1 8 (165292165390749) box17503_15_gram1310 box17503_15_gram1311
private theorem box17503_15_gram1309_checked : box17503_15_gram1309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1308_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1309_run box17503_15_gram1309_left_eq box17503_15_gram1309_right_eq box17503_15_gram1310_checked box17503_15_gram1311_checked

private def box17503_15_gram1312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1308_right.bind (run row17503Orientation.signs 4 0xa941503153a851a8))).map Grid.toRows)
private def box17503_15_gram1312_run0 : Option (Grid 11) := box17503_15_gram1312_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1312_run0_eq : (box17503_15_gram1308_right.bind (run row17503Orientation.signs 4 0xa941503153a851a8)) = box17503_15_gram1312_run0 := by decide +kernel

private theorem box17503_15_gram1312_run : box17503_15_gram1308_right.bind (run row17503Orientation.signs 4 0xa941503153a851a8) = box17503_15_gram1312_run0 :=
  box17503_15_gram1312_run0_eq

private def box17503_15_gram1312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1312_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1312_left : Option (Grid 11) := box17503_15_gram1312_leftRows.map Grid.ofRows
private theorem box17503_15_gram1312_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1312_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1312_left := by decide +kernel

private def box17503_15_gram1312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1312_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1312_right : Option (Grid 11) := box17503_15_gram1312_rightRows.map Grid.ofRows
private theorem box17503_15_gram1312_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1312_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1312_right := by decide +kernel

private def box17503_15_gram1313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1312_left.bind (run row17503Orientation.signs 5 0x95a37183a38193818031))).map Grid.toRows)
private def box17503_15_gram1313_run0 : Option (Grid 11) := box17503_15_gram1313_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1313_run0_eq : (box17503_15_gram1312_left.bind (run row17503Orientation.signs 5 0x95a37183a38193818031)) = box17503_15_gram1313_run0 := by decide +kernel

private theorem box17503_15_gram1313_run : box17503_15_gram1312_left.bind (run row17503Orientation.signs 5 0x95a37183a38193818031) = box17503_15_gram1313_run0 :=
  box17503_15_gram1313_run0_eq

private def box17503_15_gram1313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1313_run0 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1313_left : Option (Grid 11) := box17503_15_gram1313_leftRows.map Grid.ofRows
private theorem box17503_15_gram1313_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1313_run0 0 0 1 10 (133563052548788) false = box17503_15_gram1313_left := by decide +kernel

private def box17503_15_gram1313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1313_run0 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1313_right : Option (Grid 11) := box17503_15_gram1313_rightRows.map Grid.ofRows
private theorem box17503_15_gram1313_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1313_run0 0 0 1 10 (133563052548788) true = box17503_15_gram1313_right := by decide +kernel

private def box17503_15_gram1314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1313_left.bind (run row17503Orientation.signs 6 0x75a1a081a251a03151a8a381))).map Grid.toRows)
private def box17503_15_gram1314_run0 : Option (Grid 11) := box17503_15_gram1314_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1314_run0_eq : (box17503_15_gram1313_left.bind (run row17503Orientation.signs 6 0x75a1a081a251a03151a8a381)) = box17503_15_gram1314_run0 := by decide +kernel

private theorem box17503_15_gram1314_run : box17503_15_gram1313_left.bind (run row17503Orientation.signs 6 0x75a1a081a251a03151a8a381) = box17503_15_gram1314_run0 :=
  box17503_15_gram1314_run0_eq

private def box17503_15_gram1314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1314_run0 0 0 8 10 (-109005771662428) false).map Grid.toRows)
private def box17503_15_gram1314_left : Option (Grid 11) := box17503_15_gram1314_leftRows.map Grid.ofRows
private theorem box17503_15_gram1314_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1314_run0 0 0 8 10 (-109005771662428) false = box17503_15_gram1314_left := by decide +kernel

private def box17503_15_gram1314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1314_run0 0 0 8 10 (-109005771662428) true).map Grid.toRows)
private def box17503_15_gram1314_right : Option (Grid 11) := box17503_15_gram1314_rightRows.map Grid.ofRows
private theorem box17503_15_gram1314_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1314_run0 0 0 8 10 (-109005771662428) true = box17503_15_gram1314_right := by decide +kernel

private def box17503_15_gram1315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1314_left.bind (run row17503Orientation.signs 8 0x312032a9927621766194a2517251648021306120605297a175a193813251a94121a0321053a891a851a850a886a7718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1315_run0 : Option (Grid 11) := box17503_15_gram1315_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1315_run0_eq : (box17503_15_gram1314_left.bind (run row17503Orientation.signs 8 0x312032a9927621766194a2517251648021306120605297a175a193813251a94121a0321053a891a851a850a886a7718387a184a140a1a381a081a25121a0)) = box17503_15_gram1315_run0 := by decide +kernel

private def box17503_15_gram1315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1315_run0.bind (run row17503Orientation.signs 8 0x312032a9927621766194a2517251648021306120605297a175a193813251a94121a0321053a891a851a850a886a7))).map Grid.toRows)
private def box17503_15_gram1315_run8 : Option (Grid 11) := box17503_15_gram1315_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1315_run8_eq : (box17503_15_gram1315_run0.bind (run row17503Orientation.signs 8 0x312032a9927621766194a2517251648021306120605297a175a193813251a94121a0321053a891a851a850a886a7)) = box17503_15_gram1315_run8 := by decide +kernel

private def box17503_15_gram1315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1315_run8.bind (run row17503Orientation.signs 8 0x312032a9927621766194a2517251648021306120605297a175a193813251))).map Grid.toRows)
private def box17503_15_gram1315_run16 : Option (Grid 11) := box17503_15_gram1315_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1315_run16_eq : (box17503_15_gram1315_run8.bind (run row17503Orientation.signs 8 0x312032a9927621766194a2517251648021306120605297a175a193813251)) = box17503_15_gram1315_run16 := by decide +kernel

private def box17503_15_gram1315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1315_run16.bind (run row17503Orientation.signs 7 0x312032a9927621766194a2517251))).map Grid.toRows)
private def box17503_15_gram1315_run24 : Option (Grid 11) := box17503_15_gram1315_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1315_run24_eq : (box17503_15_gram1315_run16.bind (run row17503Orientation.signs 7 0x312032a9927621766194a2517251)) = box17503_15_gram1315_run24 := by decide +kernel

private theorem box17503_15_gram1315_run : box17503_15_gram1314_left.bind (run row17503Orientation.signs 31 0x312032a9927621766194a2517251648021306120605297a175a193813251a94121a0321053a891a851a850a886a7718387a184a140a1a381a081a25121a0) = box17503_15_gram1315_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312032a9927621766194a2517251648021306120605297a175a193813251a94121a0321053a891a851a850a886a7718387a184a140a1a381a081a25121a0 box17503_15_gram1315_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a9927621766194a2517251648021306120605297a175a193813251a94121a0321053a891a851a850a886a7 box17503_15_gram1315_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a9927621766194a2517251648021306120605297a175a193813251 box17503_15_gram1315_run16_eq (box17503_15_gram1315_run24_eq)))

def box17503_15_gram1315 : Tree 11 := .close 31 0x312032a9927621766194a2517251648021306120605297a175a193813251a94121a0321053a891a851a850a886a7718387a184a140a1a381a081a25121a0
private theorem box17503_15_gram1315_checked : box17503_15_gram1315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1314_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1315_run (by decide +kernel)

private def box17503_15_gram1316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1314_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718387a175a13251a94121a053a891a851a887a5a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1316_run0 : Option (Grid 11) := box17503_15_gram1316_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1316_run0_eq : (box17503_15_gram1314_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718387a175a13251a94121a053a891a851a887a5a381a081a25121a0)) = box17503_15_gram1316_run0 := by decide +kernel

private def box17503_15_gram1316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1316_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718387a175a13251a94121a0))).map Grid.toRows)
private def box17503_15_gram1316_run8 : Option (Grid 11) := box17503_15_gram1316_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1316_run8_eq : (box17503_15_gram1316_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a251725121303210718387a175a13251a94121a0)) = box17503_15_gram1316_run8 := by decide +kernel

private def box17503_15_gram1316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1316_run8.bind (run row17503Orientation.signs 7 0x312032a921a9927697a1a2517251))).map Grid.toRows)
private def box17503_15_gram1316_run16 : Option (Grid 11) := box17503_15_gram1316_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1316_run16_eq : (box17503_15_gram1316_run8.bind (run row17503Orientation.signs 7 0x312032a921a9927697a1a2517251)) = box17503_15_gram1316_run16 := by decide +kernel

private theorem box17503_15_gram1316_run : box17503_15_gram1314_right.bind (run row17503Orientation.signs 23 0x312032a921a9927697a1a251725121303210718387a175a13251a94121a053a891a851a887a5a381a081a25121a0) = box17503_15_gram1316_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a9927697a1a251725121303210718387a175a13251a94121a053a891a851a887a5a381a081a25121a0 box17503_15_gram1316_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a9927697a1a251725121303210718387a175a13251a94121a0 box17503_15_gram1316_run8_eq (box17503_15_gram1316_run16_eq))

def box17503_15_gram1316 : Tree 11 := .close 23 0x312032a921a9927697a1a251725121303210718387a175a13251a94121a053a891a851a887a5a381a081a25121a0
private theorem box17503_15_gram1316_checked : box17503_15_gram1316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1314_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1316_run (by decide +kernel)

def box17503_15_gram1314 : Tree 11 := .split 6 0x75a1a081a251a03151a8a381 8 10 (-109005771662428) box17503_15_gram1315 box17503_15_gram1316
private theorem box17503_15_gram1314_checked : box17503_15_gram1314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1313_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1314_run box17503_15_gram1314_left_eq box17503_15_gram1314_right_eq box17503_15_gram1315_checked box17503_15_gram1316_checked

private def box17503_15_gram1317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1313_right.bind (run row17503Orientation.signs 8 0x6180863061308610631060846052867165716380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a184a140a1a081a031))).map Grid.toRows)
private def box17503_15_gram1317_run0 : Option (Grid 11) := box17503_15_gram1317_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1317_run0_eq : (box17503_15_gram1313_right.bind (run row17503Orientation.signs 8 0x6180863061308610631060846052867165716380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a184a140a1a081a031)) = box17503_15_gram1317_run0 := by decide +kernel

private def box17503_15_gram1317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1317_run0.bind (run row17503Orientation.signs 8 0x6180863061308610631060846052867165716380612061946052657164806120605286716571619475a164a95198a94195a891a861a8))).map Grid.toRows)
private def box17503_15_gram1317_run8 : Option (Grid 11) := box17503_15_gram1317_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1317_run8_eq : (box17503_15_gram1317_run0.bind (run row17503Orientation.signs 8 0x6180863061308610631060846052867165716380612061946052657164806120605286716571619475a164a95198a94195a891a861a8)) = box17503_15_gram1317_run8 := by decide +kernel

private def box17503_15_gram1317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1317_run8.bind (run row17503Orientation.signs 8 0x6180863061308610631060846052867165716380612061946052657164806120605286716571))).map Grid.toRows)
private def box17503_15_gram1317_run16 : Option (Grid 11) := box17503_15_gram1317_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1317_run16_eq : (box17503_15_gram1317_run8.bind (run row17503Orientation.signs 8 0x6180863061308610631060846052867165716380612061946052657164806120605286716571)) = box17503_15_gram1317_run16 := by decide +kernel

private def box17503_15_gram1317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1317_run16.bind (run row17503Orientation.signs 8 0x61808630613086106310608460528671657163806120))).map Grid.toRows)
private def box17503_15_gram1317_run24 : Option (Grid 11) := box17503_15_gram1317_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1317_run24_eq : (box17503_15_gram1317_run16.bind (run row17503Orientation.signs 8 0x61808630613086106310608460528671657163806120)) = box17503_15_gram1317_run24 := by decide +kernel

private def box17503_15_gram1317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1317_run24.bind (run row17503Orientation.signs 3 0x618086306130))).map Grid.toRows)
private def box17503_15_gram1317_run32 : Option (Grid 11) := box17503_15_gram1317_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1317_run32_eq : (box17503_15_gram1317_run24.bind (run row17503Orientation.signs 3 0x618086306130)) = box17503_15_gram1317_run32 := by decide +kernel

private theorem box17503_15_gram1317_run : box17503_15_gram1313_right.bind (run row17503Orientation.signs 35 0x6180863061308610631060846052867165716380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a184a140a1a081a031) = box17503_15_gram1317_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x6180863061308610631060846052867165716380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a184a140a1a081a031 box17503_15_gram1317_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x6180863061308610631060846052867165716380612061946052657164806120605286716571619475a164a95198a94195a891a861a8 box17503_15_gram1317_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x6180863061308610631060846052867165716380612061946052657164806120605286716571 box17503_15_gram1317_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x61808630613086106310608460528671657163806120 box17503_15_gram1317_run24_eq (box17503_15_gram1317_run32_eq))))

def box17503_15_gram1317 : Tree 11 := .close 35 0x6180863061308610631060846052867165716380612061946052657164806120605286716571619475a164a95198a94195a891a861a850a891a4718387a184a140a1a081a031
private theorem box17503_15_gram1317_checked : box17503_15_gram1317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1313_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1317_run (by decide +kernel)

def box17503_15_gram1313 : Tree 11 := .split 5 0x95a37183a38193818031 1 10 (133563052548788) box17503_15_gram1314 box17503_15_gram1317
private theorem box17503_15_gram1313_checked : box17503_15_gram1313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1312_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1313_run box17503_15_gram1313_left_eq box17503_15_gram1313_right_eq box17503_15_gram1314_checked box17503_15_gram1317_checked

private def box17503_15_gram1318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1312_right.bind (run row17503Orientation.signs 8 0x403143515198619454a164a995a85198a94195a853a891a895a3718387a1a3819381a08184318031))).map Grid.toRows)
private def box17503_15_gram1318_run0 : Option (Grid 11) := box17503_15_gram1318_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1318_run0_eq : (box17503_15_gram1312_right.bind (run row17503Orientation.signs 8 0x403143515198619454a164a995a85198a94195a853a891a895a3718387a1a3819381a08184318031)) = box17503_15_gram1318_run0 := by decide +kernel

private def box17503_15_gram1318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1318_run0.bind (run row17503Orientation.signs 8 0x403143515198619454a164a995a85198a94195a853a891a8))).map Grid.toRows)
private def box17503_15_gram1318_run8 : Option (Grid 11) := box17503_15_gram1318_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1318_run8_eq : (box17503_15_gram1318_run0.bind (run row17503Orientation.signs 8 0x403143515198619454a164a995a85198a94195a853a891a8)) = box17503_15_gram1318_run8 := by decide +kernel

private def box17503_15_gram1318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1318_run8.bind (run row17503Orientation.signs 4 0x4031435151986194))).map Grid.toRows)
private def box17503_15_gram1318_run16 : Option (Grid 11) := box17503_15_gram1318_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1318_run16_eq : (box17503_15_gram1318_run8.bind (run row17503Orientation.signs 4 0x4031435151986194)) = box17503_15_gram1318_run16 := by decide +kernel

private theorem box17503_15_gram1318_run : box17503_15_gram1312_right.bind (run row17503Orientation.signs 20 0x403143515198619454a164a995a85198a94195a853a891a895a3718387a1a3819381a08184318031) = box17503_15_gram1318_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x403143515198619454a164a995a85198a94195a853a891a895a3718387a1a3819381a08184318031 box17503_15_gram1318_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x403143515198619454a164a995a85198a94195a853a891a8 box17503_15_gram1318_run8_eq (box17503_15_gram1318_run16_eq))

private def box17503_15_gram1318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1318_run16 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1318_left : Option (Grid 11) := box17503_15_gram1318_leftRows.map Grid.ofRows
private theorem box17503_15_gram1318_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1318_run16 0 0 1 10 (133563052548788) false = box17503_15_gram1318_left := by decide +kernel

private def box17503_15_gram1318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1318_run16 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1318_right : Option (Grid 11) := box17503_15_gram1318_rightRows.map Grid.ofRows
private theorem box17503_15_gram1318_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1318_run16 0 0 1 10 (133563052548788) true = box17503_15_gram1318_right := by decide +kernel

private def box17503_15_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1318_left.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571648086306130631061946084605286716571648063806120619450436052867165714351215064a961a953a8504375a184a154a140a1a381a941))).map Grid.toRows)
private def box17503_15_gram1319_run0 : Option (Grid 11) := box17503_15_gram1319_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1319_run0_eq : (box17503_15_gram1318_left.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571648086306130631061946084605286716571648063806120619450436052867165714351215064a961a953a8504375a184a154a140a1a381a941)) = box17503_15_gram1319_run0 := by decide +kernel

private def box17503_15_gram1319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1319_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571648086306130631061946084605286716571648063806120619450436052867165714351215064a961a9))).map Grid.toRows)
private def box17503_15_gram1319_run8 : Option (Grid 11) := box17503_15_gram1319_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1319_run8_eq : (box17503_15_gram1319_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608460526571648086306130631061946084605286716571648063806120619450436052867165714351215064a961a9)) = box17503_15_gram1319_run8 := by decide +kernel

private def box17503_15_gram1319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1319_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061306310619460846052867165716480638061206194))).map Grid.toRows)
private def box17503_15_gram1319_run16 : Option (Grid 11) := box17503_15_gram1319_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1319_run16_eq : (box17503_15_gram1319_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265716480863061306310619460846052867165716480638061206194)) = box17503_15_gram1319_run16 := by decide +kernel

private def box17503_15_gram1319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1319_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657164808630613063106194))).map Grid.toRows)
private def box17503_15_gram1319_run24 : Option (Grid 11) := box17503_15_gram1319_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1319_run24_eq : (box17503_15_gram1319_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846052657164808630613063106194)) = box17503_15_gram1319_run24 := by decide +kernel

private def box17503_15_gram1319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1319_run24.bind (run row17503Orientation.signs 4 0x8630861063106194))).map Grid.toRows)
private def box17503_15_gram1319_run32 : Option (Grid 11) := box17503_15_gram1319_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1319_run32_eq : (box17503_15_gram1319_run24.bind (run row17503Orientation.signs 4 0x8630861063106194)) = box17503_15_gram1319_run32 := by decide +kernel

private theorem box17503_15_gram1319_run : box17503_15_gram1318_left.bind (run row17503Orientation.signs 36 0x8630861063106194608460526571648086306130631061946084605286716571648063806120619450436052867165714351215064a961a953a8504375a184a154a140a1a381a941) = box17503_15_gram1319_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x8630861063106194608460526571648086306130631061946084605286716571648063806120619450436052867165714351215064a961a953a8504375a184a154a140a1a381a941 box17503_15_gram1319_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x8630861063106194608460526571648086306130631061946084605286716571648063806120619450436052867165714351215064a961a9 box17503_15_gram1319_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x86308610631061946084605265716480863061306310619460846052867165716480638061206194 box17503_15_gram1319_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x863086106310619460846052657164808630613063106194 box17503_15_gram1319_run24_eq (box17503_15_gram1319_run32_eq))))

def box17503_15_gram1319 : Tree 11 := .close 36 0x8630861063106194608460526571648086306130631061946084605286716571648063806120619450436052867165714351215064a961a953a8504375a184a154a140a1a381a941
private theorem box17503_15_gram1319_checked : box17503_15_gram1319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1318_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1319_run (by decide +kernel)

private def box17503_15_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1318_right.bind (run row17503Orientation.signs 8 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a21064a995a893a853a891a891a4708387a175a184a170a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_15_gram1320_run0 : Option (Grid 11) := box17503_15_gram1320_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1320_run0_eq : (box17503_15_gram1318_right.bind (run row17503Orientation.signs 8 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a21064a995a893a853a891a891a4708387a175a184a170a140a1a381a081a941a031)) = box17503_15_gram1320_run0 := by decide +kernel

private def box17503_15_gram1320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1320_run0.bind (run row17503Orientation.signs 8 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a21064a995a893a853a891a891a4708387a1))).map Grid.toRows)
private def box17503_15_gram1320_run8 : Option (Grid 11) := box17503_15_gram1320_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1320_run8_eq : (box17503_15_gram1320_run0.bind (run row17503Orientation.signs 8 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a21064a995a893a853a891a891a4708387a1)) = box17503_15_gram1320_run8 := by decide +kernel

private def box17503_15_gram1320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1320_run8.bind (run row17503Orientation.signs 8 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a210))).map Grid.toRows)
private def box17503_15_gram1320_run16 : Option (Grid 11) := box17503_15_gram1320_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1320_run16_eq : (box17503_15_gram1320_run8.bind (run row17503Orientation.signs 8 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a210)) = box17503_15_gram1320_run16 := by decide +kernel

private def box17503_15_gram1320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1320_run16.bind (run row17503Orientation.signs 8 0x93109062605292a165716071213061a932956194608492a3))).map Grid.toRows)
private def box17503_15_gram1320_run24 : Option (Grid 11) := box17503_15_gram1320_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1320_run24_eq : (box17503_15_gram1320_run16.bind (run row17503Orientation.signs 8 0x93109062605292a165716071213061a932956194608492a3)) = box17503_15_gram1320_run24 := by decide +kernel

private def box17503_15_gram1320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1320_run24.bind (run row17503Orientation.signs 4 0x93109062605292a1))).map Grid.toRows)
private def box17503_15_gram1320_run32 : Option (Grid 11) := box17503_15_gram1320_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1320_run32_eq : (box17503_15_gram1320_run24.bind (run row17503Orientation.signs 4 0x93109062605292a1)) = box17503_15_gram1320_run32 := by decide +kernel

private theorem box17503_15_gram1320_run : box17503_15_gram1318_right.bind (run row17503Orientation.signs 36 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a21064a995a893a853a891a891a4708387a175a184a170a140a1a381a081a941a031) = box17503_15_gram1320_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a21064a995a893a853a891a891a4708387a175a184a170a140a1a381a081a941a031 box17503_15_gram1320_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a21064a995a893a853a891a891a4708387a1 box17503_15_gram1320_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a210 box17503_15_gram1320_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93109062605292a165716071213061a932956194608492a3 box17503_15_gram1320_run24_eq (box17503_15_gram1320_run32_eq))))

def box17503_15_gram1320 : Tree 11 := .close 36 0x93109062605292a165716071213061a932956194608492a35043938190818671a251a94121a0a21064a995a893a853a891a891a4708387a175a184a170a140a1a381a081a941a031
private theorem box17503_15_gram1320_checked : box17503_15_gram1320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1318_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1320_run (by decide +kernel)

def box17503_15_gram1318 : Tree 11 := .split 20 0x403143515198619454a164a995a85198a94195a853a891a895a3718387a1a3819381a08184318031 1 10 (133563052548788) box17503_15_gram1319 box17503_15_gram1320
private theorem box17503_15_gram1318_checked : box17503_15_gram1318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1312_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1318_run box17503_15_gram1318_left_eq box17503_15_gram1318_right_eq box17503_15_gram1319_checked box17503_15_gram1320_checked

def box17503_15_gram1312 : Tree 11 := .split 4 0xa941503153a851a8 1 8 (165292165390749) box17503_15_gram1313 box17503_15_gram1318
private theorem box17503_15_gram1312_checked : box17503_15_gram1312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1308_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1312_run box17503_15_gram1312_left_eq box17503_15_gram1312_right_eq box17503_15_gram1313_checked box17503_15_gram1318_checked

def box17503_15_gram1308 : Tree 11 := .split 1 0xa371 8 10 (-115145091884018) box17503_15_gram1309 box17503_15_gram1312
private theorem box17503_15_gram1308_checked : box17503_15_gram1308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1307_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1308_run box17503_15_gram1308_left_eq box17503_15_gram1308_right_eq box17503_15_gram1309_checked box17503_15_gram1312_checked

private def box17503_15_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1307_right.bind (run row17503Orientation.signs 8 0x619464a995a1a94191a8519891a4718387a1a371a031))).map Grid.toRows)
private def box17503_15_gram1321_run0 : Option (Grid 11) := box17503_15_gram1321_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1321_run0_eq : (box17503_15_gram1307_right.bind (run row17503Orientation.signs 8 0x619464a995a1a94191a8519891a4718387a1a371a031)) = box17503_15_gram1321_run0 := by decide +kernel

private def box17503_15_gram1321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1321_run0.bind (run row17503Orientation.signs 3 0x619464a995a1))).map Grid.toRows)
private def box17503_15_gram1321_run8 : Option (Grid 11) := box17503_15_gram1321_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1321_run8_eq : (box17503_15_gram1321_run0.bind (run row17503Orientation.signs 3 0x619464a995a1)) = box17503_15_gram1321_run8 := by decide +kernel

private theorem box17503_15_gram1321_run : box17503_15_gram1307_right.bind (run row17503Orientation.signs 11 0x619464a995a1a94191a8519891a4718387a1a371a031) = box17503_15_gram1321_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a995a1a94191a8519891a4718387a1a371a031 box17503_15_gram1321_run0_eq (box17503_15_gram1321_run8_eq)

private def box17503_15_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1321_run8 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1321_left : Option (Grid 11) := box17503_15_gram1321_leftRows.map Grid.ofRows
private theorem box17503_15_gram1321_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1321_run8 0 0 8 10 (-115145091884018) false = box17503_15_gram1321_left := by decide +kernel

private def box17503_15_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1321_run8 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1321_right : Option (Grid 11) := box17503_15_gram1321_rightRows.map Grid.ofRows
private theorem box17503_15_gram1321_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1321_run8 0 0 8 10 (-115145091884018) true = box17503_15_gram1321_right := by decide +kernel

private def box17503_15_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1321_left.bind (run row17503Orientation.signs 8 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381a08186716571a9418031503195a875a893a853a891a861a851a887a1a981a381))).map Grid.toRows)
private def box17503_15_gram1322_run0 : Option (Grid 11) := box17503_15_gram1322_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1322_run0_eq : (box17503_15_gram1321_left.bind (run row17503Orientation.signs 8 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381a08186716571a9418031503195a875a893a853a891a861a851a887a1a981a381)) = box17503_15_gram1322_run0 := by decide +kernel

private def box17503_15_gram1322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1322_run0.bind (run row17503Orientation.signs 8 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381a08186716571a9418031503195a875a8))).map Grid.toRows)
private def box17503_15_gram1322_run8 : Option (Grid 11) := box17503_15_gram1322_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1322_run8_eq : (box17503_15_gram1322_run0.bind (run row17503Orientation.signs 8 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381a08186716571a9418031503195a875a8)) = box17503_15_gram1322_run8 := by decide +kernel

private def box17503_15_gram1322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1322_run8.bind (run row17503Orientation.signs 8 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381))).map Grid.toRows)
private def box17503_15_gram1322_run16 : Option (Grid 11) := box17503_15_gram1322_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1322_run16_eq : (box17503_15_gram1322_run8.bind (run row17503Orientation.signs 8 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381)) = box17503_15_gram1322_run16 := by decide +kernel

private def box17503_15_gram1322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1322_run16.bind (run row17503Orientation.signs 8 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043))).map Grid.toRows)
private def box17503_15_gram1322_run24 : Option (Grid 11) := box17503_15_gram1322_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1322_run24_eq : (box17503_15_gram1322_run16.bind (run row17503Orientation.signs 8 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043)) = box17503_15_gram1322_run24 := by decide +kernel

private def box17503_15_gram1322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1322_run24.bind (run row17503Orientation.signs 8 0x90626052608165719271976172617251903161802150))).map Grid.toRows)
private def box17503_15_gram1322_run32 : Option (Grid 11) := box17503_15_gram1322_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1322_run32_eq : (box17503_15_gram1322_run24.bind (run row17503Orientation.signs 8 0x90626052608165719271976172617251903161802150)) = box17503_15_gram1322_run32 := by decide +kernel

private def box17503_15_gram1322_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1322_run32.bind (run row17503Orientation.signs 3 0x906260526081))).map Grid.toRows)
private def box17503_15_gram1322_run40 : Option (Grid 11) := box17503_15_gram1322_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1322_run40_eq : (box17503_15_gram1322_run32.bind (run row17503Orientation.signs 3 0x906260526081)) = box17503_15_gram1322_run40 := by decide +kernel

private theorem box17503_15_gram1322_run : box17503_15_gram1321_left.bind (run row17503Orientation.signs 43 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381a08186716571a9418031503195a875a893a853a891a861a851a887a1a981a381) = box17503_15_gram1322_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381a08186716571a9418031503195a875a893a853a891a861a851a887a1a981a381 box17503_15_gram1322_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381a08186716571a9418031503195a875a8 box17503_15_gram1322_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381 box17503_15_gram1322_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043 box17503_15_gram1322_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052608165719271976172617251903161802150 box17503_15_gram1322_run32_eq (box17503_15_gram1322_run40_eq)))))

def box17503_15_gram1322 : Tree 11 := .close 43 0x9062605260816571927197617261725190316180215086a981a961a95198a694619460845043605297a175a154a140a1849143919381a08186716571a9418031503195a875a893a853a891a861a851a887a1a981a381
private theorem box17503_15_gram1322_checked : box17503_15_gram1322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1321_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1322_run (by decide +kernel)

private def box17503_15_gram1323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1321_right.bind (run row17503Orientation.signs 5 0x54a1903195a853a891a8))).map Grid.toRows)
private def box17503_15_gram1323_run0 : Option (Grid 11) := box17503_15_gram1323_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1323_run0_eq : (box17503_15_gram1321_right.bind (run row17503Orientation.signs 5 0x54a1903195a853a891a8)) = box17503_15_gram1323_run0 := by decide +kernel

private theorem box17503_15_gram1323_run : box17503_15_gram1321_right.bind (run row17503Orientation.signs 5 0x54a1903195a853a891a8) = box17503_15_gram1323_run0 :=
  box17503_15_gram1323_run0_eq

private def box17503_15_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1323_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1323_left : Option (Grid 11) := box17503_15_gram1323_leftRows.map Grid.ofRows
private theorem box17503_15_gram1323_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1323_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1323_left := by decide +kernel

private def box17503_15_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1323_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1323_right : Option (Grid 11) := box17503_15_gram1323_rightRows.map Grid.ofRows
private theorem box17503_15_gram1323_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1323_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1323_right := by decide +kernel

private def box17503_15_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1323_left.bind (run row17503Orientation.signs 8 0x6194648086716194435164803210605254a18671215093a853a850a851987183504384a140a18491a38193814381a08190818031))).map Grid.toRows)
private def box17503_15_gram1324_run0 : Option (Grid 11) := box17503_15_gram1324_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1324_run0_eq : (box17503_15_gram1323_left.bind (run row17503Orientation.signs 8 0x6194648086716194435164803210605254a18671215093a853a850a851987183504384a140a18491a38193814381a08190818031)) = box17503_15_gram1324_run0 := by decide +kernel

private def box17503_15_gram1324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1324_run0.bind (run row17503Orientation.signs 8 0x6194648086716194435164803210605254a18671215093a853a850a851987183504384a1))).map Grid.toRows)
private def box17503_15_gram1324_run8 : Option (Grid 11) := box17503_15_gram1324_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1324_run8_eq : (box17503_15_gram1324_run0.bind (run row17503Orientation.signs 8 0x6194648086716194435164803210605254a18671215093a853a850a851987183504384a1)) = box17503_15_gram1324_run8 := by decide +kernel

private def box17503_15_gram1324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1324_run8.bind (run row17503Orientation.signs 8 0x6194648086716194435164803210605254a18671))).map Grid.toRows)
private def box17503_15_gram1324_run16 : Option (Grid 11) := box17503_15_gram1324_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1324_run16_eq : (box17503_15_gram1324_run8.bind (run row17503Orientation.signs 8 0x6194648086716194435164803210605254a18671)) = box17503_15_gram1324_run16 := by decide +kernel

private def box17503_15_gram1324_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1324_run16.bind (run row17503Orientation.signs 2 0x61946480))).map Grid.toRows)
private def box17503_15_gram1324_run24 : Option (Grid 11) := box17503_15_gram1324_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1324_run24_eq : (box17503_15_gram1324_run16.bind (run row17503Orientation.signs 2 0x61946480)) = box17503_15_gram1324_run24 := by decide +kernel

private theorem box17503_15_gram1324_run : box17503_15_gram1323_left.bind (run row17503Orientation.signs 26 0x6194648086716194435164803210605254a18671215093a853a850a851987183504384a140a18491a38193814381a08190818031) = box17503_15_gram1324_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x6194648086716194435164803210605254a18671215093a853a850a851987183504384a140a18491a38193814381a08190818031 box17503_15_gram1324_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x6194648086716194435164803210605254a18671215093a853a850a851987183504384a1 box17503_15_gram1324_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x6194648086716194435164803210605254a18671 box17503_15_gram1324_run16_eq (box17503_15_gram1324_run24_eq)))

private def box17503_15_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1324_run24 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1324_left : Option (Grid 11) := box17503_15_gram1324_leftRows.map Grid.ofRows
private theorem box17503_15_gram1324_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1324_run24 0 0 1 10 (145841692991968) false = box17503_15_gram1324_left := by decide +kernel

private def box17503_15_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1324_run24 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1324_right : Option (Grid 11) := box17503_15_gram1324_rightRows.map Grid.ofRows
private theorem box17503_15_gram1324_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1324_run24 0 0 1 10 (145841692991968) true = box17503_15_gram1324_right := by decide +kernel

private def box17503_15_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1324_left.bind (run row17503Orientation.signs 8 0x8630861063106194609440939062605292a16571a25121a0648061a96084504375a184a154a140a18671a251a941a031))).map Grid.toRows)
private def box17503_15_gram1325_run0 : Option (Grid 11) := box17503_15_gram1325_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1325_run0_eq : (box17503_15_gram1324_left.bind (run row17503Orientation.signs 8 0x8630861063106194609440939062605292a16571a25121a0648061a96084504375a184a154a140a18671a251a941a031)) = box17503_15_gram1325_run0 := by decide +kernel

private def box17503_15_gram1325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1325_run0.bind (run row17503Orientation.signs 8 0x8630861063106194609440939062605292a16571a25121a0648061a960845043))).map Grid.toRows)
private def box17503_15_gram1325_run8 : Option (Grid 11) := box17503_15_gram1325_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1325_run8_eq : (box17503_15_gram1325_run0.bind (run row17503Orientation.signs 8 0x8630861063106194609440939062605292a16571a25121a0648061a960845043)) = box17503_15_gram1325_run8 := by decide +kernel

private def box17503_15_gram1325_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1325_run8.bind (run row17503Orientation.signs 8 0x86308610631061946094409390626052))).map Grid.toRows)
private def box17503_15_gram1325_run16 : Option (Grid 11) := box17503_15_gram1325_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1325_run16_eq : (box17503_15_gram1325_run8.bind (run row17503Orientation.signs 8 0x86308610631061946094409390626052)) = box17503_15_gram1325_run16 := by decide +kernel

private theorem box17503_15_gram1325_run : box17503_15_gram1324_left.bind (run row17503Orientation.signs 24 0x8630861063106194609440939062605292a16571a25121a0648061a96084504375a184a154a140a18671a251a941a031) = box17503_15_gram1325_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8630861063106194609440939062605292a16571a25121a0648061a96084504375a184a154a140a18671a251a941a031 box17503_15_gram1325_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8630861063106194609440939062605292a16571a25121a0648061a960845043 box17503_15_gram1325_run8_eq (box17503_15_gram1325_run16_eq))

def box17503_15_gram1325 : Tree 11 := .close 24 0x8630861063106194609440939062605292a16571a25121a0648061a96084504375a184a154a140a18671a251a941a031
private theorem box17503_15_gram1325_checked : box17503_15_gram1325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1324_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1325_run (by decide +kernel)

private def box17503_15_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1324_right.bind (run row17503Orientation.signs 8 0x90626052908165719271607172617251213061a997a891a851a850a8329591a4608492a3708387a175a170a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_15_gram1326_run0 : Option (Grid 11) := box17503_15_gram1326_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1326_run0_eq : (box17503_15_gram1324_right.bind (run row17503Orientation.signs 8 0x90626052908165719271607172617251213061a997a891a851a850a8329591a4608492a3708387a175a170a1a381a081a251a941a031)) = box17503_15_gram1326_run0 := by decide +kernel

private def box17503_15_gram1326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1326_run0.bind (run row17503Orientation.signs 8 0x90626052908165719271607172617251213061a997a891a851a850a8329591a4608492a37083))).map Grid.toRows)
private def box17503_15_gram1326_run8 : Option (Grid 11) := box17503_15_gram1326_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1326_run8_eq : (box17503_15_gram1326_run0.bind (run row17503Orientation.signs 8 0x90626052908165719271607172617251213061a997a891a851a850a8329591a4608492a37083)) = box17503_15_gram1326_run8 := by decide +kernel

private def box17503_15_gram1326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1326_run8.bind (run row17503Orientation.signs 8 0x90626052908165719271607172617251213061a997a8))).map Grid.toRows)
private def box17503_15_gram1326_run16 : Option (Grid 11) := box17503_15_gram1326_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1326_run16_eq : (box17503_15_gram1326_run8.bind (run row17503Orientation.signs 8 0x90626052908165719271607172617251213061a997a8)) = box17503_15_gram1326_run16 := by decide +kernel

private def box17503_15_gram1326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1326_run16.bind (run row17503Orientation.signs 3 0x906260529081))).map Grid.toRows)
private def box17503_15_gram1326_run24 : Option (Grid 11) := box17503_15_gram1326_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1326_run24_eq : (box17503_15_gram1326_run16.bind (run row17503Orientation.signs 3 0x906260529081)) = box17503_15_gram1326_run24 := by decide +kernel

private theorem box17503_15_gram1326_run : box17503_15_gram1324_right.bind (run row17503Orientation.signs 27 0x90626052908165719271607172617251213061a997a891a851a850a8329591a4608492a3708387a175a170a1a381a081a251a941a031) = box17503_15_gram1326_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x90626052908165719271607172617251213061a997a891a851a850a8329591a4608492a3708387a175a170a1a381a081a251a941a031 box17503_15_gram1326_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x90626052908165719271607172617251213061a997a891a851a850a8329591a4608492a37083 box17503_15_gram1326_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052908165719271607172617251213061a997a8 box17503_15_gram1326_run16_eq (box17503_15_gram1326_run24_eq)))

def box17503_15_gram1326 : Tree 11 := .close 27 0x90626052908165719271607172617251213061a997a891a851a850a8329591a4608492a3708387a175a170a1a381a081a251a941a031
private theorem box17503_15_gram1326_checked : box17503_15_gram1326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1324_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1326_run (by decide +kernel)

def box17503_15_gram1324 : Tree 11 := .split 26 0x6194648086716194435164803210605254a18671215093a853a850a851987183504384a140a18491a38193814381a08190818031 1 10 (145841692991968) box17503_15_gram1325 box17503_15_gram1326
private theorem box17503_15_gram1324_checked : box17503_15_gram1324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1323_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1324_run box17503_15_gram1324_left_eq box17503_15_gram1324_right_eq box17503_15_gram1325_checked box17503_15_gram1326_checked

private def box17503_15_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1323_right.bind (run row17503Orientation.signs 8 0x931090626052938165719271607172617251903121a0a21097a875a893a861a851a850a8708387a170a150a1a0818031))).map Grid.toRows)
private def box17503_15_gram1327_run0 : Option (Grid 11) := box17503_15_gram1327_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1327_run0_eq : (box17503_15_gram1323_right.bind (run row17503Orientation.signs 8 0x931090626052938165719271607172617251903121a0a21097a875a893a861a851a850a8708387a170a150a1a0818031)) = box17503_15_gram1327_run0 := by decide +kernel

private def box17503_15_gram1327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1327_run0.bind (run row17503Orientation.signs 8 0x931090626052938165719271607172617251903121a0a21097a875a893a861a8))).map Grid.toRows)
private def box17503_15_gram1327_run8 : Option (Grid 11) := box17503_15_gram1327_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1327_run8_eq : (box17503_15_gram1327_run0.bind (run row17503Orientation.signs 8 0x931090626052938165719271607172617251903121a0a21097a875a893a861a8)) = box17503_15_gram1327_run8 := by decide +kernel

private def box17503_15_gram1327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1327_run8.bind (run row17503Orientation.signs 8 0x93109062605293816571927160717261))).map Grid.toRows)
private def box17503_15_gram1327_run16 : Option (Grid 11) := box17503_15_gram1327_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1327_run16_eq : (box17503_15_gram1327_run8.bind (run row17503Orientation.signs 8 0x93109062605293816571927160717261)) = box17503_15_gram1327_run16 := by decide +kernel

private theorem box17503_15_gram1327_run : box17503_15_gram1323_right.bind (run row17503Orientation.signs 24 0x931090626052938165719271607172617251903121a0a21097a875a893a861a851a850a8708387a170a150a1a0818031) = box17503_15_gram1327_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x931090626052938165719271607172617251903121a0a21097a875a893a861a851a850a8708387a170a150a1a0818031 box17503_15_gram1327_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x931090626052938165719271607172617251903121a0a21097a875a893a861a8 box17503_15_gram1327_run8_eq (box17503_15_gram1327_run16_eq))

def box17503_15_gram1327 : Tree 11 := .close 24 0x931090626052938165719271607172617251903121a0a21097a875a893a861a851a850a8708387a170a150a1a0818031
private theorem box17503_15_gram1327_checked : box17503_15_gram1327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1323_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1327_run (by decide +kernel)

def box17503_15_gram1323 : Tree 11 := .split 5 0x54a1903195a853a891a8 1 8 (165292165390749) box17503_15_gram1324 box17503_15_gram1327
private theorem box17503_15_gram1323_checked : box17503_15_gram1323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1321_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1323_run box17503_15_gram1323_left_eq box17503_15_gram1323_right_eq box17503_15_gram1324_checked box17503_15_gram1327_checked

def box17503_15_gram1321 : Tree 11 := .split 11 0x619464a995a1a94191a8519891a4718387a1a371a031 8 10 (-115145091884018) box17503_15_gram1322 box17503_15_gram1323
private theorem box17503_15_gram1321_checked : box17503_15_gram1321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1307_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1321_run box17503_15_gram1321_left_eq box17503_15_gram1321_right_eq box17503_15_gram1322_checked box17503_15_gram1323_checked

def box17503_15_gram1307 : Tree 11 := .split 0 0x0 1 10 (139702372770378) box17503_15_gram1308 box17503_15_gram1321
private theorem box17503_15_gram1307_checked : box17503_15_gram1307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1306_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1307_run box17503_15_gram1307_left_eq box17503_15_gram1307_right_eq box17503_15_gram1308_checked box17503_15_gram1321_checked

private def box17503_15_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1306_right.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a031503170a995a853a85198a19495a397a19381a9419031a31053a891a887a1a381a081))).map Grid.toRows)
private def box17503_15_gram1328_run0 : Option (Grid 11) := box17503_15_gram1328_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run0_eq : (box17503_15_gram1306_right.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a031503170a995a853a85198a19495a397a19381a9419031a31053a891a887a1a381a081)) = box17503_15_gram1328_run0 := by decide +kernel

private def box17503_15_gram1328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run0.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a031503170a995a853a85198a19495a397a19381))).map Grid.toRows)
private def box17503_15_gram1328_run8 : Option (Grid 11) := box17503_15_gram1328_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run8_eq : (box17503_15_gram1328_run0.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a031503170a995a853a85198a19495a397a19381)) = box17503_15_gram1328_run8 := by decide +kernel

private def box17503_15_gram1328_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run8.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a0315031))).map Grid.toRows)
private def box17503_15_gram1328_run16 : Option (Grid 11) := box17503_15_gram1328_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run16_eq : (box17503_15_gram1328_run8.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a0315031)) = box17503_15_gram1328_run16 := by decide +kernel

private def box17503_15_gram1328_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run16.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a9))).map Grid.toRows)
private def box17503_15_gram1328_run24 : Option (Grid 11) := box17503_15_gram1328_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run24_eq : (box17503_15_gram1328_run16.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a9)) = box17503_15_gram1328_run24 := by decide +kernel

private def box17503_15_gram1328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run24.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a19381))).map Grid.toRows)
private def box17503_15_gram1328_run32 : Option (Grid 11) := box17503_15_gram1328_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run32_eq : (box17503_15_gram1328_run24.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a19381)) = box17503_15_gram1328_run32 := by decide +kernel

private def box17503_15_gram1328_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run32.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150))).map Grid.toRows)
private def box17503_15_gram1328_run40 : Option (Grid 11) := box17503_15_gram1328_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run40_eq : (box17503_15_gram1328_run32.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150)) = box17503_15_gram1328_run40 := by decide +kernel

private def box17503_15_gram1328_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run40.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a3))).map Grid.toRows)
private def box17503_15_gram1328_run48 : Option (Grid 11) := box17503_15_gram1328_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run48_eq : (box17503_15_gram1328_run40.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a3)) = box17503_15_gram1328_run48 := by decide +kernel

private def box17503_15_gram1328_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run48.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043))).map Grid.toRows)
private def box17503_15_gram1328_run56 : Option (Grid 11) := box17503_15_gram1328_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run56_eq : (box17503_15_gram1328_run48.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043)) = box17503_15_gram1328_run56 := by decide +kernel

private def box17503_15_gram1328_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run56.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a6856194726164516521213032544296))).map Grid.toRows)
private def box17503_15_gram1328_run64 : Option (Grid 11) := box17503_15_gram1328_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run64_eq : (box17503_15_gram1328_run56.bind (run row17503Orientation.signs 8 0x807687a575616521217075a861a8a6856194726164516521213032544296)) = box17503_15_gram1328_run64 := by decide +kernel

private def box17503_15_gram1328_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1328_run64.bind (run row17503Orientation.signs 7 0x807687a575616521217075a861a8))).map Grid.toRows)
private def box17503_15_gram1328_run72 : Option (Grid 11) := box17503_15_gram1328_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1328_run72_eq : (box17503_15_gram1328_run64.bind (run row17503Orientation.signs 7 0x807687a575616521217075a861a8)) = box17503_15_gram1328_run72 := by decide +kernel

private theorem box17503_15_gram1328_run : box17503_15_gram1306_right.bind (run row17503Orientation.signs 79 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a031503170a995a853a85198a19495a397a19381a9419031a31053a891a887a1a381a081) = box17503_15_gram1328_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a031503170a995a853a85198a19495a397a19381a9419031a31053a891a887a1a381a081 box17503_15_gram1328_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a031503170a995a853a85198a19495a397a19381 box17503_15_gram1328_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a0315031 box17503_15_gram1328_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a9 box17503_15_gram1328_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a19381 box17503_15_gram1328_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150 box17503_15_gram1328_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a3 box17503_15_gram1328_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043 box17503_15_gram1328_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x807687a575616521217075a861a8a6856194726164516521213032544296 box17503_15_gram1328_run64_eq (box17503_15_gram1328_run72_eq)))))))))

def box17503_15_gram1328 : Tree 11 := .close 79 0x807687a575616521217075a861a8a68561947261645165212130325442969243425121503210429654a392435043657143514251403121503210429654a39243504375a186714351425140312150321053a85198619454a3708392a193814351a251803150312150a31064a981a961a995a8519854a140a1a941a031503170a995a853a85198a19495a397a19381a9419031a31053a891a887a1a381a081
private theorem box17503_15_gram1328_checked : box17503_15_gram1328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1306_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1328_run (by decide +kernel)

def box17503_15_gram1306 : Tree 11 := .split 2 0x903191a8 1 8 (177226635255925) box17503_15_gram1307 box17503_15_gram1328
private theorem box17503_15_gram1306_checked : box17503_15_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1304_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1306_run box17503_15_gram1306_left_eq box17503_15_gram1306_right_eq box17503_15_gram1307_checked box17503_15_gram1328_checked

def box17503_15_gram1304 : Tree 11 := .split 3 0x91a451a487a1 8 10 (-127423732327198) box17503_15_gram1305 box17503_15_gram1306
theorem box17503_15_gram1304_checked : box17503_15_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1208_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1304_run box17503_15_gram1304_left_eq box17503_15_gram1304_right_eq box17503_15_gram1305_checked box17503_15_gram1306_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
