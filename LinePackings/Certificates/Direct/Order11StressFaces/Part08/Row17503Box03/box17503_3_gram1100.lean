module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1046_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram1100_run0 : Option (Grid 11) := box17503_3_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1100_run0_eq : (box17503_3_gram1046_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram1100_run0 := by decide +kernel

private theorem box17503_3_gram1100_run : box17503_3_gram1046_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram1100_run0 :=
  box17503_3_gram1100_run0_eq

private def box17503_3_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1100_run0 0 0 8 10 (-15844170408248) false).map Grid.toRows)
private def box17503_3_gram1100_left : Option (Grid 11) := box17503_3_gram1100_leftRows.map Grid.ofRows
private theorem box17503_3_gram1100_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1100_run0 0 0 8 10 (-15844170408248) false = box17503_3_gram1100_left := by decide +kernel

private def box17503_3_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1100_run0 0 0 8 10 (-15844170408248) true).map Grid.toRows)
private def box17503_3_gram1100_right : Option (Grid 11) := box17503_3_gram1100_rightRows.map Grid.ofRows
private theorem box17503_3_gram1100_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1100_run0 0 0 8 10 (-15844170408248) true = box17503_3_gram1100_right := by decide +kernel

private theorem box17503_3_gram1101_run : box17503_3_gram1100_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1100_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1100_left

private def box17503_3_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1100_left 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram1101_left : Option (Grid 11) := box17503_3_gram1101_leftRows.map Grid.ofRows
private theorem box17503_3_gram1101_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1100_left 0 0 1 8 (171043600849265) false = box17503_3_gram1101_left := by decide +kernel

private def box17503_3_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1100_left 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram1101_right : Option (Grid 11) := box17503_3_gram1101_rightRows.map Grid.ofRows
private theorem box17503_3_gram1101_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1100_left 0 0 1 8 (171043600849265) true = box17503_3_gram1101_right := by decide +kernel

private def box17503_3_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1101_left.bind (run row17503Orientation.signs 8 0x91a4918393814381a94184a591a451a4918354a19381a94191a451a454a1a94151a49183938151a891838031))).map Grid.toRows)
private def box17503_3_gram1102_run0 : Option (Grid 11) := box17503_3_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1102_run0_eq : (box17503_3_gram1101_left.bind (run row17503Orientation.signs 8 0x91a4918393814381a94184a591a451a4918354a19381a94191a451a454a1a94151a49183938151a891838031)) = box17503_3_gram1102_run0 := by decide +kernel

private def box17503_3_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1102_run0.bind (run row17503Orientation.signs 8 0x91a4918393814381a94184a591a451a4918354a19381a94191a451a4))).map Grid.toRows)
private def box17503_3_gram1102_run8 : Option (Grid 11) := box17503_3_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1102_run8_eq : (box17503_3_gram1102_run0.bind (run row17503Orientation.signs 8 0x91a4918393814381a94184a591a451a4918354a19381a94191a451a4)) = box17503_3_gram1102_run8 := by decide +kernel

private def box17503_3_gram1102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1102_run8.bind (run row17503Orientation.signs 6 0x91a4918393814381a94184a5))).map Grid.toRows)
private def box17503_3_gram1102_run16 : Option (Grid 11) := box17503_3_gram1102_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1102_run16_eq : (box17503_3_gram1102_run8.bind (run row17503Orientation.signs 6 0x91a4918393814381a94184a5)) = box17503_3_gram1102_run16 := by decide +kernel

private theorem box17503_3_gram1102_run : box17503_3_gram1101_left.bind (run row17503Orientation.signs 22 0x91a4918393814381a94184a591a451a4918354a19381a94191a451a454a1a94151a49183938151a891838031) = box17503_3_gram1102_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x91a4918393814381a94184a591a451a4918354a19381a94191a451a454a1a94151a49183938151a891838031 box17503_3_gram1102_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x91a4918393814381a94184a591a451a4918354a19381a94191a451a4 box17503_3_gram1102_run8_eq (box17503_3_gram1102_run16_eq))

private def box17503_3_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1102_run16 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram1102_left : Option (Grid 11) := box17503_3_gram1102_leftRows.map Grid.ofRows
private theorem box17503_3_gram1102_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1102_run16 0 0 1 10 (183073406781041) false = box17503_3_gram1102_left := by decide +kernel

private def box17503_3_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1102_run16 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram1102_right : Option (Grid 11) := box17503_3_gram1102_rightRows.map Grid.ofRows
private theorem box17503_3_gram1102_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1102_run16 0 0 1 10 (183073406781041) true = box17503_3_gram1102_right := by decide +kernel

private def box17503_3_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1102_left.bind (run row17503Orientation.signs 8 0x93a891834381a94193a884a591a454a1a371a941))).map Grid.toRows)
private def box17503_3_gram1103_run0 : Option (Grid 11) := box17503_3_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1103_run0_eq : (box17503_3_gram1102_left.bind (run row17503Orientation.signs 8 0x93a891834381a94193a884a591a454a1a371a941)) = box17503_3_gram1103_run0 := by decide +kernel

private def box17503_3_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1103_run0.bind (run row17503Orientation.signs 2 0x93a89183))).map Grid.toRows)
private def box17503_3_gram1103_run8 : Option (Grid 11) := box17503_3_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1103_run8_eq : (box17503_3_gram1103_run0.bind (run row17503Orientation.signs 2 0x93a89183)) = box17503_3_gram1103_run8 := by decide +kernel

private theorem box17503_3_gram1103_run : box17503_3_gram1102_left.bind (run row17503Orientation.signs 10 0x93a891834381a94193a884a591a454a1a371a941) = box17503_3_gram1103_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a891834381a94193a884a591a454a1a371a941 box17503_3_gram1103_run0_eq (box17503_3_gram1103_run8_eq)

private def box17503_3_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1103_run8 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1103_left : Option (Grid 11) := box17503_3_gram1103_leftRows.map Grid.ofRows
private theorem box17503_3_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1103_run8 0 0 8 10 (-28707957821540) false = box17503_3_gram1103_left := by decide +kernel

private def box17503_3_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1103_run8 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1103_right : Option (Grid 11) := box17503_3_gram1103_rightRows.map Grid.ofRows
private theorem box17503_3_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1103_run8 0 0 8 10 (-28707957821540) true = box17503_3_gram1103_right := by decide +kernel

private def box17503_3_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1103_left.bind (run row17503Orientation.signs 4 0xa25151a454a151a8))).map Grid.toRows)
private def box17503_3_gram1104_run0 : Option (Grid 11) := box17503_3_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1104_run0_eq : (box17503_3_gram1103_left.bind (run row17503Orientation.signs 4 0xa25151a454a151a8)) = box17503_3_gram1104_run0 := by decide +kernel

private theorem box17503_3_gram1104_run : box17503_3_gram1103_left.bind (run row17503Orientation.signs 4 0xa25151a454a151a8) = box17503_3_gram1104_run0 :=
  box17503_3_gram1104_run0_eq

private def box17503_3_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1104_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1104_left : Option (Grid 11) := box17503_3_gram1104_leftRows.map Grid.ofRows
private theorem box17503_3_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1104_run0 0 0 1 8 (158596804176731) false = box17503_3_gram1104_left := by decide +kernel

private def box17503_3_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1104_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1104_right : Option (Grid 11) := box17503_3_gram1104_rightRows.map Grid.ofRows
private theorem box17503_3_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1104_run0 0 0 1 8 (158596804176731) true = box17503_3_gram1104_right := by decide +kernel

private def box17503_3_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1104_left.bind (run row17503Orientation.signs 8 0x80944093905292a1213032a995a893a8a28591a4a943954382a093a853a850a8a94384a150a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_3_gram1105_run0 : Option (Grid 11) := box17503_3_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1105_run0_eq : (box17503_3_gram1104_left.bind (run row17503Orientation.signs 8 0x80944093905292a1213032a995a893a8a28591a4a943954382a093a853a850a8a94384a150a140a1a3814381a08190318031)) = box17503_3_gram1105_run0 := by decide +kernel

private def box17503_3_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1105_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1213032a995a893a8a28591a4a943954382a093a853a850a8a943))).map Grid.toRows)
private def box17503_3_gram1105_run8 : Option (Grid 11) := box17503_3_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1105_run8_eq : (box17503_3_gram1105_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1213032a995a893a8a28591a4a943954382a093a853a850a8a943)) = box17503_3_gram1105_run8 := by decide +kernel

private def box17503_3_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1105_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1213032a995a893a8a285))).map Grid.toRows)
private def box17503_3_gram1105_run16 : Option (Grid 11) := box17503_3_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1105_run16_eq : (box17503_3_gram1105_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1213032a995a893a8a285)) = box17503_3_gram1105_run16 := by decide +kernel

private def box17503_3_gram1105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1105_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_3_gram1105_run24 : Option (Grid 11) := box17503_3_gram1105_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1105_run24_eq : (box17503_3_gram1105_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_3_gram1105_run24 := by decide +kernel

private theorem box17503_3_gram1105_run : box17503_3_gram1104_left.bind (run row17503Orientation.signs 25 0x80944093905292a1213032a995a893a8a28591a4a943954382a093a853a850a8a94384a150a140a1a3814381a08190318031) = box17503_3_gram1105_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x80944093905292a1213032a995a893a8a28591a4a943954382a093a853a850a8a94384a150a140a1a3814381a08190318031 box17503_3_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x80944093905292a1213032a995a893a8a28591a4a943954382a093a853a850a8a943 box17503_3_gram1105_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905292a1213032a995a893a8a285 box17503_3_gram1105_run16_eq (box17503_3_gram1105_run24_eq)))

def box17503_3_gram1105 : Tree 11 := .close 25 0x80944093905292a1213032a995a893a8a28591a4a943954382a093a853a850a8a94384a150a140a1a3814381a08190318031
private theorem box17503_3_gram1105_checked : box17503_3_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1104_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1105_run (by decide +kernel)

private def box17503_3_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1104_right.bind (run row17503Orientation.signs 8 0x80944093905295a893a892a882a5a293a94395434381a251903182a0215093a853a851a850a8a94384a150a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram1106_run0 : Option (Grid 11) := box17503_3_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1106_run0_eq : (box17503_3_gram1104_right.bind (run row17503Orientation.signs 8 0x80944093905295a893a892a882a5a293a94395434381a251903182a0215093a853a851a850a8a94384a150a140a1a3814381a0818031)) = box17503_3_gram1106_run0 := by decide +kernel

private def box17503_3_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1106_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a892a882a5a293a94395434381a251903182a0215093a853a851a850a8))).map Grid.toRows)
private def box17503_3_gram1106_run8 : Option (Grid 11) := box17503_3_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1106_run8_eq : (box17503_3_gram1106_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a892a882a5a293a94395434381a251903182a0215093a853a851a850a8)) = box17503_3_gram1106_run8 := by decide +kernel

private def box17503_3_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1106_run8.bind (run row17503Orientation.signs 8 0x80944093905295a893a892a882a5a293a94395434381))).map Grid.toRows)
private def box17503_3_gram1106_run16 : Option (Grid 11) := box17503_3_gram1106_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1106_run16_eq : (box17503_3_gram1106_run8.bind (run row17503Orientation.signs 8 0x80944093905295a893a892a882a5a293a94395434381)) = box17503_3_gram1106_run16 := by decide +kernel

private def box17503_3_gram1106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1106_run16.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_3_gram1106_run24 : Option (Grid 11) := box17503_3_gram1106_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1106_run24_eq : (box17503_3_gram1106_run16.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_3_gram1106_run24 := by decide +kernel

private theorem box17503_3_gram1106_run : box17503_3_gram1104_right.bind (run row17503Orientation.signs 27 0x80944093905295a893a892a882a5a293a94395434381a251903182a0215093a853a851a850a8a94384a150a140a1a3814381a0818031) = box17503_3_gram1106_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80944093905295a893a892a882a5a293a94395434381a251903182a0215093a853a851a850a8a94384a150a140a1a3814381a0818031 box17503_3_gram1106_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905295a893a892a882a5a293a94395434381a251903182a0215093a853a851a850a8 box17503_3_gram1106_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905295a893a892a882a5a293a94395434381 box17503_3_gram1106_run16_eq (box17503_3_gram1106_run24_eq)))

def box17503_3_gram1106 : Tree 11 := .close 27 0x80944093905295a893a892a882a5a293a94395434381a251903182a0215093a853a851a850a8a94384a150a140a1a3814381a0818031
private theorem box17503_3_gram1106_checked : box17503_3_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1104_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1106_run (by decide +kernel)

def box17503_3_gram1104 : Tree 11 := .split 4 0xa25151a454a151a8 1 8 (158596804176731) box17503_3_gram1105 box17503_3_gram1106
private theorem box17503_3_gram1104_checked : box17503_3_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1103_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1104_run box17503_3_gram1104_left_eq box17503_3_gram1104_right_eq box17503_3_gram1105_checked box17503_3_gram1106_checked

private def box17503_3_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1103_right.bind (run row17503Orientation.signs 8 0xa25193a851a4a94354a193a851a4a94151a891a49183a9419031))).map Grid.toRows)
private def box17503_3_gram1107_run0 : Option (Grid 11) := box17503_3_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1107_run0_eq : (box17503_3_gram1103_right.bind (run row17503Orientation.signs 8 0xa25193a851a4a94354a193a851a4a94151a891a49183a9419031)) = box17503_3_gram1107_run0 := by decide +kernel

private def box17503_3_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1107_run0.bind (run row17503Orientation.signs 5 0xa25193a851a4a94354a1))).map Grid.toRows)
private def box17503_3_gram1107_run8 : Option (Grid 11) := box17503_3_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1107_run8_eq : (box17503_3_gram1107_run0.bind (run row17503Orientation.signs 5 0xa25193a851a4a94354a1)) = box17503_3_gram1107_run8 := by decide +kernel

private theorem box17503_3_gram1107_run : box17503_3_gram1103_right.bind (run row17503Orientation.signs 13 0xa25193a851a4a94354a193a851a4a94151a891a49183a9419031) = box17503_3_gram1107_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25193a851a4a94354a193a851a4a94151a891a49183a9419031 box17503_3_gram1107_run0_eq (box17503_3_gram1107_run8_eq)

private def box17503_3_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1107_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1107_left : Option (Grid 11) := box17503_3_gram1107_leftRows.map Grid.ofRows
private theorem box17503_3_gram1107_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1107_run8 0 0 1 8 (158596804176731) false = box17503_3_gram1107_left := by decide +kernel

private def box17503_3_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1107_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1107_right : Option (Grid 11) := box17503_3_gram1107_rightRows.map Grid.ofRows
private theorem box17503_3_gram1107_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1107_run8 0 0 1 8 (158596804176731) true = box17503_3_gram1107_right := by decide +kernel

private def box17503_3_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1107_left.bind (run row17503Orientation.signs 8 0x93213240213032a9429882a5a2859285a2939183954354a143814081425182a093a853a891a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_3_gram1108_run0 : Option (Grid 11) := box17503_3_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1108_run0_eq : (box17503_3_gram1107_left.bind (run row17503Orientation.signs 8 0x93213240213032a9429882a5a2859285a2939183954354a143814081425182a093a853a891a8a94384a1a3814381a0818031)) = box17503_3_gram1108_run0 := by decide +kernel

private def box17503_3_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1108_run0.bind (run row17503Orientation.signs 8 0x93213240213032a9429882a5a2859285a2939183954354a143814081425182a093a8))).map Grid.toRows)
private def box17503_3_gram1108_run8 : Option (Grid 11) := box17503_3_gram1108_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1108_run8_eq : (box17503_3_gram1108_run0.bind (run row17503Orientation.signs 8 0x93213240213032a9429882a5a2859285a2939183954354a143814081425182a093a8)) = box17503_3_gram1108_run8 := by decide +kernel

private def box17503_3_gram1108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1108_run8.bind (run row17503Orientation.signs 8 0x93213240213032a9429882a5a2859285a293))).map Grid.toRows)
private def box17503_3_gram1108_run16 : Option (Grid 11) := box17503_3_gram1108_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1108_run16_eq : (box17503_3_gram1108_run8.bind (run row17503Orientation.signs 8 0x93213240213032a9429882a5a2859285a293)) = box17503_3_gram1108_run16 := by decide +kernel

private def box17503_3_gram1108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1108_run16.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_3_gram1108_run24 : Option (Grid 11) := box17503_3_gram1108_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1108_run24_eq : (box17503_3_gram1108_run16.bind (run row17503Orientation.signs 1 0x9321)) = box17503_3_gram1108_run24 := by decide +kernel

private theorem box17503_3_gram1108_run : box17503_3_gram1107_left.bind (run row17503Orientation.signs 25 0x93213240213032a9429882a5a2859285a2939183954354a143814081425182a093a853a891a8a94384a1a3814381a0818031) = box17503_3_gram1108_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93213240213032a9429882a5a2859285a2939183954354a143814081425182a093a853a891a8a94384a1a3814381a0818031 box17503_3_gram1108_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93213240213032a9429882a5a2859285a2939183954354a143814081425182a093a8 box17503_3_gram1108_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93213240213032a9429882a5a2859285a293 box17503_3_gram1108_run16_eq (box17503_3_gram1108_run24_eq)))

def box17503_3_gram1108 : Tree 11 := .close 25 0x93213240213032a9429882a5a2859285a2939183954354a143814081425182a093a853a891a8a94384a1a3814381a0818031
private theorem box17503_3_gram1108_checked : box17503_3_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1107_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1108_run (by decide +kernel)

private def box17503_3_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1107_right.bind (run row17503Orientation.signs 8 0x9052504295a892a8429882a5a2859285a293954354a1425182a093a853a851a890a850a8a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1109_run0 : Option (Grid 11) := box17503_3_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1109_run0_eq : (box17503_3_gram1107_right.bind (run row17503Orientation.signs 8 0x9052504295a892a8429882a5a2859285a293954354a1425182a093a853a851a890a850a8a94384a140a1a3814381a08150818031)) = box17503_3_gram1109_run0 := by decide +kernel

private def box17503_3_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1109_run0.bind (run row17503Orientation.signs 8 0x9052504295a892a8429882a5a2859285a293954354a1425182a093a853a851a890a850a8))).map Grid.toRows)
private def box17503_3_gram1109_run8 : Option (Grid 11) := box17503_3_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1109_run8_eq : (box17503_3_gram1109_run0.bind (run row17503Orientation.signs 8 0x9052504295a892a8429882a5a2859285a293954354a1425182a093a853a851a890a850a8)) = box17503_3_gram1109_run8 := by decide +kernel

private def box17503_3_gram1109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1109_run8.bind (run row17503Orientation.signs 8 0x9052504295a892a8429882a5a2859285a2939543))).map Grid.toRows)
private def box17503_3_gram1109_run16 : Option (Grid 11) := box17503_3_gram1109_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1109_run16_eq : (box17503_3_gram1109_run8.bind (run row17503Orientation.signs 8 0x9052504295a892a8429882a5a2859285a2939543)) = box17503_3_gram1109_run16 := by decide +kernel

private def box17503_3_gram1109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1109_run16.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_3_gram1109_run24 : Option (Grid 11) := box17503_3_gram1109_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1109_run24_eq : (box17503_3_gram1109_run16.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_3_gram1109_run24 := by decide +kernel

private theorem box17503_3_gram1109_run : box17503_3_gram1107_right.bind (run row17503Orientation.signs 26 0x9052504295a892a8429882a5a2859285a293954354a1425182a093a853a851a890a850a8a94384a140a1a3814381a08150818031) = box17503_3_gram1109_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9052504295a892a8429882a5a2859285a293954354a1425182a093a853a851a890a850a8a94384a140a1a3814381a08150818031 box17503_3_gram1109_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9052504295a892a8429882a5a2859285a293954354a1425182a093a853a851a890a850a8 box17503_3_gram1109_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504295a892a8429882a5a2859285a2939543 box17503_3_gram1109_run16_eq (box17503_3_gram1109_run24_eq)))

def box17503_3_gram1109 : Tree 11 := .close 26 0x9052504295a892a8429882a5a2859285a293954354a1425182a093a853a851a890a850a8a94384a140a1a3814381a08150818031
private theorem box17503_3_gram1109_checked : box17503_3_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1107_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1109_run (by decide +kernel)

def box17503_3_gram1107 : Tree 11 := .split 13 0xa25193a851a4a94354a193a851a4a94151a891a49183a9419031 1 8 (158596804176731) box17503_3_gram1108 box17503_3_gram1109
private theorem box17503_3_gram1107_checked : box17503_3_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1103_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1107_run box17503_3_gram1107_left_eq box17503_3_gram1107_right_eq box17503_3_gram1108_checked box17503_3_gram1109_checked

def box17503_3_gram1103 : Tree 11 := .split 10 0x93a891834381a94193a884a591a454a1a371a941 8 10 (-28707957821540) box17503_3_gram1104 box17503_3_gram1107
private theorem box17503_3_gram1103_checked : box17503_3_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1102_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1103_run box17503_3_gram1103_left_eq box17503_3_gram1103_right_eq box17503_3_gram1104_checked box17503_3_gram1107_checked

private def box17503_3_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1102_right.bind (run row17503Orientation.signs 8 0x51a487a3a943a34193a8a9434381a941a31093a884a591a4918354a140a19381a941a341a041a031))).map Grid.toRows)
private def box17503_3_gram1110_run0 : Option (Grid 11) := box17503_3_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1110_run0_eq : (box17503_3_gram1102_right.bind (run row17503Orientation.signs 8 0x51a487a3a943a34193a8a9434381a941a31093a884a591a4918354a140a19381a941a341a041a031)) = box17503_3_gram1110_run0 := by decide +kernel

private def box17503_3_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1110_run0.bind (run row17503Orientation.signs 8 0x51a487a3a943a34193a8a9434381a941a31093a884a591a4))).map Grid.toRows)
private def box17503_3_gram1110_run8 : Option (Grid 11) := box17503_3_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1110_run8_eq : (box17503_3_gram1110_run0.bind (run row17503Orientation.signs 8 0x51a487a3a943a34193a8a9434381a941a31093a884a591a4)) = box17503_3_gram1110_run8 := by decide +kernel

private def box17503_3_gram1110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1110_run8.bind (run row17503Orientation.signs 4 0x51a487a3a943a341))).map Grid.toRows)
private def box17503_3_gram1110_run16 : Option (Grid 11) := box17503_3_gram1110_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1110_run16_eq : (box17503_3_gram1110_run8.bind (run row17503Orientation.signs 4 0x51a487a3a943a341)) = box17503_3_gram1110_run16 := by decide +kernel

private theorem box17503_3_gram1110_run : box17503_3_gram1102_right.bind (run row17503Orientation.signs 20 0x51a487a3a943a34193a8a9434381a941a31093a884a591a4918354a140a19381a941a341a041a031) = box17503_3_gram1110_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x51a487a3a943a34193a8a9434381a941a31093a884a591a4918354a140a19381a941a341a041a031 box17503_3_gram1110_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x51a487a3a943a34193a8a9434381a941a31093a884a591a4 box17503_3_gram1110_run8_eq (box17503_3_gram1110_run16_eq))

private def box17503_3_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1110_run16 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1110_left : Option (Grid 11) := box17503_3_gram1110_leftRows.map Grid.ofRows
private theorem box17503_3_gram1110_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1110_run16 0 0 8 10 (-28707957821540) false = box17503_3_gram1110_left := by decide +kernel

private def box17503_3_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1110_run16 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1110_right : Option (Grid 11) := box17503_3_gram1110_rightRows.map Grid.ofRows
private theorem box17503_3_gram1110_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1110_run16 0 0 8 10 (-28707957821540) true = box17503_3_gram1110_right := by decide +kernel

private def box17503_3_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1110_left.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a892a3a2939543504354a1a25193a853a891a451a4a94354a1a37151a8718387a1))).map Grid.toRows)
private def box17503_3_gram1111_run0 : Option (Grid 11) := box17503_3_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1111_run0_eq : (box17503_3_gram1110_left.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a892a3a2939543504354a1a25193a853a891a451a4a94354a1a37151a8718387a1)) = box17503_3_gram1111_run0 := by decide +kernel

private def box17503_3_gram1111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1111_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a892a3a2939543504354a1a25193a853a8))).map Grid.toRows)
private def box17503_3_gram1111_run8 : Option (Grid 11) := box17503_3_gram1111_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1111_run8_eq : (box17503_3_gram1111_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a892a3a2939543504354a1a25193a853a8)) = box17503_3_gram1111_run8 := by decide +kernel

private def box17503_3_gram1111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1111_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a8))).map Grid.toRows)
private def box17503_3_gram1111_run16 : Option (Grid 11) := box17503_3_gram1111_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1111_run16_eq : (box17503_3_gram1111_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a8)) = box17503_3_gram1111_run16 := by decide +kernel

private def box17503_3_gram1111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1111_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a941))).map Grid.toRows)
private def box17503_3_gram1111_run24 : Option (Grid 11) := box17503_3_gram1111_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1111_run24_eq : (box17503_3_gram1111_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a941)) = box17503_3_gram1111_run24 := by decide +kernel

private def box17503_3_gram1111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1111_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150))).map Grid.toRows)
private def box17503_3_gram1111_run32 : Option (Grid 11) := box17503_3_gram1111_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1111_run32_eq : (box17503_3_gram1111_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a5a28551a4a293a391a94182a02150)) = box17503_3_gram1111_run32 := by decide +kernel

private def box17503_3_gram1111_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1111_run32.bind (run row17503Orientation.signs 3 0x321032a882a5))).map Grid.toRows)
private def box17503_3_gram1111_run40 : Option (Grid 11) := box17503_3_gram1111_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1111_run40_eq : (box17503_3_gram1111_run32.bind (run row17503Orientation.signs 3 0x321032a882a5)) = box17503_3_gram1111_run40 := by decide +kernel

private theorem box17503_3_gram1111_run : box17503_3_gram1110_left.bind (run row17503Orientation.signs 43 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a892a3a2939543504354a1a25193a853a891a451a4a94354a1a37151a8718387a1) = box17503_3_gram1111_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a892a3a2939543504354a1a25193a853a891a451a4a94354a1a37151a8718387a1 box17503_3_gram1111_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a892a3a2939543504354a1a25193a853a8 box17503_3_gram1111_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a8 box17503_3_gram1111_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a941 box17503_3_gram1111_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a882a521a5a28551a4a293a391a94182a02150 box17503_3_gram1111_run32_eq (box17503_3_gram1111_run40_eq)))))

def box17503_3_gram1111 : Tree 11 := .close 43 0x321032a882a521a5a28551a4a293a391a94182a02150913093a8a098509891a4a2939052a9419031913092859052903182a095a850a892a3a2939543504354a1a25193a853a891a451a4a94354a1a37151a8718387a1
private theorem box17503_3_gram1111_checked : box17503_3_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1110_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1111_run (by decide +kernel)

private def box17503_3_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1110_right.bind (run row17503Orientation.signs 8 0xa25184a551a454a1903193a853a851a8))).map Grid.toRows)
private def box17503_3_gram1112_run0 : Option (Grid 11) := box17503_3_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1112_run0_eq : (box17503_3_gram1110_right.bind (run row17503Orientation.signs 8 0xa25184a551a454a1903193a853a851a8)) = box17503_3_gram1112_run0 := by decide +kernel

private theorem box17503_3_gram1112_run : box17503_3_gram1110_right.bind (run row17503Orientation.signs 8 0xa25184a551a454a1903193a853a851a8) = box17503_3_gram1112_run0 :=
  box17503_3_gram1112_run0_eq

private def box17503_3_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1112_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1112_left : Option (Grid 11) := box17503_3_gram1112_leftRows.map Grid.ofRows
private theorem box17503_3_gram1112_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1112_run0 0 0 1 8 (158596804176731) false = box17503_3_gram1112_left := by decide +kernel

private def box17503_3_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1112_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1112_right : Option (Grid 11) := box17503_3_gram1112_rightRows.map Grid.ofRows
private theorem box17503_3_gram1112_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1112_run0 0 0 1 8 (158596804176731) true = box17503_3_gram1112_right := by decide +kernel

private def box17503_3_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1112_left.bind (run row17503Orientation.signs 8 0x809440939052408195a893a850a895a392a3a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1113_run0 : Option (Grid 11) := box17503_3_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1113_run0_eq : (box17503_3_gram1112_left.bind (run row17503Orientation.signs 8 0x809440939052408195a893a850a895a392a3a94384a1a3814381a08150818031)) = box17503_3_gram1113_run0 := by decide +kernel

private def box17503_3_gram1113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1113_run0.bind (run row17503Orientation.signs 8 0x809440939052408195a893a850a895a3))).map Grid.toRows)
private def box17503_3_gram1113_run8 : Option (Grid 11) := box17503_3_gram1113_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1113_run8_eq : (box17503_3_gram1113_run0.bind (run row17503Orientation.signs 8 0x809440939052408195a893a850a895a3)) = box17503_3_gram1113_run8 := by decide +kernel

private theorem box17503_3_gram1113_run : box17503_3_gram1112_left.bind (run row17503Orientation.signs 16 0x809440939052408195a893a850a895a392a3a94384a1a3814381a08150818031) = box17503_3_gram1113_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809440939052408195a893a850a895a392a3a94384a1a3814381a08150818031 box17503_3_gram1113_run0_eq (box17503_3_gram1113_run8_eq)

def box17503_3_gram1113 : Tree 11 := .close 16 0x809440939052408195a893a850a895a392a3a94384a1a3814381a08150818031
private theorem box17503_3_gram1113_checked : box17503_3_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1112_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1113_run (by decide +kernel)

private def box17503_3_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1112_right.bind (run row17503Orientation.signs 8 0x9052504254a140a1425195a851a890a850a842a595a392a3a293a083a943a3814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1114_run0 : Option (Grid 11) := box17503_3_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1114_run0_eq : (box17503_3_gram1112_right.bind (run row17503Orientation.signs 8 0x9052504254a140a1425195a851a890a850a842a595a392a3a293a083a943a3814381a08150818031)) = box17503_3_gram1114_run0 := by decide +kernel

private def box17503_3_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1114_run0.bind (run row17503Orientation.signs 8 0x9052504254a140a1425195a851a890a850a842a595a392a3))).map Grid.toRows)
private def box17503_3_gram1114_run8 : Option (Grid 11) := box17503_3_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1114_run8_eq : (box17503_3_gram1114_run0.bind (run row17503Orientation.signs 8 0x9052504254a140a1425195a851a890a850a842a595a392a3)) = box17503_3_gram1114_run8 := by decide +kernel

private def box17503_3_gram1114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1114_run8.bind (run row17503Orientation.signs 4 0x9052504254a140a1))).map Grid.toRows)
private def box17503_3_gram1114_run16 : Option (Grid 11) := box17503_3_gram1114_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1114_run16_eq : (box17503_3_gram1114_run8.bind (run row17503Orientation.signs 4 0x9052504254a140a1)) = box17503_3_gram1114_run16 := by decide +kernel

private theorem box17503_3_gram1114_run : box17503_3_gram1112_right.bind (run row17503Orientation.signs 20 0x9052504254a140a1425195a851a890a850a842a595a392a3a293a083a943a3814381a08150818031) = box17503_3_gram1114_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9052504254a140a1425195a851a890a850a842a595a392a3a293a083a943a3814381a08150818031 box17503_3_gram1114_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9052504254a140a1425195a851a890a850a842a595a392a3 box17503_3_gram1114_run8_eq (box17503_3_gram1114_run16_eq))

def box17503_3_gram1114 : Tree 11 := .close 20 0x9052504254a140a1425195a851a890a850a842a595a392a3a293a083a943a3814381a08150818031
private theorem box17503_3_gram1114_checked : box17503_3_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1112_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1114_run (by decide +kernel)

def box17503_3_gram1112 : Tree 11 := .split 8 0xa25184a551a454a1903193a853a851a8 1 8 (158596804176731) box17503_3_gram1113 box17503_3_gram1114
private theorem box17503_3_gram1112_checked : box17503_3_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1110_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1112_run box17503_3_gram1112_left_eq box17503_3_gram1112_right_eq box17503_3_gram1113_checked box17503_3_gram1114_checked

def box17503_3_gram1110 : Tree 11 := .split 20 0x51a487a3a943a34193a8a9434381a941a31093a884a591a4918354a140a19381a941a341a041a031 8 10 (-28707957821540) box17503_3_gram1111 box17503_3_gram1112
private theorem box17503_3_gram1110_checked : box17503_3_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1102_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1110_run box17503_3_gram1110_left_eq box17503_3_gram1110_right_eq box17503_3_gram1111_checked box17503_3_gram1112_checked

def box17503_3_gram1102 : Tree 11 := .split 22 0x91a4918393814381a94184a591a451a4918354a19381a94191a451a454a1a94151a49183938151a891838031 1 10 (183073406781041) box17503_3_gram1103 box17503_3_gram1110
private theorem box17503_3_gram1102_checked : box17503_3_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1101_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1102_run box17503_3_gram1102_left_eq box17503_3_gram1102_right_eq box17503_3_gram1103_checked box17503_3_gram1110_checked

private def box17503_3_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1101_right.bind (run row17503Orientation.signs 5 0x51a49381519891838031))).map Grid.toRows)
private def box17503_3_gram1115_run0 : Option (Grid 11) := box17503_3_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1115_run0_eq : (box17503_3_gram1101_right.bind (run row17503Orientation.signs 5 0x51a49381519891838031)) = box17503_3_gram1115_run0 := by decide +kernel

private theorem box17503_3_gram1115_run : box17503_3_gram1101_right.bind (run row17503Orientation.signs 5 0x51a49381519891838031) = box17503_3_gram1115_run0 :=
  box17503_3_gram1115_run0_eq

private def box17503_3_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1115_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram1115_left : Option (Grid 11) := box17503_3_gram1115_leftRows.map Grid.ofRows
private theorem box17503_3_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1115_run0 0 0 1 10 (183073406781041) false = box17503_3_gram1115_left := by decide +kernel

private def box17503_3_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1115_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram1115_right : Option (Grid 11) := box17503_3_gram1115_rightRows.map Grid.ofRows
private theorem box17503_3_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1115_run0 0 0 1 10 (183073406781041) true = box17503_3_gram1115_right := by decide +kernel

private def box17503_3_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1115_left.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a4a94191a4918393a8a94191a451a4918354a1508193a851a454a1a94151a891a451a4918354a1a371a941a031))).map Grid.toRows)
private def box17503_3_gram1116_run0 : Option (Grid 11) := box17503_3_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1116_run0_eq : (box17503_3_gram1115_left.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a4a94191a4918393a8a94191a451a4918354a1508193a851a454a1a94151a891a451a4918354a1a371a941a031)) = box17503_3_gram1116_run0 := by decide +kernel

private def box17503_3_gram1116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1116_run0.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a4a94191a4918393a8a94191a451a4918354a1508193a851a454a1a941))).map Grid.toRows)
private def box17503_3_gram1116_run8 : Option (Grid 11) := box17503_3_gram1116_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1116_run8_eq : (box17503_3_gram1116_run0.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a4a94191a4918393a8a94191a451a4918354a1508193a851a454a1a941)) = box17503_3_gram1116_run8 := by decide +kernel

private def box17503_3_gram1116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1116_run8.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a4a94191a4918393a8a94191a4))).map Grid.toRows)
private def box17503_3_gram1116_run16 : Option (Grid 11) := box17503_3_gram1116_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1116_run16_eq : (box17503_3_gram1116_run8.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a4a94191a4918393a8a94191a4)) = box17503_3_gram1116_run16 := by decide +kernel

private def box17503_3_gram1116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1116_run16.bind (run row17503Orientation.signs 3 0x91a49183a941))).map Grid.toRows)
private def box17503_3_gram1116_run24 : Option (Grid 11) := box17503_3_gram1116_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1116_run24_eq : (box17503_3_gram1116_run16.bind (run row17503Orientation.signs 3 0x91a49183a941)) = box17503_3_gram1116_run24 := by decide +kernel

private theorem box17503_3_gram1116_run : box17503_3_gram1115_left.bind (run row17503Orientation.signs 27 0x91a49183a94193a891a4a94191a4918393a8a94191a451a4918354a1508193a851a454a1a94151a891a451a4918354a1a371a941a031) = box17503_3_gram1116_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x91a49183a94193a891a4a94191a4918393a8a94191a451a4918354a1508193a851a454a1a94151a891a451a4918354a1a371a941a031 box17503_3_gram1116_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x91a49183a94193a891a4a94191a4918393a8a94191a451a4918354a1508193a851a454a1a941 box17503_3_gram1116_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x91a49183a94193a891a4a94191a4918393a8a94191a4 box17503_3_gram1116_run16_eq (box17503_3_gram1116_run24_eq)))

private def box17503_3_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1116_run24 0 0 8 10 (-28707957821540) false).map Grid.toRows)
private def box17503_3_gram1116_left : Option (Grid 11) := box17503_3_gram1116_leftRows.map Grid.ofRows
private theorem box17503_3_gram1116_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1116_run24 0 0 8 10 (-28707957821540) false = box17503_3_gram1116_left := by decide +kernel

private def box17503_3_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1116_run24 0 0 8 10 (-28707957821540) true).map Grid.toRows)
private def box17503_3_gram1116_right : Option (Grid 11) := box17503_3_gram1116_rightRows.map Grid.ofRows
private theorem box17503_3_gram1116_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1116_run24 0 0 8 10 (-28707957821540) true = box17503_3_gram1116_right := by decide +kernel

private def box17503_3_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1116_left.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a891a451a492a354a1a251a94195412150a31093a891a851a850a891a4a081a941))).map Grid.toRows)
private def box17503_3_gram1117_run0 : Option (Grid 11) := box17503_3_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1117_run0_eq : (box17503_3_gram1116_left.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a891a451a492a354a1a251a94195412150a31093a891a851a850a891a4a081a941)) = box17503_3_gram1117_run0 := by decide +kernel

private def box17503_3_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1117_run0.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a891a451a492a354a1a251a94195412150))).map Grid.toRows)
private def box17503_3_gram1117_run8 : Option (Grid 11) := box17503_3_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1117_run8_eq : (box17503_3_gram1117_run0.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a891a451a492a354a1a251a94195412150)) = box17503_3_gram1117_run8 := by decide +kernel

private def box17503_3_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1117_run8.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a8))).map Grid.toRows)
private def box17503_3_gram1117_run16 : Option (Grid 11) := box17503_3_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1117_run16_eq : (box17503_3_gram1117_run8.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a8)) = box17503_3_gram1117_run16 := by decide +kernel

private def box17503_3_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1117_run16.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a8))).map Grid.toRows)
private def box17503_3_gram1117_run24 : Option (Grid 11) := box17503_3_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1117_run24_eq : (box17503_3_gram1117_run16.bind (run row17503Orientation.signs 8 0xa932a391a251a941329091302130321093a8)) = box17503_3_gram1117_run24 := by decide +kernel

private def box17503_3_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1117_run24.bind (run row17503Orientation.signs 1 0xa932))).map Grid.toRows)
private def box17503_3_gram1117_run32 : Option (Grid 11) := box17503_3_gram1117_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1117_run32_eq : (box17503_3_gram1117_run24.bind (run row17503Orientation.signs 1 0xa932)) = box17503_3_gram1117_run32 := by decide +kernel

private theorem box17503_3_gram1117_run : box17503_3_gram1116_left.bind (run row17503Orientation.signs 33 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a891a451a492a354a1a251a94195412150a31093a891a851a850a891a4a081a941) = box17503_3_gram1117_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a891a451a492a354a1a251a94195412150a31093a891a851a850a891a4a081a941 box17503_3_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a891a451a492a354a1a251a94195412150 box17503_3_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a8 box17503_3_gram1117_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa932a391a251a941329091302130321093a8 box17503_3_gram1117_run24_eq (box17503_3_gram1117_run32_eq))))

def box17503_3_gram1117 : Tree 11 := .close 33 0xa932a391a251a941329091302130321093a832a882959052a9419031215095a893a891a451a492a354a1a251a94195412150a31093a891a851a850a891a4a081a941
private theorem box17503_3_gram1117_checked : box17503_3_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1116_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1117_run (by decide +kernel)

private def box17503_3_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1116_right.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a94121509130905250819031503195a893a8928591a4a941954182a551a4918354a1a25193a853a851a8))).map Grid.toRows)
private def box17503_3_gram1118_run0 : Option (Grid 11) := box17503_3_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1118_run0_eq : (box17503_3_gram1116_right.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a94121509130905250819031503195a893a8928591a4a941954182a551a4918354a1a25193a853a851a8)) = box17503_3_gram1118_run0 := by decide +kernel

private def box17503_3_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1118_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a94121509130905250819031503195a893a8928591a4a9419541))).map Grid.toRows)
private def box17503_3_gram1118_run8 : Option (Grid 11) := box17503_3_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1118_run8_eq : (box17503_3_gram1118_run0.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a94121509130905250819031503195a893a8928591a4a9419541)) = box17503_3_gram1118_run8 := by decide +kernel

private def box17503_3_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1118_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412150913090525081))).map Grid.toRows)
private def box17503_3_gram1118_run16 : Option (Grid 11) := box17503_3_gram1118_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1118_run16_eq : (box17503_3_gram1118_run8.bind (run row17503Orientation.signs 8 0x321032a993a821a5a293a391a251a9412150913090525081)) = box17503_3_gram1118_run16 := by decide +kernel

private def box17503_3_gram1118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1118_run16.bind (run row17503Orientation.signs 4 0x321032a993a821a5))).map Grid.toRows)
private def box17503_3_gram1118_run24 : Option (Grid 11) := box17503_3_gram1118_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1118_run24_eq : (box17503_3_gram1118_run16.bind (run row17503Orientation.signs 4 0x321032a993a821a5)) = box17503_3_gram1118_run24 := by decide +kernel

private theorem box17503_3_gram1118_run : box17503_3_gram1116_right.bind (run row17503Orientation.signs 28 0x321032a993a821a5a293a391a251a94121509130905250819031503195a893a8928591a4a941954182a551a4918354a1a25193a853a851a8) = box17503_3_gram1118_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a993a821a5a293a391a251a94121509130905250819031503195a893a8928591a4a941954182a551a4918354a1a25193a853a851a8 box17503_3_gram1118_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a993a821a5a293a391a251a94121509130905250819031503195a893a8928591a4a9419541 box17503_3_gram1118_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a993a821a5a293a391a251a9412150913090525081 box17503_3_gram1118_run16_eq (box17503_3_gram1118_run24_eq)))

def box17503_3_gram1118 : Tree 11 := .close 28 0x321032a993a821a5a293a391a251a94121509130905250819031503195a893a8928591a4a941954182a551a4918354a1a25193a853a851a8
private theorem box17503_3_gram1118_checked : box17503_3_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1116_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1118_run (by decide +kernel)

def box17503_3_gram1116 : Tree 11 := .split 27 0x91a49183a94193a891a4a94191a4918393a8a94191a451a4918354a1508193a851a454a1a94151a891a451a4918354a1a371a941a031 8 10 (-28707957821540) box17503_3_gram1117 box17503_3_gram1118
private theorem box17503_3_gram1116_checked : box17503_3_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1115_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1116_run box17503_3_gram1116_left_eq box17503_3_gram1116_right_eq box17503_3_gram1117_checked box17503_3_gram1118_checked

private def box17503_3_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1115_right.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1))).map Grid.toRows)
private def box17503_3_gram1119_run0 : Option (Grid 11) := box17503_3_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1119_run0_eq : (box17503_3_gram1115_right.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1)) = box17503_3_gram1119_run0 := by decide +kernel

private theorem box17503_3_gram1119_run : box17503_3_gram1115_right.bind (run row17503Orientation.signs 6 0x108551a454a151a851a454a1) = box17503_3_gram1119_run0 :=
  box17503_3_gram1119_run0_eq

def box17503_3_gram1119 : Tree 11 := .close 6 0x108551a454a151a851a454a1
private theorem box17503_3_gram1119_checked : box17503_3_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1115_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1119_run (by decide +kernel)

def box17503_3_gram1115 : Tree 11 := .split 5 0x51a49381519891838031 1 10 (183073406781041) box17503_3_gram1116 box17503_3_gram1119
private theorem box17503_3_gram1115_checked : box17503_3_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1101_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1115_run box17503_3_gram1115_left_eq box17503_3_gram1115_right_eq box17503_3_gram1116_checked box17503_3_gram1119_checked

def box17503_3_gram1101 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram1102 box17503_3_gram1115
private theorem box17503_3_gram1101_checked : box17503_3_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1100_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1101_run box17503_3_gram1101_left_eq box17503_3_gram1101_right_eq box17503_3_gram1102_checked box17503_3_gram1115_checked

private def box17503_3_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1100_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8))).map Grid.toRows)
private def box17503_3_gram1120_run0 : Option (Grid 11) := box17503_3_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1120_run0_eq : (box17503_3_gram1100_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8)) = box17503_3_gram1120_run0 := by decide +kernel

private theorem box17503_3_gram1120_run : box17503_3_gram1100_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8) = box17503_3_gram1120_run0 :=
  box17503_3_gram1120_run0_eq

private def box17503_3_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1120_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram1120_left : Option (Grid 11) := box17503_3_gram1120_leftRows.map Grid.ofRows
private theorem box17503_3_gram1120_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1120_run0 0 0 1 8 (171043600849265) false = box17503_3_gram1120_left := by decide +kernel

private def box17503_3_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1120_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram1120_right : Option (Grid 11) := box17503_3_gram1120_rightRows.map Grid.ofRows
private theorem box17503_3_gram1120_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1120_run0 0 0 1 8 (171043600849265) true = box17503_3_gram1120_right := by decide +kernel

private def box17503_3_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1120_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031))).map Grid.toRows)
private def box17503_3_gram1121_run0 : Option (Grid 11) := box17503_3_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1121_run0_eq : (box17503_3_gram1120_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031)) = box17503_3_gram1121_run0 := by decide +kernel

private theorem box17503_3_gram1121_run : box17503_3_gram1120_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031) = box17503_3_gram1121_run0 :=
  box17503_3_gram1121_run0_eq

private def box17503_3_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1121_run0 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram1121_left : Option (Grid 11) := box17503_3_gram1121_leftRows.map Grid.ofRows
private theorem box17503_3_gram1121_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1121_run0 0 0 1 10 (183073406781041) false = box17503_3_gram1121_left := by decide +kernel

private def box17503_3_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1121_run0 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram1121_right : Option (Grid 11) := box17503_3_gram1121_rightRows.map Grid.ofRows
private theorem box17503_3_gram1121_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1121_run0 0 0 1 10 (183073406781041) true = box17503_3_gram1121_right := by decide +kernel

private def box17503_3_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1121_left.bind (run row17503Orientation.signs 5 0xa31084a1a081a9419031))).map Grid.toRows)
private def box17503_3_gram1122_run0 : Option (Grid 11) := box17503_3_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1122_run0_eq : (box17503_3_gram1121_left.bind (run row17503Orientation.signs 5 0xa31084a1a081a9419031)) = box17503_3_gram1122_run0 := by decide +kernel

private theorem box17503_3_gram1122_run : box17503_3_gram1121_left.bind (run row17503Orientation.signs 5 0xa31084a1a081a9419031) = box17503_3_gram1122_run0 :=
  box17503_3_gram1122_run0_eq

private def box17503_3_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1122_run0 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1122_left : Option (Grid 11) := box17503_3_gram1122_leftRows.map Grid.ofRows
private theorem box17503_3_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1122_run0 0 0 8 10 (-2980382994956) false = box17503_3_gram1122_left := by decide +kernel

private def box17503_3_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1122_run0 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1122_right : Option (Grid 11) := box17503_3_gram1122_rightRows.map Grid.ofRows
private theorem box17503_3_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1122_run0 0 0 8 10 (-2980382994956) true = box17503_3_gram1122_right := by decide +kernel

private def box17503_3_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1122_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285928582a0a285954354a182a0a28551a454a182a0a28582a0a25151a454a193a853a851a8))).map Grid.toRows)
private def box17503_3_gram1123_run0 : Option (Grid 11) := box17503_3_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1123_run0_eq : (box17503_3_gram1122_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285928582a0a285954354a182a0a28551a454a182a0a28582a0a25151a454a193a853a851a8)) = box17503_3_gram1123_run0 := by decide +kernel

private def box17503_3_gram1123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1123_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285928582a0a285954354a182a0a28551a454a182a0))).map Grid.toRows)
private def box17503_3_gram1123_run8 : Option (Grid 11) := box17503_3_gram1123_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1123_run8_eq : (box17503_3_gram1123_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285928582a0a285954354a182a0a28551a454a182a0)) = box17503_3_gram1123_run8 := by decide +kernel

private def box17503_3_gram1123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1123_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285928582a0))).map Grid.toRows)
private def box17503_3_gram1123_run16 : Option (Grid 11) := box17503_3_gram1123_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1123_run16_eq : (box17503_3_gram1123_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285928582a0)) = box17503_3_gram1123_run16 := by decide +kernel

private def box17503_3_gram1123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1123_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_3_gram1123_run24 : Option (Grid 11) := box17503_3_gram1123_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1123_run24_eq : (box17503_3_gram1123_run16.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_3_gram1123_run24 := by decide +kernel

private theorem box17503_3_gram1123_run : box17503_3_gram1122_left.bind (run row17503Orientation.signs 27 0xa28582a0a28582a0a28582a0a28582a0a285928582a0a285954354a182a0a28551a454a182a0a28582a0a25151a454a193a853a851a8) = box17503_3_gram1123_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a28582a0a28582a0a285928582a0a285954354a182a0a28551a454a182a0a28582a0a25151a454a193a853a851a8 box17503_3_gram1123_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a0a285928582a0a285954354a182a0a28551a454a182a0 box17503_3_gram1123_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a285928582a0 box17503_3_gram1123_run16_eq (box17503_3_gram1123_run24_eq)))

private def box17503_3_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1123_run24 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1123_left : Option (Grid 11) := box17503_3_gram1123_leftRows.map Grid.ofRows
private theorem box17503_3_gram1123_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1123_run24 0 0 1 8 (158596804176731) false = box17503_3_gram1123_left := by decide +kernel

private def box17503_3_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1123_run24 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1123_right : Option (Grid 11) := box17503_3_gram1123_rightRows.map Grid.ofRows
private theorem box17503_3_gram1123_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1123_run24 0 0 1 8 (158596804176731) true = box17503_3_gram1123_right := by decide +kernel

private def box17503_3_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1123_left.bind (run row17503Orientation.signs 8 0x905292a890a850a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1124_run0 : Option (Grid 11) := box17503_3_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1124_run0_eq : (box17503_3_gram1123_left.bind (run row17503Orientation.signs 8 0x905292a890a850a8a943a3814381a08150818031)) = box17503_3_gram1124_run0 := by decide +kernel

private def box17503_3_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1124_run0.bind (run row17503Orientation.signs 2 0x905292a8))).map Grid.toRows)
private def box17503_3_gram1124_run8 : Option (Grid 11) := box17503_3_gram1124_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1124_run8_eq : (box17503_3_gram1124_run0.bind (run row17503Orientation.signs 2 0x905292a8)) = box17503_3_gram1124_run8 := by decide +kernel

private theorem box17503_3_gram1124_run : box17503_3_gram1123_left.bind (run row17503Orientation.signs 10 0x905292a890a850a8a943a3814381a08150818031) = box17503_3_gram1124_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x905292a890a850a8a943a3814381a08150818031 box17503_3_gram1124_run0_eq (box17503_3_gram1124_run8_eq)

def box17503_3_gram1124 : Tree 11 := .close 10 0x905292a890a850a8a943a3814381a08150818031
private theorem box17503_3_gram1124_checked : box17503_3_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1123_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1124_run (by decide +kernel)

private def box17503_3_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1123_right.bind (run row17503Orientation.signs 8 0x905292a890a850a8a9439543a3814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1125_run0 : Option (Grid 11) := box17503_3_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1125_run0_eq : (box17503_3_gram1123_right.bind (run row17503Orientation.signs 8 0x905292a890a850a8a9439543a3814381a08150818031)) = box17503_3_gram1125_run0 := by decide +kernel

private def box17503_3_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1125_run0.bind (run row17503Orientation.signs 3 0x905292a890a8))).map Grid.toRows)
private def box17503_3_gram1125_run8 : Option (Grid 11) := box17503_3_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1125_run8_eq : (box17503_3_gram1125_run0.bind (run row17503Orientation.signs 3 0x905292a890a8)) = box17503_3_gram1125_run8 := by decide +kernel

private theorem box17503_3_gram1125_run : box17503_3_gram1123_right.bind (run row17503Orientation.signs 11 0x905292a890a850a8a9439543a3814381a08150818031) = box17503_3_gram1125_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x905292a890a850a8a9439543a3814381a08150818031 box17503_3_gram1125_run0_eq (box17503_3_gram1125_run8_eq)

def box17503_3_gram1125 : Tree 11 := .close 11 0x905292a890a850a8a9439543a3814381a08150818031
private theorem box17503_3_gram1125_checked : box17503_3_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1123_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1125_run (by decide +kernel)

def box17503_3_gram1123 : Tree 11 := .split 27 0xa28582a0a28582a0a28582a0a28582a0a285928582a0a285954354a182a0a28551a454a182a0a28582a0a25151a454a193a853a851a8 1 8 (158596804176731) box17503_3_gram1124 box17503_3_gram1125
private theorem box17503_3_gram1123_checked : box17503_3_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1122_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1123_run box17503_3_gram1123_left_eq box17503_3_gram1123_right_eq box17503_3_gram1124_checked box17503_3_gram1125_checked

private def box17503_3_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1122_right.bind (run row17503Orientation.signs 8 0x51a454a1a25151a4918354a193a851a4a94354a193a851a8a285a081a380))).map Grid.toRows)
private def box17503_3_gram1126_run0 : Option (Grid 11) := box17503_3_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1126_run0_eq : (box17503_3_gram1122_right.bind (run row17503Orientation.signs 8 0x51a454a1a25151a4918354a193a851a4a94354a193a851a8a285a081a380)) = box17503_3_gram1126_run0 := by decide +kernel

private def box17503_3_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1126_run0.bind (run row17503Orientation.signs 7 0x51a454a1a25151a4918354a193a8))).map Grid.toRows)
private def box17503_3_gram1126_run8 : Option (Grid 11) := box17503_3_gram1126_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1126_run8_eq : (box17503_3_gram1126_run0.bind (run row17503Orientation.signs 7 0x51a454a1a25151a4918354a193a8)) = box17503_3_gram1126_run8 := by decide +kernel

private theorem box17503_3_gram1126_run : box17503_3_gram1122_right.bind (run row17503Orientation.signs 15 0x51a454a1a25151a4918354a193a851a4a94354a193a851a8a285a081a380) = box17503_3_gram1126_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x51a454a1a25151a4918354a193a851a4a94354a193a851a8a285a081a380 box17503_3_gram1126_run0_eq (box17503_3_gram1126_run8_eq)

private def box17503_3_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1126_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1126_left : Option (Grid 11) := box17503_3_gram1126_leftRows.map Grid.ofRows
private theorem box17503_3_gram1126_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1126_run8 0 0 1 8 (158596804176731) false = box17503_3_gram1126_left := by decide +kernel

private def box17503_3_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1126_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1126_right : Option (Grid 11) := box17503_3_gram1126_rightRows.map Grid.ofRows
private theorem box17503_3_gram1126_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1126_run8 0 0 1 8 (158596804176731) true = box17503_3_gram1126_right := by decide +kernel

private def box17503_3_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1126_left.bind (run row17503Orientation.signs 8 0x809440939052958143814051923132a0213095a893a832a891a890a850a8a94384a1a981a3814381a0815081803182a0))).map Grid.toRows)
private def box17503_3_gram1127_run0 : Option (Grid 11) := box17503_3_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1127_run0_eq : (box17503_3_gram1126_left.bind (run row17503Orientation.signs 8 0x809440939052958143814051923132a0213095a893a832a891a890a850a8a94384a1a981a3814381a0815081803182a0)) = box17503_3_gram1127_run0 := by decide +kernel

private def box17503_3_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1127_run0.bind (run row17503Orientation.signs 8 0x809440939052958143814051923132a0213095a893a832a891a890a850a8a943))).map Grid.toRows)
private def box17503_3_gram1127_run8 : Option (Grid 11) := box17503_3_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1127_run8_eq : (box17503_3_gram1127_run0.bind (run row17503Orientation.signs 8 0x809440939052958143814051923132a0213095a893a832a891a890a850a8a943)) = box17503_3_gram1127_run8 := by decide +kernel

private def box17503_3_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1127_run8.bind (run row17503Orientation.signs 8 0x809440939052958143814051923132a0))).map Grid.toRows)
private def box17503_3_gram1127_run16 : Option (Grid 11) := box17503_3_gram1127_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1127_run16_eq : (box17503_3_gram1127_run8.bind (run row17503Orientation.signs 8 0x809440939052958143814051923132a0)) = box17503_3_gram1127_run16 := by decide +kernel

private theorem box17503_3_gram1127_run : box17503_3_gram1126_left.bind (run row17503Orientation.signs 24 0x809440939052958143814051923132a0213095a893a832a891a890a850a8a94384a1a981a3814381a0815081803182a0) = box17503_3_gram1127_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809440939052958143814051923132a0213095a893a832a891a890a850a8a94384a1a981a3814381a0815081803182a0 box17503_3_gram1127_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809440939052958143814051923132a0213095a893a832a891a890a850a8a943 box17503_3_gram1127_run8_eq (box17503_3_gram1127_run16_eq))

def box17503_3_gram1127 : Tree 11 := .close 24 0x809440939052958143814051923132a0213095a893a832a891a890a850a8a94384a1a981a3814381a0815081803182a0
private theorem box17503_3_gram1127_checked : box17503_3_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1126_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1127_run (by decide +kernel)

private def box17503_3_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1126_right.bind (run row17503Orientation.signs 8 0x905290a850a89285a943954353814381a0815081803182a0))).map Grid.toRows)
private def box17503_3_gram1128_run0 : Option (Grid 11) := box17503_3_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1128_run0_eq : (box17503_3_gram1126_right.bind (run row17503Orientation.signs 8 0x905290a850a89285a943954353814381a0815081803182a0)) = box17503_3_gram1128_run0 := by decide +kernel

private def box17503_3_gram1128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1128_run0.bind (run row17503Orientation.signs 4 0x905290a850a89285))).map Grid.toRows)
private def box17503_3_gram1128_run8 : Option (Grid 11) := box17503_3_gram1128_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1128_run8_eq : (box17503_3_gram1128_run0.bind (run row17503Orientation.signs 4 0x905290a850a89285)) = box17503_3_gram1128_run8 := by decide +kernel

private theorem box17503_3_gram1128_run : box17503_3_gram1126_right.bind (run row17503Orientation.signs 12 0x905290a850a89285a943954353814381a0815081803182a0) = box17503_3_gram1128_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x905290a850a89285a943954353814381a0815081803182a0 box17503_3_gram1128_run0_eq (box17503_3_gram1128_run8_eq)

def box17503_3_gram1128 : Tree 11 := .close 12 0x905290a850a89285a943954353814381a0815081803182a0
private theorem box17503_3_gram1128_checked : box17503_3_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1126_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1128_run (by decide +kernel)

def box17503_3_gram1126 : Tree 11 := .split 15 0x51a454a1a25151a4918354a193a851a4a94354a193a851a8a285a081a380 1 8 (158596804176731) box17503_3_gram1127 box17503_3_gram1128
private theorem box17503_3_gram1126_checked : box17503_3_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1122_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1126_run box17503_3_gram1126_left_eq box17503_3_gram1126_right_eq box17503_3_gram1127_checked box17503_3_gram1128_checked

def box17503_3_gram1122 : Tree 11 := .split 5 0xa31084a1a081a9419031 8 10 (-2980382994956) box17503_3_gram1123 box17503_3_gram1126
private theorem box17503_3_gram1122_checked : box17503_3_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1121_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1122_run box17503_3_gram1122_left_eq box17503_3_gram1122_right_eq box17503_3_gram1123_checked box17503_3_gram1126_checked

private def box17503_3_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1121_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a851a4a941a341a0419031))).map Grid.toRows)
private def box17503_3_gram1129_run0 : Option (Grid 11) := box17503_3_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1129_run0_eq : (box17503_3_gram1121_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a851a4a941a341a0419031)) = box17503_3_gram1129_run0 := by decide +kernel

private def box17503_3_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1129_run0.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_3_gram1129_run8 : Option (Grid 11) := box17503_3_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1129_run8_eq : (box17503_3_gram1129_run0.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_3_gram1129_run8 := by decide +kernel

private theorem box17503_3_gram1129_run : box17503_3_gram1121_right.bind (run row17503Orientation.signs 10 0x51a454a151a454a151a851a4a941a341a0419031) = box17503_3_gram1129_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a454a151a454a151a851a4a941a341a0419031 box17503_3_gram1129_run0_eq (box17503_3_gram1129_run8_eq)

private def box17503_3_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1129_run8 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1129_left : Option (Grid 11) := box17503_3_gram1129_leftRows.map Grid.ofRows
private theorem box17503_3_gram1129_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1129_run8 0 0 8 10 (-2980382994956) false = box17503_3_gram1129_left := by decide +kernel

private def box17503_3_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1129_run8 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1129_right : Option (Grid 11) := box17503_3_gram1129_rightRows.map Grid.ofRows
private theorem box17503_3_gram1129_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1129_run8 0 0 8 10 (-2980382994956) true = box17503_3_gram1129_right := by decide +kernel

private def box17503_3_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1129_left.bind (run row17503Orientation.signs 4 0x93a853a8a94393a8))).map Grid.toRows)
private def box17503_3_gram1130_run0 : Option (Grid 11) := box17503_3_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1130_run0_eq : (box17503_3_gram1129_left.bind (run row17503Orientation.signs 4 0x93a853a8a94393a8)) = box17503_3_gram1130_run0 := by decide +kernel

private theorem box17503_3_gram1130_run : box17503_3_gram1129_left.bind (run row17503Orientation.signs 4 0x93a853a8a94393a8) = box17503_3_gram1130_run0 :=
  box17503_3_gram1130_run0_eq

private def box17503_3_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1130_run0 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1130_left : Option (Grid 11) := box17503_3_gram1130_leftRows.map Grid.ofRows
private theorem box17503_3_gram1130_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1130_run0 0 0 1 8 (158596804176731) false = box17503_3_gram1130_left := by decide +kernel

private def box17503_3_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1130_run0 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1130_right : Option (Grid 11) := box17503_3_gram1130_rightRows.map Grid.ofRows
private theorem box17503_3_gram1130_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1130_run0 0 0 1 8 (158596804176731) true = box17503_3_gram1130_right := by decide +kernel

private def box17503_3_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1130_left.bind (run row17503Orientation.signs 8 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031))).map Grid.toRows)
private def box17503_3_gram1131_run0 : Option (Grid 11) := box17503_3_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1131_run0_eq : (box17503_3_gram1130_left.bind (run row17503Orientation.signs 8 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031)) = box17503_3_gram1131_run0 := by decide +kernel

private def box17503_3_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1131_run0.bind (run row17503Orientation.signs 8 0x905292312130321091a890a850a821a5))).map Grid.toRows)
private def box17503_3_gram1131_run8 : Option (Grid 11) := box17503_3_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1131_run8_eq : (box17503_3_gram1131_run0.bind (run row17503Orientation.signs 8 0x905292312130321091a890a850a821a5)) = box17503_3_gram1131_run8 := by decide +kernel

private theorem box17503_3_gram1131_run : box17503_3_gram1130_left.bind (run row17503Orientation.signs 16 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031) = box17503_3_gram1131_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031 box17503_3_gram1131_run0_eq (box17503_3_gram1131_run8_eq)

def box17503_3_gram1131 : Tree 11 := .close 16 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031
private theorem box17503_3_gram1131_checked : box17503_3_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1130_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1131_run (by decide +kernel)

private def box17503_3_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1130_right.bind (run row17503Orientation.signs 8 0xa932a2512130321093a851a821a5a293a943a3814381))).map Grid.toRows)
private def box17503_3_gram1132_run0 : Option (Grid 11) := box17503_3_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1132_run0_eq : (box17503_3_gram1130_right.bind (run row17503Orientation.signs 8 0xa932a2512130321093a851a821a5a293a943a3814381)) = box17503_3_gram1132_run0 := by decide +kernel

private def box17503_3_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1132_run0.bind (run row17503Orientation.signs 3 0xa932a2512130))).map Grid.toRows)
private def box17503_3_gram1132_run8 : Option (Grid 11) := box17503_3_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1132_run8_eq : (box17503_3_gram1132_run0.bind (run row17503Orientation.signs 3 0xa932a2512130)) = box17503_3_gram1132_run8 := by decide +kernel

private theorem box17503_3_gram1132_run : box17503_3_gram1130_right.bind (run row17503Orientation.signs 11 0xa932a2512130321093a851a821a5a293a943a3814381) = box17503_3_gram1132_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa932a2512130321093a851a821a5a293a943a3814381 box17503_3_gram1132_run0_eq (box17503_3_gram1132_run8_eq)

def box17503_3_gram1132 : Tree 11 := .close 11 0xa932a2512130321093a851a821a5a293a943a3814381
private theorem box17503_3_gram1132_checked : box17503_3_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1130_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1132_run (by decide +kernel)

def box17503_3_gram1130 : Tree 11 := .split 4 0x93a853a8a94393a8 1 8 (158596804176731) box17503_3_gram1131 box17503_3_gram1132
private theorem box17503_3_gram1130_checked : box17503_3_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1129_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1130_run box17503_3_gram1130_left_eq box17503_3_gram1130_right_eq box17503_3_gram1131_checked box17503_3_gram1132_checked

private def box17503_3_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1129_right.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251a0515341503182a051a4a94354a1a251a31095a893a853a851a842a5a285a081))).map Grid.toRows)
private def box17503_3_gram1133_run0 : Option (Grid 11) := box17503_3_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1133_run0_eq : (box17503_3_gram1129_right.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251a0515341503182a051a4a94354a1a251a31095a893a853a851a842a5a285a081)) = box17503_3_gram1133_run0 := by decide +kernel

private def box17503_3_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1133_run0.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251a0515341503182a051a4a94354a1a251))).map Grid.toRows)
private def box17503_3_gram1133_run8 : Option (Grid 11) := box17503_3_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1133_run8_eq : (box17503_3_gram1133_run0.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251a0515341503182a051a4a94354a1a251)) = box17503_3_gram1133_run8 := by decide +kernel

private def box17503_3_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1133_run8.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251))).map Grid.toRows)
private def box17503_3_gram1133_run16 : Option (Grid 11) := box17503_3_gram1133_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1133_run16_eq : (box17503_3_gram1133_run8.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251)) = box17503_3_gram1133_run16 := by decide +kernel

private def box17503_3_gram1133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1133_run16.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a0))).map Grid.toRows)
private def box17503_3_gram1133_run24 : Option (Grid 11) := box17503_3_gram1133_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1133_run24_eq : (box17503_3_gram1133_run16.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a0)) = box17503_3_gram1133_run24 := by decide +kernel

private def box17503_3_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1133_run24.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943))).map Grid.toRows)
private def box17503_3_gram1133_run32 : Option (Grid 11) := box17503_3_gram1133_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1133_run32_eq : (box17503_3_gram1133_run24.bind (run row17503Orientation.signs 8 0x409390524391435140519541913093a892a891a890a851a4a254a943)) = box17503_3_gram1133_run32 := by decide +kernel

private def box17503_3_gram1133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1133_run32.bind (run row17503Orientation.signs 6 0x409390524391435140519541))).map Grid.toRows)
private def box17503_3_gram1133_run40 : Option (Grid 11) := box17503_3_gram1133_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1133_run40_eq : (box17503_3_gram1133_run32.bind (run row17503Orientation.signs 6 0x409390524391435140519541)) = box17503_3_gram1133_run40 := by decide +kernel

private theorem box17503_3_gram1133_run : box17503_3_gram1129_right.bind (run row17503Orientation.signs 46 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251a0515341503182a051a4a94354a1a251a31095a893a853a851a842a5a285a081) = box17503_3_gram1133_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251a0515341503182a051a4a94354a1a251a31095a893a853a851a842a5a285a081 box17503_3_gram1133_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251a0515341503182a051a4a94354a1a251 box17503_3_gram1133_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251 box17503_3_gram1133_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a0 box17503_3_gram1133_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x409390524391435140519541913093a892a891a890a851a4a254a943 box17503_3_gram1133_run32_eq (box17503_3_gram1133_run40_eq)))))

def box17503_3_gram1133 : Tree 11 := .close 46 0x409390524391435140519541913093a892a891a890a851a4a254a943905254a150814251a051a341503182a092a8928551a4a254954354a143514251a0515341503182a051a4a94354a1a251a31095a893a853a851a842a5a285a081
private theorem box17503_3_gram1133_checked : box17503_3_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1129_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1133_run (by decide +kernel)

def box17503_3_gram1129 : Tree 11 := .split 10 0x51a454a151a454a151a851a4a941a341a0419031 8 10 (-2980382994956) box17503_3_gram1130 box17503_3_gram1133
private theorem box17503_3_gram1129_checked : box17503_3_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1121_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1129_run box17503_3_gram1129_left_eq box17503_3_gram1129_right_eq box17503_3_gram1130_checked box17503_3_gram1133_checked

def box17503_3_gram1121 : Tree 11 := .split 7 0x91a4a9419183938191a443818031 1 10 (183073406781041) box17503_3_gram1122 box17503_3_gram1129
private theorem box17503_3_gram1121_checked : box17503_3_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1120_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1121_run box17503_3_gram1121_left_eq box17503_3_gram1121_right_eq box17503_3_gram1122_checked box17503_3_gram1129_checked

private def box17503_3_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1120_right.bind (run row17503Orientation.signs 8 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a454a1a941a34191a451a44381a94184a591a4918354a1938151a89183a0838031))).map Grid.toRows)
private def box17503_3_gram1134_run0 : Option (Grid 11) := box17503_3_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1134_run0_eq : (box17503_3_gram1120_right.bind (run row17503Orientation.signs 8 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a454a1a941a34191a451a44381a94184a591a4918354a1938151a89183a0838031)) = box17503_3_gram1134_run0 := by decide +kernel

private def box17503_3_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1134_run0.bind (run row17503Orientation.signs 8 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a454a1a941a34191a451a44381a94184a5))).map Grid.toRows)
private def box17503_3_gram1134_run8 : Option (Grid 11) := box17503_3_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1134_run8_eq : (box17503_3_gram1134_run0.bind (run row17503Orientation.signs 8 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a454a1a941a34191a451a44381a94184a5)) = box17503_3_gram1134_run8 := by decide +kernel

private def box17503_3_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1134_run8.bind (run row17503Orientation.signs 8 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a4))).map Grid.toRows)
private def box17503_3_gram1134_run16 : Option (Grid 11) := box17503_3_gram1134_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1134_run16_eq : (box17503_3_gram1134_run8.bind (run row17503Orientation.signs 8 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a4)) = box17503_3_gram1134_run16 := by decide +kernel

private def box17503_3_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1134_run16.bind (run row17503Orientation.signs 7 0x93a891a4a94191a49183a94193a8))).map Grid.toRows)
private def box17503_3_gram1134_run24 : Option (Grid 11) := box17503_3_gram1134_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1134_run24_eq : (box17503_3_gram1134_run16.bind (run row17503Orientation.signs 7 0x93a891a4a94191a49183a94193a8)) = box17503_3_gram1134_run24 := by decide +kernel

private theorem box17503_3_gram1134_run : box17503_3_gram1120_right.bind (run row17503Orientation.signs 31 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a454a1a941a34191a451a44381a94184a591a4918354a1938151a89183a0838031) = box17503_3_gram1134_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a454a1a941a34191a451a44381a94184a591a4918354a1938151a89183a0838031 box17503_3_gram1134_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a454a1a941a34191a451a44381a94184a5 box17503_3_gram1134_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a4 box17503_3_gram1134_run16_eq (box17503_3_gram1134_run24_eq)))

private def box17503_3_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1134_run24 0 0 1 10 (183073406781041) false).map Grid.toRows)
private def box17503_3_gram1134_left : Option (Grid 11) := box17503_3_gram1134_leftRows.map Grid.ofRows
private theorem box17503_3_gram1134_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1134_run24 0 0 1 10 (183073406781041) false = box17503_3_gram1134_left := by decide +kernel

private def box17503_3_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1134_run24 0 0 1 10 (183073406781041) true).map Grid.toRows)
private def box17503_3_gram1134_right : Option (Grid 11) := box17503_3_gram1134_rightRows.map Grid.ofRows
private theorem box17503_3_gram1134_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1134_run24 0 0 1 10 (183073406781041) true = box17503_3_gram1134_right := by decide +kernel

private def box17503_3_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1134_left.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a882a591a451a4918354a15081a251a941503193a851a891a451a4918354a1a941))).map Grid.toRows)
private def box17503_3_gram1135_run0 : Option (Grid 11) := box17503_3_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run0_eq : (box17503_3_gram1134_left.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a882a591a451a4918354a15081a251a941503193a851a891a451a4918354a1a941)) = box17503_3_gram1135_run0 := by decide +kernel

private def box17503_3_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1135_run0.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a882a591a451a4918354a15081a251a941))).map Grid.toRows)
private def box17503_3_gram1135_run8 : Option (Grid 11) := box17503_3_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run8_eq : (box17503_3_gram1135_run0.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a882a591a451a4918354a15081a251a941)) = box17503_3_gram1135_run8 := by decide +kernel

private def box17503_3_gram1135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1135_run8.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a8))).map Grid.toRows)
private def box17503_3_gram1135_run16 : Option (Grid 11) := box17503_3_gram1135_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run16_eq : (box17503_3_gram1135_run8.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a8)) = box17503_3_gram1135_run16 := by decide +kernel

private def box17503_3_gram1135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1135_run16.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a1))).map Grid.toRows)
private def box17503_3_gram1135_run24 : Option (Grid 11) := box17503_3_gram1135_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run24_eq : (box17503_3_gram1135_run16.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a1)) = box17503_3_gram1135_run24 := by decide +kernel

private def box17503_3_gram1135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1135_run24.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031))).map Grid.toRows)
private def box17503_3_gram1135_run32 : Option (Grid 11) := box17503_3_gram1135_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run32_eq : (box17503_3_gram1135_run24.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031)) = box17503_3_gram1135_run32 := by decide +kernel

private def box17503_3_gram1135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1135_run32.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4))).map Grid.toRows)
private def box17503_3_gram1135_run40 : Option (Grid 11) := box17503_3_gram1135_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run40_eq : (box17503_3_gram1135_run32.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4)) = box17503_3_gram1135_run40 := by decide +kernel

private def box17503_3_gram1135_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1135_run40.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a31043103210))).map Grid.toRows)
private def box17503_3_gram1135_run48 : Option (Grid 11) := box17503_3_gram1135_run48Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run48_eq : (box17503_3_gram1135_run40.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a31043103210)) = box17503_3_gram1135_run48 := by decide +kernel

private def box17503_3_gram1135_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1135_run48.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251))).map Grid.toRows)
private def box17503_3_gram1135_run56 : Option (Grid 11) := box17503_3_gram1135_run56Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run56_eq : (box17503_3_gram1135_run48.bind (run row17503Orientation.signs 8 0x4210409821a551a480948493a2934093905250a140a14251)) = box17503_3_gram1135_run56 := by decide +kernel

private def box17503_3_gram1135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1135_run56.bind (run row17503Orientation.signs 4 0x4210409821a551a4))).map Grid.toRows)
private def box17503_3_gram1135_run64 : Option (Grid 11) := box17503_3_gram1135_run64Rows.map Grid.ofRows
private theorem box17503_3_gram1135_run64_eq : (box17503_3_gram1135_run56.bind (run row17503Orientation.signs 4 0x4210409821a551a4)) = box17503_3_gram1135_run64 := by decide +kernel

private theorem box17503_3_gram1135_run : box17503_3_gram1134_left.bind (run row17503Orientation.signs 68 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a882a591a451a4918354a15081a251a941503193a851a891a451a4918354a1a941) = box17503_3_gram1135_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a882a591a451a4918354a15081a251a941503193a851a891a451a4918354a1a941 box17503_3_gram1135_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a882a591a451a4918354a15081a251a941 box17503_3_gram1135_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a8 box17503_3_gram1135_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a1 box17503_3_gram1135_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031 box17503_3_gram1135_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4 box17503_3_gram1135_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a31043103210 box17503_3_gram1135_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x4210409821a551a480948493a2934093905250a140a14251 box17503_3_gram1135_run56_eq (box17503_3_gram1135_run64_eq))))))))

def box17503_3_gram1135 : Tree 11 := .close 68 0x4210409821a551a480948493a2934093905250a140a14251a9419541a04121509130a3104310321093a892a890a8a098409884a582a591a4905254a15081a2514051a94195415031215092a882a5928591a451a4918354a15081a251a941954190315031215093a882a591a451a4918354a15081a251a941503193a851a891a451a4918354a1a941
private theorem box17503_3_gram1135_checked : box17503_3_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1134_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1135_run (by decide +kernel)

private def box17503_3_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1134_right.bind (run row17503Orientation.signs 3 0x108551a454a1))).map Grid.toRows)
private def box17503_3_gram1136_run0 : Option (Grid 11) := box17503_3_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1136_run0_eq : (box17503_3_gram1134_right.bind (run row17503Orientation.signs 3 0x108551a454a1)) = box17503_3_gram1136_run0 := by decide +kernel

private theorem box17503_3_gram1136_run : box17503_3_gram1134_right.bind (run row17503Orientation.signs 3 0x108551a454a1) = box17503_3_gram1136_run0 :=
  box17503_3_gram1136_run0_eq

def box17503_3_gram1136 : Tree 11 := .close 3 0x108551a454a1
private theorem box17503_3_gram1136_checked : box17503_3_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1134_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1136_run (by decide +kernel)

def box17503_3_gram1134 : Tree 11 := .split 31 0x93a891a4a94191a49183a94193a891a451a4a941918354a193a891a451a454a1a941a34191a451a44381a94184a591a4918354a1938151a89183a0838031 1 10 (183073406781041) box17503_3_gram1135 box17503_3_gram1136
private theorem box17503_3_gram1134_checked : box17503_3_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1120_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1134_run box17503_3_gram1134_left_eq box17503_3_gram1134_right_eq box17503_3_gram1135_checked box17503_3_gram1136_checked

def box17503_3_gram1120 : Tree 11 := .split 7 0x84a554a151a454a151a453a851a8 1 8 (171043600849265) box17503_3_gram1121 box17503_3_gram1134
private theorem box17503_3_gram1120_checked : box17503_3_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1100_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1120_run box17503_3_gram1120_left_eq box17503_3_gram1120_right_eq box17503_3_gram1121_checked box17503_3_gram1134_checked

def box17503_3_gram1100 : Tree 11 := .split 1 0xa041 8 10 (-15844170408248) box17503_3_gram1101 box17503_3_gram1120
theorem box17503_3_gram1100_checked : box17503_3_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1046_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1100_run box17503_3_gram1100_left_eq box17503_3_gram1100_right_eq box17503_3_gram1101_checked box17503_3_gram1120_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
