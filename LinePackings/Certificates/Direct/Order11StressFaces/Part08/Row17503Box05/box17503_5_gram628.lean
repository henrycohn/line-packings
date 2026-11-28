module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram578_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_5_gram628_run0 : Option (Grid 11) := box17503_5_gram628_run0Rows.map Grid.ofRows
private theorem box17503_5_gram628_run0_eq : (box17503_5_gram578_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_5_gram628_run0 := by decide +kernel

private theorem box17503_5_gram628_run : box17503_5_gram578_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_5_gram628_run0 :=
  box17503_5_gram628_run0_eq

private def box17503_5_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram628_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram628_left : Option (Grid 11) := box17503_5_gram628_leftRows.map Grid.ofRows
private theorem box17503_5_gram628_left_eq : splitChild? row17503Orientation.signs box17503_5_gram628_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram628_left := by decide +kernel

private def box17503_5_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram628_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram628_right : Option (Grid 11) := box17503_5_gram628_rightRows.map Grid.ofRows
private theorem box17503_5_gram628_right_eq : splitChild? row17503Orientation.signs box17503_5_gram628_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram628_right := by decide +kernel

private def box17503_5_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram628_left.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_5_gram629_run0 : Option (Grid 11) := box17503_5_gram629_run0Rows.map Grid.ofRows
private theorem box17503_5_gram629_run0_eq : (box17503_5_gram628_left.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_5_gram629_run0 := by decide +kernel

private theorem box17503_5_gram629_run : box17503_5_gram628_left.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_5_gram629_run0 :=
  box17503_5_gram629_run0_eq

private def box17503_5_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram629_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram629_left : Option (Grid 11) := box17503_5_gram629_leftRows.map Grid.ofRows
private theorem box17503_5_gram629_left_eq : splitChild? row17503Orientation.signs box17503_5_gram629_run0 0 0 1 8 (172069478299726) false = box17503_5_gram629_left := by decide +kernel

private def box17503_5_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram629_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram629_right : Option (Grid 11) := box17503_5_gram629_rightRows.map Grid.ofRows
private theorem box17503_5_gram629_right_eq : splitChild? row17503Orientation.signs box17503_5_gram629_run0 0 0 1 8 (172069478299726) true = box17503_5_gram629_right := by decide +kernel

private def box17503_5_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram629_left.bind (run row17503Orientation.signs 8 0x519895a353a84381a31084a19381a0818031))).map Grid.toRows)
private def box17503_5_gram630_run0 : Option (Grid 11) := box17503_5_gram630_run0Rows.map Grid.ofRows
private theorem box17503_5_gram630_run0_eq : (box17503_5_gram629_left.bind (run row17503Orientation.signs 8 0x519895a353a84381a31084a19381a0818031)) = box17503_5_gram630_run0 := by decide +kernel

private def box17503_5_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram630_run0.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_5_gram630_run8 : Option (Grid 11) := box17503_5_gram630_run8Rows.map Grid.ofRows
private theorem box17503_5_gram630_run8_eq : (box17503_5_gram630_run0.bind (run row17503Orientation.signs 1 0x5198)) = box17503_5_gram630_run8 := by decide +kernel

private theorem box17503_5_gram630_run : box17503_5_gram629_left.bind (run row17503Orientation.signs 9 0x519895a353a84381a31084a19381a0818031) = box17503_5_gram630_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x519895a353a84381a31084a19381a0818031 box17503_5_gram630_run0_eq (box17503_5_gram630_run8_eq)

private def box17503_5_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram630_run8 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram630_left : Option (Grid 11) := box17503_5_gram630_leftRows.map Grid.ofRows
private theorem box17503_5_gram630_left_eq : splitChild? row17503Orientation.signs box17503_5_gram630_run8 0 0 1 10 (132957403678015) false = box17503_5_gram630_left := by decide +kernel

private def box17503_5_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram630_run8 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram630_right : Option (Grid 11) := box17503_5_gram630_rightRows.map Grid.ofRows
private theorem box17503_5_gram630_right_eq : splitChild? row17503Orientation.signs box17503_5_gram630_run8 0 0 1 10 (132957403678015) true = box17503_5_gram630_right := by decide +kernel

private def box17503_5_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram630_left.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a8519871a46194954374a154a14381a37164a9519874837183954387a184a154a1a941))).map Grid.toRows)
private def box17503_5_gram631_run0 : Option (Grid 11) := box17503_5_gram631_run0Rows.map Grid.ofRows
private theorem box17503_5_gram631_run0_eq : (box17503_5_gram630_left.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a8519871a46194954374a154a14381a37164a9519874837183954387a184a154a1a941)) = box17503_5_gram631_run0 := by decide +kernel

private def box17503_5_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram631_run0.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a8519871a46194954374a154a14381a37164a9))).map Grid.toRows)
private def box17503_5_gram631_run8 : Option (Grid 11) := box17503_5_gram631_run8Rows.map Grid.ofRows
private theorem box17503_5_gram631_run8_eq : (box17503_5_gram631_run0.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a8519871a46194954374a154a14381a37164a9)) = box17503_5_gram631_run8 := by decide +kernel

private def box17503_5_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram631_run8.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a85198))).map Grid.toRows)
private def box17503_5_gram631_run16 : Option (Grid 11) := box17503_5_gram631_run16Rows.map Grid.ofRows
private theorem box17503_5_gram631_run16_eq : (box17503_5_gram631_run8.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a85198)) = box17503_5_gram631_run16 := by decide +kernel

private def box17503_5_gram631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram631_run16.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a85198))).map Grid.toRows)
private def box17503_5_gram631_run24 : Option (Grid 11) := box17503_5_gram631_run24Rows.map Grid.ofRows
private theorem box17503_5_gram631_run24_eq : (box17503_5_gram631_run16.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a85198)) = box17503_5_gram631_run24 := by decide +kernel

private def box17503_5_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram631_run24.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a151989543))).map Grid.toRows)
private def box17503_5_gram631_run32 : Option (Grid 11) := box17503_5_gram631_run32Rows.map Grid.ofRows
private theorem box17503_5_gram631_run32_eq : (box17503_5_gram631_run24.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a151989543)) = box17503_5_gram631_run32 := by decide +kernel

private def box17503_5_gram631_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram631_run32.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a89543))).map Grid.toRows)
private def box17503_5_gram631_run40 : Option (Grid 11) := box17503_5_gram631_run40Rows.map Grid.ofRows
private theorem box17503_5_gram631_run40_eq : (box17503_5_gram631_run32.bind (run row17503Orientation.signs 8 0x6052657161206052657161206052657175a154a1519895a89543)) = box17503_5_gram631_run40 := by decide +kernel

private def box17503_5_gram631_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram631_run40.bind (run row17503Orientation.signs 5 0x60526571612060526571))).map Grid.toRows)
private def box17503_5_gram631_run48 : Option (Grid 11) := box17503_5_gram631_run48Rows.map Grid.ofRows
private theorem box17503_5_gram631_run48_eq : (box17503_5_gram631_run40.bind (run row17503Orientation.signs 5 0x60526571612060526571)) = box17503_5_gram631_run48 := by decide +kernel

private theorem box17503_5_gram631_run : box17503_5_gram630_left.bind (run row17503Orientation.signs 53 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a8519871a46194954374a154a14381a37164a9519874837183954387a184a154a1a941) = box17503_5_gram631_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a8519871a46194954374a154a14381a37164a9519874837183954387a184a154a1a941 box17503_5_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a8519871a46194954374a154a14381a37164a9 box17503_5_gram631_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a85198 box17503_5_gram631_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a85198 box17503_5_gram631_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a151989543 box17503_5_gram631_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x6052657161206052657161206052657175a154a1519895a89543 box17503_5_gram631_run40_eq (box17503_5_gram631_run48_eq))))))

private def box17503_5_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram631_run48 0 0 8 10 (-132957403678016) false).map Grid.toRows)
private def box17503_5_gram631_left : Option (Grid 11) := box17503_5_gram631_leftRows.map Grid.ofRows
private theorem box17503_5_gram631_left_eq : splitChild? row17503Orientation.signs box17503_5_gram631_run48 0 0 8 10 (-132957403678016) false = box17503_5_gram631_left := by decide +kernel

private def box17503_5_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram631_run48 0 0 8 10 (-132957403678016) true).map Grid.toRows)
private def box17503_5_gram631_right : Option (Grid 11) := box17503_5_gram631_rightRows.map Grid.ofRows
private theorem box17503_5_gram631_right_eq : splitChild? row17503Orientation.signs box17503_5_gram631_run48 0 0 8 10 (-132957403678016) true = box17503_5_gram631_right := by decide +kernel

private def box17503_5_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram631_left.bind (run row17503Orientation.signs 8 0x76516521613021306320321032a921a992766194605297a175a1938165717251a941648091a851a886a7a28550847183605287a184a150a1a381a08165716120))).map Grid.toRows)
private def box17503_5_gram632_run0 : Option (Grid 11) := box17503_5_gram632_run0Rows.map Grid.ofRows
private theorem box17503_5_gram632_run0_eq : (box17503_5_gram631_left.bind (run row17503Orientation.signs 8 0x76516521613021306320321032a921a992766194605297a175a1938165717251a941648091a851a886a7a28550847183605287a184a150a1a381a08165716120)) = box17503_5_gram632_run0 := by decide +kernel

private def box17503_5_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram632_run0.bind (run row17503Orientation.signs 8 0x76516521613021306320321032a921a992766194605297a175a1938165717251a941648091a851a886a7a28550847183))).map Grid.toRows)
private def box17503_5_gram632_run8 : Option (Grid 11) := box17503_5_gram632_run8Rows.map Grid.ofRows
private theorem box17503_5_gram632_run8_eq : (box17503_5_gram632_run0.bind (run row17503Orientation.signs 8 0x76516521613021306320321032a921a992766194605297a175a1938165717251a941648091a851a886a7a28550847183)) = box17503_5_gram632_run8 := by decide +kernel

private def box17503_5_gram632_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram632_run8.bind (run row17503Orientation.signs 8 0x76516521613021306320321032a921a992766194605297a175a1938165717251))).map Grid.toRows)
private def box17503_5_gram632_run16 : Option (Grid 11) := box17503_5_gram632_run16Rows.map Grid.ofRows
private theorem box17503_5_gram632_run16_eq : (box17503_5_gram632_run8.bind (run row17503Orientation.signs 8 0x76516521613021306320321032a921a992766194605297a175a1938165717251)) = box17503_5_gram632_run16 := by decide +kernel

private def box17503_5_gram632_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram632_run16.bind (run row17503Orientation.signs 8 0x76516521613021306320321032a921a9))).map Grid.toRows)
private def box17503_5_gram632_run24 : Option (Grid 11) := box17503_5_gram632_run24Rows.map Grid.ofRows
private theorem box17503_5_gram632_run24_eq : (box17503_5_gram632_run16.bind (run row17503Orientation.signs 8 0x76516521613021306320321032a921a9)) = box17503_5_gram632_run24 := by decide +kernel

private theorem box17503_5_gram632_run : box17503_5_gram631_left.bind (run row17503Orientation.signs 32 0x76516521613021306320321032a921a992766194605297a175a1938165717251a941648091a851a886a7a28550847183605287a184a150a1a381a08165716120) = box17503_5_gram632_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x76516521613021306320321032a921a992766194605297a175a1938165717251a941648091a851a886a7a28550847183605287a184a150a1a381a08165716120 box17503_5_gram632_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x76516521613021306320321032a921a992766194605297a175a1938165717251a941648091a851a886a7a28550847183 box17503_5_gram632_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x76516521613021306320321032a921a992766194605297a175a1938165717251 box17503_5_gram632_run16_eq (box17503_5_gram632_run24_eq)))

def box17503_5_gram632 : Tree 11 := .close 32 0x76516521613021306320321032a921a992766194605297a175a1938165717251a941648091a851a886a7a28550847183605287a184a150a1a381a08165716120
private theorem box17503_5_gram632_checked : box17503_5_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram631_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram632_run (by decide +kernel)

private def box17503_5_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram631_right.bind (run row17503Orientation.signs 8 0x6031613063206310321021766194615260526571725164806120619460526571648091a46194605291a850a8a98565716120))).map Grid.toRows)
private def box17503_5_gram633_run0 : Option (Grid 11) := box17503_5_gram633_run0Rows.map Grid.ofRows
private theorem box17503_5_gram633_run0_eq : (box17503_5_gram631_right.bind (run row17503Orientation.signs 8 0x6031613063206310321021766194615260526571725164806120619460526571648091a46194605291a850a8a98565716120)) = box17503_5_gram633_run0 := by decide +kernel

private def box17503_5_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram633_run0.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946152605265717251648061206194605265716480))).map Grid.toRows)
private def box17503_5_gram633_run8 : Option (Grid 11) := box17503_5_gram633_run8Rows.map Grid.ofRows
private theorem box17503_5_gram633_run8_eq : (box17503_5_gram633_run0.bind (run row17503Orientation.signs 8 0x60316130632063103210217661946152605265717251648061206194605265716480)) = box17503_5_gram633_run8 := by decide +kernel

private def box17503_5_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram633_run8.bind (run row17503Orientation.signs 8 0x603161306320631032102176619461526052))).map Grid.toRows)
private def box17503_5_gram633_run16 : Option (Grid 11) := box17503_5_gram633_run16Rows.map Grid.ofRows
private theorem box17503_5_gram633_run16_eq : (box17503_5_gram633_run8.bind (run row17503Orientation.signs 8 0x603161306320631032102176619461526052)) = box17503_5_gram633_run16 := by decide +kernel

private def box17503_5_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram633_run16.bind (run row17503Orientation.signs 1 0x6031))).map Grid.toRows)
private def box17503_5_gram633_run24 : Option (Grid 11) := box17503_5_gram633_run24Rows.map Grid.ofRows
private theorem box17503_5_gram633_run24_eq : (box17503_5_gram633_run16.bind (run row17503Orientation.signs 1 0x6031)) = box17503_5_gram633_run24 := by decide +kernel

private theorem box17503_5_gram633_run : box17503_5_gram631_right.bind (run row17503Orientation.signs 25 0x6031613063206310321021766194615260526571725164806120619460526571648091a46194605291a850a8a98565716120) = box17503_5_gram633_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x6031613063206310321021766194615260526571725164806120619460526571648091a46194605291a850a8a98565716120 box17503_5_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x60316130632063103210217661946152605265717251648061206194605265716480 box17503_5_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x603161306320631032102176619461526052 box17503_5_gram633_run16_eq (box17503_5_gram633_run24_eq)))

def box17503_5_gram633 : Tree 11 := .close 25 0x6031613063206310321021766194615260526571725164806120619460526571648091a46194605291a850a8a98565716120
private theorem box17503_5_gram633_checked : box17503_5_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram631_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram633_run (by decide +kernel)

def box17503_5_gram631 : Tree 11 := .split 53 0x6052657161206052657161206052657175a154a1519895a8954354a150a851989543504354a15198954354a153a85198954354a1a37153a851987183954387a154a1a371403153a8519871a46194954374a154a14381a37164a9519874837183954387a184a154a1a941 8 10 (-132957403678016) box17503_5_gram632 box17503_5_gram633
private theorem box17503_5_gram631_checked : box17503_5_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram630_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram631_run box17503_5_gram631_left_eq box17503_5_gram631_right_eq box17503_5_gram632_checked box17503_5_gram633_checked

private def box17503_5_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram630_right.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a19381a941a31064a975a853a891a891a451a4718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_5_gram634_run0 : Option (Grid 11) := box17503_5_gram634_run0Rows.map Grid.ofRows
private theorem box17503_5_gram634_run0_eq : (box17503_5_gram630_right.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a19381a941a31064a975a853a891a891a451a4718387a184a140a1a381a081a941)) = box17503_5_gram634_run0 := by decide +kernel

private def box17503_5_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram634_run0.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a19381a941a31064a975a853a891a891a4))).map Grid.toRows)
private def box17503_5_gram634_run8 : Option (Grid 11) := box17503_5_gram634_run8Rows.map Grid.ofRows
private theorem box17503_5_gram634_run8_eq : (box17503_5_gram634_run0.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a19381a941a31064a975a853a891a891a4)) = box17503_5_gram634_run8 := by decide +kernel

private def box17503_5_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram634_run8.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a1))).map Grid.toRows)
private def box17503_5_gram634_run16 : Option (Grid 11) := box17503_5_gram634_run16Rows.map Grid.ofRows
private theorem box17503_5_gram634_run16_eq : (box17503_5_gram634_run8.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a1)) = box17503_5_gram634_run16 := by decide +kernel

private def box17503_5_gram634_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram634_run16.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a9))).map Grid.toRows)
private def box17503_5_gram634_run24 : Option (Grid 11) := box17503_5_gram634_run24Rows.map Grid.ofRows
private theorem box17503_5_gram634_run24_eq : (box17503_5_gram634_run16.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a9)) = box17503_5_gram634_run24 := by decide +kernel

private def box17503_5_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram634_run24.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a1))).map Grid.toRows)
private def box17503_5_gram634_run32 : Option (Grid 11) := box17503_5_gram634_run32Rows.map Grid.ofRows
private theorem box17503_5_gram634_run32_eq : (box17503_5_gram634_run24.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a1)) = box17503_5_gram634_run32 := by decide +kernel

private def box17503_5_gram634_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram634_run32.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a186716571648021506120))).map Grid.toRows)
private def box17503_5_gram634_run40 : Option (Grid 11) := box17503_5_gram634_run40Rows.map Grid.ofRows
private theorem box17503_5_gram634_run40_eq : (box17503_5_gram634_run32.bind (run row17503Orientation.signs 8 0x90766094608470639062605292a186716571648021506120)) = box17503_5_gram634_run40 := by decide +kernel

private def box17503_5_gram634_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram634_run40.bind (run row17503Orientation.signs 4 0x9076609460847063))).map Grid.toRows)
private def box17503_5_gram634_run48 : Option (Grid 11) := box17503_5_gram634_run48Rows.map Grid.ofRows
private theorem box17503_5_gram634_run48_eq : (box17503_5_gram634_run40.bind (run row17503Orientation.signs 4 0x9076609460847063)) = box17503_5_gram634_run48 := by decide +kernel

private theorem box17503_5_gram634_run : box17503_5_gram630_right.bind (run row17503Orientation.signs 52 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a19381a941a31064a975a853a891a891a451a4718387a184a140a1a381a081a941) = box17503_5_gram634_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a19381a941a31064a975a853a891a891a451a4718387a184a140a1a381a081a941 box17503_5_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a19381a941a31064a975a853a891a891a4 box17503_5_gram634_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a1 box17503_5_gram634_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a9 box17503_5_gram634_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a1 box17503_5_gram634_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x90766094608470639062605292a186716571648021506120 box17503_5_gram634_run40_eq (box17503_5_gram634_run48_eq))))))

def box17503_5_gram634 : Tree 11 := .close 52 0x90766094608470639062605292a18671657164802150612063105098619460849052605275a192a186716571a2519031503164a963a961a995a853a85198a697619495a397a175a19381a941a31064a975a853a891a891a451a4718387a184a140a1a381a081a941
private theorem box17503_5_gram634_checked : box17503_5_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram630_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram634_run (by decide +kernel)

def box17503_5_gram630 : Tree 11 := .split 9 0x519895a353a84381a31084a19381a0818031 1 10 (132957403678015) box17503_5_gram631 box17503_5_gram634
private theorem box17503_5_gram630_checked : box17503_5_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram629_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram630_run box17503_5_gram630_left_eq box17503_5_gram630_right_eq box17503_5_gram631_checked box17503_5_gram634_checked

private def box17503_5_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram629_right.bind (run row17503Orientation.signs 8 0x832132802130321032a882a532a521a0a21053a8a198a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram635_run0 : Option (Grid 11) := box17503_5_gram635_run0Rows.map Grid.ofRows
private theorem box17503_5_gram635_run0_eq : (box17503_5_gram629_right.bind (run row17503Orientation.signs 8 0x832132802130321032a882a532a521a0a21053a8a198a981a381a0818031)) = box17503_5_gram635_run0 := by decide +kernel

private def box17503_5_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram635_run0.bind (run row17503Orientation.signs 7 0x832132802130321032a882a532a5))).map Grid.toRows)
private def box17503_5_gram635_run8 : Option (Grid 11) := box17503_5_gram635_run8Rows.map Grid.ofRows
private theorem box17503_5_gram635_run8_eq : (box17503_5_gram635_run0.bind (run row17503Orientation.signs 7 0x832132802130321032a882a532a5)) = box17503_5_gram635_run8 := by decide +kernel

private theorem box17503_5_gram635_run : box17503_5_gram629_right.bind (run row17503Orientation.signs 15 0x832132802130321032a882a532a521a0a21053a8a198a981a381a0818031) = box17503_5_gram635_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x832132802130321032a882a532a521a0a21053a8a198a981a381a0818031 box17503_5_gram635_run0_eq (box17503_5_gram635_run8_eq)

def box17503_5_gram635 : Tree 11 := .close 15 0x832132802130321032a882a532a521a0a21053a8a198a981a381a0818031
private theorem box17503_5_gram635_checked : box17503_5_gram635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram629_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram635_run (by decide +kernel)

def box17503_5_gram629 : Tree 11 := .split 2 0xa94191a8 1 8 (172069478299726) box17503_5_gram630 box17503_5_gram635
private theorem box17503_5_gram629_checked : box17503_5_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram628_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram629_run box17503_5_gram629_left_eq box17503_5_gram629_right_eq box17503_5_gram630_checked box17503_5_gram635_checked

private def box17503_5_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram628_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_5_gram636_run0 : Option (Grid 11) := box17503_5_gram636_run0Rows.map Grid.ofRows
private theorem box17503_5_gram636_run0_eq : (box17503_5_gram628_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_5_gram636_run0 := by decide +kernel

private theorem box17503_5_gram636_run : box17503_5_gram628_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_5_gram636_run0 :=
  box17503_5_gram636_run0_eq

private def box17503_5_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram636_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram636_left : Option (Grid 11) := box17503_5_gram636_leftRows.map Grid.ofRows
private theorem box17503_5_gram636_left_eq : splitChild? row17503Orientation.signs box17503_5_gram636_run0 0 0 1 8 (172069478299726) false = box17503_5_gram636_left := by decide +kernel

private def box17503_5_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram636_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram636_right : Option (Grid 11) := box17503_5_gram636_rightRows.map Grid.ofRows
private theorem box17503_5_gram636_right_eq : splitChild? row17503Orientation.signs box17503_5_gram636_run0 0 0 1 8 (172069478299726) true = box17503_5_gram636_right := by decide +kernel

private theorem box17503_5_gram637_run : box17503_5_gram636_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram636_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram636_left

private def box17503_5_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram636_left 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram637_left : Option (Grid 11) := box17503_5_gram637_leftRows.map Grid.ofRows
private theorem box17503_5_gram637_left_eq : splitChild? row17503Orientation.signs box17503_5_gram636_left 0 0 1 10 (132957403678015) false = box17503_5_gram637_left := by decide +kernel

private def box17503_5_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram636_left 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram637_right : Option (Grid 11) := box17503_5_gram637_rightRows.map Grid.ofRows
private theorem box17503_5_gram637_right_eq : splitChild? row17503Orientation.signs box17503_5_gram636_left 0 0 1 10 (132957403678015) true = box17503_5_gram637_right := by decide +kernel

private theorem box17503_5_gram638_run : box17503_5_gram637_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram637_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram637_left

private def box17503_5_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram637_left 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram638_left : Option (Grid 11) := box17503_5_gram638_leftRows.map Grid.ofRows
private theorem box17503_5_gram638_left_eq : splitChild? row17503Orientation.signs box17503_5_gram637_left 0 0 8 10 (-107421595418692) false = box17503_5_gram638_left := by decide +kernel

private def box17503_5_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram637_left 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram638_right : Option (Grid 11) := box17503_5_gram638_rightRows.map Grid.ofRows
private theorem box17503_5_gram638_right_eq : splitChild? row17503Orientation.signs box17503_5_gram637_left 0 0 8 10 (-107421595418692) true = box17503_5_gram638_right := by decide +kernel

private def box17503_5_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram638_left.bind (run row17503Orientation.signs 8 0x54a1503175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_5_gram639_run0 : Option (Grid 11) := box17503_5_gram639_run0Rows.map Grid.ofRows
private theorem box17503_5_gram639_run0_eq : (box17503_5_gram638_left.bind (run row17503Orientation.signs 8 0x54a1503175a853a891a851a884a1a381)) = box17503_5_gram639_run0 := by decide +kernel

private theorem box17503_5_gram639_run : box17503_5_gram638_left.bind (run row17503Orientation.signs 8 0x54a1503175a853a891a851a884a1a381) = box17503_5_gram639_run0 :=
  box17503_5_gram639_run0_eq

private def box17503_5_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram639_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram639_left : Option (Grid 11) := box17503_5_gram639_leftRows.map Grid.ofRows
private theorem box17503_5_gram639_left_eq : splitChild? row17503Orientation.signs box17503_5_gram639_run0 0 0 1 8 (159705755286427) false = box17503_5_gram639_left := by decide +kernel

private def box17503_5_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram639_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram639_right : Option (Grid 11) := box17503_5_gram639_rightRows.map Grid.ofRows
private theorem box17503_5_gram639_right_eq : splitChild? row17503Orientation.signs box17503_5_gram639_run0 0 0 1 8 (159705755286427) true = box17503_5_gram639_right := by decide +kernel

private def box17503_5_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram639_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a491a8a9859543504375a154a14381408153a851a8718387a184a1a3819381))).map Grid.toRows)
private def box17503_5_gram640_run0 : Option (Grid 11) := box17503_5_gram640_run0Rows.map Grid.ofRows
private theorem box17503_5_gram640_run0_eq : (box17503_5_gram639_left.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a491a8a9859543504375a154a14381408153a851a8718387a184a1a3819381)) = box17503_5_gram640_run0 := by decide +kernel

private def box17503_5_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram640_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a491a8a9859543504375a154a14381))).map Grid.toRows)
private def box17503_5_gram640_run8 : Option (Grid 11) := box17503_5_gram640_run8Rows.map Grid.ofRows
private theorem box17503_5_gram640_run8_eq : (box17503_5_gram640_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a491a8a9859543504375a154a14381)) = box17503_5_gram640_run8 := by decide +kernel

private def box17503_5_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram640_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121505198))).map Grid.toRows)
private def box17503_5_gram640_run16 : Option (Grid 11) := box17503_5_gram640_run16Rows.map Grid.ofRows
private theorem box17503_5_gram640_run16_eq : (box17503_5_gram640_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121505198)) = box17503_5_gram640_run16 := by decide +kernel

private def box17503_5_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram640_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_5_gram640_run24 : Option (Grid 11) := box17503_5_gram640_run24Rows.map Grid.ofRows
private theorem box17503_5_gram640_run24_eq : (box17503_5_gram640_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_5_gram640_run24 := by decide +kernel

private theorem box17503_5_gram640_run : box17503_5_gram639_left.bind (run row17503Orientation.signs 27 0x321032a921a9927697a19381a2517251a9412150519891a491a8a9859543504375a154a14381408153a851a8718387a184a1a3819381) = box17503_5_gram640_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a9927697a19381a2517251a9412150519891a491a8a9859543504375a154a14381408153a851a8718387a184a1a3819381 box17503_5_gram640_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9927697a19381a2517251a9412150519891a491a8a9859543504375a154a14381 box17503_5_gram640_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9927697a19381a2517251a94121505198 box17503_5_gram640_run16_eq (box17503_5_gram640_run24_eq)))

def box17503_5_gram640 : Tree 11 := .close 27 0x321032a921a9927697a19381a2517251a9412150519891a491a8a9859543504375a154a14381408153a851a8718387a184a1a3819381
private theorem box17503_5_gram640_checked : box17503_5_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram639_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram640_run (by decide +kernel)

private def box17503_5_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram639_right.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a891a851a850a85198a98574837183954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_5_gram641_run0 : Option (Grid 11) := box17503_5_gram641_run0Rows.map Grid.ofRows
private theorem box17503_5_gram641_run0_eq : (box17503_5_gram639_right.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a891a851a850a85198a98574837183954387a184a1a38193814381a08184318031)) = box17503_5_gram641_run0 := by decide +kernel

private def box17503_5_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram641_run0.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a891a851a850a85198a985748371839543))).map Grid.toRows)
private def box17503_5_gram641_run8 : Option (Grid 11) := box17503_5_gram641_run8Rows.map Grid.ofRows
private theorem box17503_5_gram641_run8_eq : (box17503_5_gram641_run0.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a891a851a850a85198a985748371839543)) = box17503_5_gram641_run8 := by decide +kernel

private def box17503_5_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram641_run8.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a8))).map Grid.toRows)
private def box17503_5_gram641_run16 : Option (Grid 11) := box17503_5_gram641_run16Rows.map Grid.ofRows
private theorem box17503_5_gram641_run16_eq : (box17503_5_gram641_run8.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a8)) = box17503_5_gram641_run16 := by decide +kernel

private def box17503_5_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram641_run16.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198))).map Grid.toRows)
private def box17503_5_gram641_run24 : Option (Grid 11) := box17503_5_gram641_run24Rows.map Grid.ofRows
private theorem box17503_5_gram641_run24_eq : (box17503_5_gram641_run16.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198)) = box17503_5_gram641_run24 := by decide +kernel

private def box17503_5_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram641_run24.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a1))).map Grid.toRows)
private def box17503_5_gram641_run32 : Option (Grid 11) := box17503_5_gram641_run32Rows.map Grid.ofRows
private theorem box17503_5_gram641_run32_eq : (box17503_5_gram641_run24.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a1)) = box17503_5_gram641_run32 := by decide +kernel

private def box17503_5_gram641_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram641_run32.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210))).map Grid.toRows)
private def box17503_5_gram641_run40 : Option (Grid 11) := box17503_5_gram641_run40Rows.map Grid.ofRows
private theorem box17503_5_gram641_run40_eq : (box17503_5_gram641_run32.bind (run row17503Orientation.signs 8 0x9052953292a193819081a251325190312130a210)) = box17503_5_gram641_run40 := by decide +kernel

private def box17503_5_gram641_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram641_run40.bind (run row17503Orientation.signs 2 0x90529532))).map Grid.toRows)
private def box17503_5_gram641_run48 : Option (Grid 11) := box17503_5_gram641_run48Rows.map Grid.ofRows
private theorem box17503_5_gram641_run48_eq : (box17503_5_gram641_run40.bind (run row17503Orientation.signs 2 0x90529532)) = box17503_5_gram641_run48 := by decide +kernel

private theorem box17503_5_gram641_run : box17503_5_gram639_right.bind (run row17503Orientation.signs 50 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a891a851a850a85198a98574837183954387a184a1a38193814381a08184318031) = box17503_5_gram641_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a891a851a850a85198a98574837183954387a184a1a38193814381a08184318031 box17503_5_gram641_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a891a851a850a85198a985748371839543 box17503_5_gram641_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a8 box17503_5_gram641_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198 box17503_5_gram641_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a1 box17503_5_gram641_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9052953292a193819081a251325190312130a210 box17503_5_gram641_run40_eq (box17503_5_gram641_run48_eq))))))

def box17503_5_gram641 : Tree 11 := .close 50 0x9052953292a193819081a251325190312130a210321021a951989276329597a491a492a19381a2517251a941215095a891a85198a98571a4954375a174a154a1a94153a891a851a850a85198a98574837183954387a184a1a38193814381a08184318031
private theorem box17503_5_gram641_checked : box17503_5_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram639_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram641_run (by decide +kernel)

def box17503_5_gram639 : Tree 11 := .split 8 0x54a1503175a853a891a851a884a1a381 1 8 (159705755286427) box17503_5_gram640 box17503_5_gram641
private theorem box17503_5_gram639_checked : box17503_5_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram638_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram639_run box17503_5_gram639_left_eq box17503_5_gram639_right_eq box17503_5_gram640_checked box17503_5_gram641_checked

private def box17503_5_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram638_right.bind (run row17503Orientation.signs 5 0x54a1a94175a891a851a8))).map Grid.toRows)
private def box17503_5_gram642_run0 : Option (Grid 11) := box17503_5_gram642_run0Rows.map Grid.ofRows
private theorem box17503_5_gram642_run0_eq : (box17503_5_gram638_right.bind (run row17503Orientation.signs 5 0x54a1a94175a891a851a8)) = box17503_5_gram642_run0 := by decide +kernel

private theorem box17503_5_gram642_run : box17503_5_gram638_right.bind (run row17503Orientation.signs 5 0x54a1a94175a891a851a8) = box17503_5_gram642_run0 :=
  box17503_5_gram642_run0_eq

private def box17503_5_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram642_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram642_left : Option (Grid 11) := box17503_5_gram642_leftRows.map Grid.ofRows
private theorem box17503_5_gram642_left_eq : splitChild? row17503Orientation.signs box17503_5_gram642_run0 0 0 1 8 (159705755286427) false = box17503_5_gram642_left := by decide +kernel

private def box17503_5_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram642_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram642_right : Option (Grid 11) := box17503_5_gram642_rightRows.map Grid.ofRows
private theorem box17503_5_gram642_right_eq : splitChild? row17503Orientation.signs box17503_5_gram642_run0 0 0 1 8 (159705755286427) true = box17503_5_gram642_right := by decide +kernel

private def box17503_5_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram642_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a943954375a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram643_run0 : Option (Grid 11) := box17503_5_gram643_run0Rows.map Grid.ofRows
private theorem box17503_5_gram643_run0_eq : (box17503_5_gram642_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a943954375a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031)) = box17503_5_gram643_run0 := by decide +kernel

private def box17503_5_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram643_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a943954375a154a143817451a251215075a853a8))).map Grid.toRows)
private def box17503_5_gram643_run8 : Option (Grid 11) := box17503_5_gram643_run8Rows.map Grid.ofRows
private theorem box17503_5_gram643_run8_eq : (box17503_5_gram643_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a943954375a154a143817451a251215075a853a8)) = box17503_5_gram643_run8 := by decide +kernel

private def box17503_5_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram643_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a9439543))).map Grid.toRows)
private def box17503_5_gram643_run16 : Option (Grid 11) := box17503_5_gram643_run16Rows.map Grid.ofRows
private theorem box17503_5_gram643_run16_eq : (box17503_5_gram643_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a9439543)) = box17503_5_gram643_run16 := by decide +kernel

private def box17503_5_gram643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram643_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976274a192a19381))).map Grid.toRows)
private def box17503_5_gram643_run24 : Option (Grid 11) := box17503_5_gram643_run24Rows.map Grid.ofRows
private theorem box17503_5_gram643_run24_eq : (box17503_5_gram643_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a49543976274a192a19381)) = box17503_5_gram643_run24 := by decide +kernel

private def box17503_5_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram643_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_5_gram643_run32 : Option (Grid 11) := box17503_5_gram643_run32Rows.map Grid.ofRows
private theorem box17503_5_gram643_run32_eq : (box17503_5_gram643_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_5_gram643_run32 := by decide +kernel

private theorem box17503_5_gram643_run : box17503_5_gram642_left.bind (run row17503Orientation.signs 37 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a943954375a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031) = box17503_5_gram643_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a943954375a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031 box17503_5_gram643_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a943954375a154a143817451a251215075a853a8 box17503_5_gram643_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a9439543 box17503_5_gram643_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285928597a491a49543976274a192a19381 box17503_5_gram643_run24_eq (box17503_5_gram643_run32_eq))))

def box17503_5_gram643 : Tree 11 := .close 37 0x21a7219772969276a285928597a491a49543976274a192a19381a251725182a021a091a8a985a943954375a154a143817451a251215075a853a851a850a887a384a1a3819381a0818031
private theorem box17503_5_gram643_checked : box17503_5_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram642_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram643_run (by decide +kernel)

private def box17503_5_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram642_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8a985a9439543504375a154a193814381408153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_5_gram644_run0 : Option (Grid 11) := box17503_5_gram644_run0Rows.map Grid.ofRows
private theorem box17503_5_gram644_run0_eq : (box17503_5_gram642_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8a985a9439543504375a154a193814381408153a891a851a884a1a38184318031)) = box17503_5_gram644_run0 := by decide +kernel

private def box17503_5_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram644_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8a985a9439543504375a154a193814381))).map Grid.toRows)
private def box17503_5_gram644_run8 : Option (Grid 11) := box17503_5_gram644_run8Rows.map Grid.ofRows
private theorem box17503_5_gram644_run8_eq : (box17503_5_gram644_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8a985a9439543504375a154a193814381)) = box17503_5_gram644_run8 := by decide +kernel

private def box17503_5_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram644_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8))).map Grid.toRows)
private def box17503_5_gram644_run16 : Option (Grid 11) := box17503_5_gram644_run16Rows.map Grid.ofRows
private theorem box17503_5_gram644_run16_eq : (box17503_5_gram644_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8)) = box17503_5_gram644_run16 := by decide +kernel

private def box17503_5_gram644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram644_run16.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381))).map Grid.toRows)
private def box17503_5_gram644_run24 : Option (Grid 11) := box17503_5_gram644_run24Rows.map Grid.ofRows
private theorem box17503_5_gram644_run24_eq : (box17503_5_gram644_run16.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381)) = box17503_5_gram644_run24 := by decide +kernel

private theorem box17503_5_gram644_run : box17503_5_gram642_right.bind (run row17503Orientation.signs 30 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8a985a9439543504375a154a193814381408153a891a851a884a1a38184318031) = box17503_5_gram644_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8a985a9439543504375a154a193814381408153a891a851a884a1a38184318031 box17503_5_gram644_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8a985a9439543504375a154a193814381 box17503_5_gram644_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8 box17503_5_gram644_run16_eq (box17503_5_gram644_run24_eq)))

def box17503_5_gram644 : Tree 11 := .close 30 0x321032a921a9927697a19381a2517251a9412150519891a495a891a8a985a9439543504375a154a193814381408153a891a851a884a1a38184318031
private theorem box17503_5_gram644_checked : box17503_5_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram642_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram644_run (by decide +kernel)

def box17503_5_gram642 : Tree 11 := .split 5 0x54a1a94175a891a851a8 1 8 (159705755286427) box17503_5_gram643 box17503_5_gram644
private theorem box17503_5_gram642_checked : box17503_5_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram638_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram642_run box17503_5_gram642_left_eq box17503_5_gram642_right_eq box17503_5_gram643_checked box17503_5_gram644_checked

def box17503_5_gram638 : Tree 11 := .split 0 0x0 8 10 (-107421595418692) box17503_5_gram639 box17503_5_gram642
private theorem box17503_5_gram638_checked : box17503_5_gram638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram637_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram638_run box17503_5_gram638_left_eq box17503_5_gram638_right_eq box17503_5_gram639_checked box17503_5_gram642_checked

private def box17503_5_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram637_right.bind (run row17503Orientation.signs 5 0x438191a451a484a1a081))).map Grid.toRows)
private def box17503_5_gram645_run0 : Option (Grid 11) := box17503_5_gram645_run0Rows.map Grid.ofRows
private theorem box17503_5_gram645_run0_eq : (box17503_5_gram637_right.bind (run row17503Orientation.signs 5 0x438191a451a484a1a081)) = box17503_5_gram645_run0 := by decide +kernel

private theorem box17503_5_gram645_run : box17503_5_gram637_right.bind (run row17503Orientation.signs 5 0x438191a451a484a1a081) = box17503_5_gram645_run0 :=
  box17503_5_gram645_run0_eq

private def box17503_5_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram645_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram645_left : Option (Grid 11) := box17503_5_gram645_leftRows.map Grid.ofRows
private theorem box17503_5_gram645_left_eq : splitChild? row17503Orientation.signs box17503_5_gram645_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram645_left := by decide +kernel

private def box17503_5_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram645_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram645_right : Option (Grid 11) := box17503_5_gram645_rightRows.map Grid.ofRows
private theorem box17503_5_gram645_right_eq : splitChild? row17503Orientation.signs box17503_5_gram645_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram645_right := by decide +kernel

private def box17503_5_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram645_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a85198a985954354a193814381a371a94175a853a891a851a8718387a184a1a381))).map Grid.toRows)
private def box17503_5_gram646_run0 : Option (Grid 11) := box17503_5_gram646_run0Rows.map Grid.ofRows
private theorem box17503_5_gram646_run0_eq : (box17503_5_gram645_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a85198a985954354a193814381a371a94175a853a891a851a8718387a184a1a381)) = box17503_5_gram646_run0 := by decide +kernel

private def box17503_5_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram646_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a85198a985954354a193814381a371a941))).map Grid.toRows)
private def box17503_5_gram646_run8 : Option (Grid 11) := box17503_5_gram646_run8Rows.map Grid.ofRows
private theorem box17503_5_gram646_run8_eq : (box17503_5_gram646_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a85198a985954354a193814381a371a941)) = box17503_5_gram646_run8 := by decide +kernel

private def box17503_5_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram646_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a8))).map Grid.toRows)
private def box17503_5_gram646_run16 : Option (Grid 11) := box17503_5_gram646_run16Rows.map Grid.ofRows
private theorem box17503_5_gram646_run16_eq : (box17503_5_gram646_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a8)) = box17503_5_gram646_run16 := by decide +kernel

private def box17503_5_gram646_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram646_run16.bind (run row17503Orientation.signs 8 0x93212130321021a99276329597a192a19381a2517251a941))).map Grid.toRows)
private def box17503_5_gram646_run24 : Option (Grid 11) := box17503_5_gram646_run24Rows.map Grid.ofRows
private theorem box17503_5_gram646_run24_eq : (box17503_5_gram646_run16.bind (run row17503Orientation.signs 8 0x93212130321021a99276329597a192a19381a2517251a941)) = box17503_5_gram646_run24 := by decide +kernel

private def box17503_5_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram646_run24.bind (run row17503Orientation.signs 4 0x93212130321021a9))).map Grid.toRows)
private def box17503_5_gram646_run32 : Option (Grid 11) := box17503_5_gram646_run32Rows.map Grid.ofRows
private theorem box17503_5_gram646_run32_eq : (box17503_5_gram646_run24.bind (run row17503Orientation.signs 4 0x93212130321021a9)) = box17503_5_gram646_run32 := by decide +kernel

private theorem box17503_5_gram646_run : box17503_5_gram645_left.bind (run row17503Orientation.signs 36 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a85198a985954354a193814381a371a94175a853a891a851a8718387a184a1a381) = box17503_5_gram646_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a85198a985954354a193814381a371a94175a853a891a851a8718387a184a1a381 box17503_5_gram646_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a85198a985954354a193814381a371a941 box17503_5_gram646_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a8 box17503_5_gram646_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93212130321021a99276329597a192a19381a2517251a941 box17503_5_gram646_run24_eq (box17503_5_gram646_run32_eq))))

def box17503_5_gram646 : Tree 11 := .close 36 0x93212130321021a99276329597a192a19381a2517251a94195a8519891a475a1a94195a853a891a85198a985954354a193814381a371a94175a853a891a851a8718387a184a1a381
private theorem box17503_5_gram646_checked : box17503_5_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram645_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram646_run (by decide +kernel)

private def box17503_5_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram645_right.bind (run row17503Orientation.signs 8 0x905292a1a291a25121303295504392a140a1903195a853a8a3919381a941519891a491a8a98595a8954354a19381a94153a891a851a8))).map Grid.toRows)
private def box17503_5_gram647_run0 : Option (Grid 11) := box17503_5_gram647_run0Rows.map Grid.ofRows
private theorem box17503_5_gram647_run0_eq : (box17503_5_gram645_right.bind (run row17503Orientation.signs 8 0x905292a1a291a25121303295504392a140a1903195a853a8a3919381a941519891a491a8a98595a8954354a19381a94153a891a851a8)) = box17503_5_gram647_run0 := by decide +kernel

private def box17503_5_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram647_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a25121303295504392a140a1903195a853a8a3919381a941519891a491a8a985))).map Grid.toRows)
private def box17503_5_gram647_run8 : Option (Grid 11) := box17503_5_gram647_run8Rows.map Grid.ofRows
private theorem box17503_5_gram647_run8_eq : (box17503_5_gram647_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a25121303295504392a140a1903195a853a8a3919381a941519891a491a8a985)) = box17503_5_gram647_run8 := by decide +kernel

private def box17503_5_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram647_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a25121303295504392a140a1903195a8))).map Grid.toRows)
private def box17503_5_gram647_run16 : Option (Grid 11) := box17503_5_gram647_run16Rows.map Grid.ofRows
private theorem box17503_5_gram647_run16_eq : (box17503_5_gram647_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a25121303295504392a140a1903195a8)) = box17503_5_gram647_run16 := by decide +kernel

private def box17503_5_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram647_run16.bind (run row17503Orientation.signs 3 0x905292a1a291))).map Grid.toRows)
private def box17503_5_gram647_run24 : Option (Grid 11) := box17503_5_gram647_run24Rows.map Grid.ofRows
private theorem box17503_5_gram647_run24_eq : (box17503_5_gram647_run16.bind (run row17503Orientation.signs 3 0x905292a1a291)) = box17503_5_gram647_run24 := by decide +kernel

private theorem box17503_5_gram647_run : box17503_5_gram645_right.bind (run row17503Orientation.signs 27 0x905292a1a291a25121303295504392a140a1903195a853a8a3919381a941519891a491a8a98595a8954354a19381a94153a891a851a8) = box17503_5_gram647_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a1a291a25121303295504392a140a1903195a853a8a3919381a941519891a491a8a98595a8954354a19381a94153a891a851a8 box17503_5_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a291a25121303295504392a140a1903195a853a8a3919381a941519891a491a8a985 box17503_5_gram647_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a291a25121303295504392a140a1903195a8 box17503_5_gram647_run16_eq (box17503_5_gram647_run24_eq)))

def box17503_5_gram647 : Tree 11 := .close 27 0x905292a1a291a25121303295504392a140a1903195a853a8a3919381a941519891a491a8a98595a8954354a19381a94153a891a851a8
private theorem box17503_5_gram647_checked : box17503_5_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram645_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram647_run (by decide +kernel)

def box17503_5_gram645 : Tree 11 := .split 5 0x438191a451a484a1a081 8 10 (-107421595418692) box17503_5_gram646 box17503_5_gram647
private theorem box17503_5_gram645_checked : box17503_5_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram637_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram645_run box17503_5_gram645_left_eq box17503_5_gram645_right_eq box17503_5_gram646_checked box17503_5_gram647_checked

def box17503_5_gram637 : Tree 11 := .split 0 0x0 1 10 (132957403678015) box17503_5_gram638 box17503_5_gram645
private theorem box17503_5_gram637_checked : box17503_5_gram637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram636_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram637_run box17503_5_gram637_left_eq box17503_5_gram637_right_eq box17503_5_gram638_checked box17503_5_gram645_checked

private def box17503_5_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram636_right.bind (run row17503Orientation.signs 8 0xa985745195a8954354a1503153a8519895a393814381a941a31075a891a887a184a1a08184318031))).map Grid.toRows)
private def box17503_5_gram648_run0 : Option (Grid 11) := box17503_5_gram648_run0Rows.map Grid.ofRows
private theorem box17503_5_gram648_run0_eq : (box17503_5_gram636_right.bind (run row17503Orientation.signs 8 0xa985745195a8954354a1503153a8519895a393814381a941a31075a891a887a184a1a08184318031)) = box17503_5_gram648_run0 := by decide +kernel

private def box17503_5_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram648_run0.bind (run row17503Orientation.signs 8 0xa985745195a8954354a1503153a8519895a393814381a941))).map Grid.toRows)
private def box17503_5_gram648_run8 : Option (Grid 11) := box17503_5_gram648_run8Rows.map Grid.ofRows
private theorem box17503_5_gram648_run8_eq : (box17503_5_gram648_run0.bind (run row17503Orientation.signs 8 0xa985745195a8954354a1503153a8519895a393814381a941)) = box17503_5_gram648_run8 := by decide +kernel

private def box17503_5_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram648_run8.bind (run row17503Orientation.signs 4 0xa985745195a89543))).map Grid.toRows)
private def box17503_5_gram648_run16 : Option (Grid 11) := box17503_5_gram648_run16Rows.map Grid.ofRows
private theorem box17503_5_gram648_run16_eq : (box17503_5_gram648_run8.bind (run row17503Orientation.signs 4 0xa985745195a89543)) = box17503_5_gram648_run16 := by decide +kernel

private theorem box17503_5_gram648_run : box17503_5_gram636_right.bind (run row17503Orientation.signs 20 0xa985745195a8954354a1503153a8519895a393814381a941a31075a891a887a184a1a08184318031) = box17503_5_gram648_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa985745195a8954354a1503153a8519895a393814381a941a31075a891a887a184a1a08184318031 box17503_5_gram648_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa985745195a8954354a1503153a8519895a393814381a941 box17503_5_gram648_run8_eq (box17503_5_gram648_run16_eq))

private def box17503_5_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram648_run16 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram648_left : Option (Grid 11) := box17503_5_gram648_leftRows.map Grid.ofRows
private theorem box17503_5_gram648_left_eq : splitChild? row17503Orientation.signs box17503_5_gram648_run16 0 0 1 10 (132957403678015) false = box17503_5_gram648_left := by decide +kernel

private def box17503_5_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram648_run16 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram648_right : Option (Grid 11) := box17503_5_gram648_rightRows.map Grid.ofRows
private theorem box17503_5_gram648_right_eq : splitChild? row17503Orientation.signs box17503_5_gram648_run16 0 0 1 10 (132957403678015) true = box17503_5_gram648_right := by decide +kernel

private def box17503_5_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram648_left.bind (run row17503Orientation.signs 1 0x74a1))).map Grid.toRows)
private def box17503_5_gram649_run0 : Option (Grid 11) := box17503_5_gram649_run0Rows.map Grid.ofRows
private theorem box17503_5_gram649_run0_eq : (box17503_5_gram648_left.bind (run row17503Orientation.signs 1 0x74a1)) = box17503_5_gram649_run0 := by decide +kernel

private theorem box17503_5_gram649_run : box17503_5_gram648_left.bind (run row17503Orientation.signs 1 0x74a1) = box17503_5_gram649_run0 :=
  box17503_5_gram649_run0_eq

private def box17503_5_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram649_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram649_left : Option (Grid 11) := box17503_5_gram649_leftRows.map Grid.ofRows
private theorem box17503_5_gram649_left_eq : splitChild? row17503Orientation.signs box17503_5_gram649_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram649_left := by decide +kernel

private def box17503_5_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram649_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram649_right : Option (Grid 11) := box17503_5_gram649_rightRows.map Grid.ofRows
private theorem box17503_5_gram649_right_eq : splitChild? row17503Orientation.signs box17503_5_gram649_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram649_right := by decide +kernel

private def box17503_5_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram649_left.bind (run row17503Orientation.signs 8 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a851a8a1985198a69797a491a4619497a175a19381a941a31064a991a8a985a081))).map Grid.toRows)
private def box17503_5_gram650_run0 : Option (Grid 11) := box17503_5_gram650_run0Rows.map Grid.ofRows
private theorem box17503_5_gram650_run0_eq : (box17503_5_gram649_left.bind (run row17503Orientation.signs 8 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a851a8a1985198a69797a491a4619497a175a19381a941a31064a991a8a985a081)) = box17503_5_gram650_run0 := by decide +kernel

private def box17503_5_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram650_run0.bind (run row17503Orientation.signs 8 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a851a8a1985198a69797a491a4619497a1))).map Grid.toRows)
private def box17503_5_gram650_run8 : Option (Grid 11) := box17503_5_gram650_run8Rows.map Grid.ofRows
private theorem box17503_5_gram650_run8_eq : (box17503_5_gram650_run0.bind (run row17503Orientation.signs 8 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a851a8a1985198a69797a491a4619497a1)) = box17503_5_gram650_run8 := by decide +kernel

private def box17503_5_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram650_run8.bind (run row17503Orientation.signs 8 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a8))).map Grid.toRows)
private def box17503_5_gram650_run16 : Option (Grid 11) := box17503_5_gram650_run16Rows.map Grid.ofRows
private theorem box17503_5_gram650_run16_eq : (box17503_5_gram650_run8.bind (run row17503Orientation.signs 8 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a8)) = box17503_5_gram650_run16 := by decide +kernel

private def box17503_5_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram650_run16.bind (run row17503Orientation.signs 8 0x907670939052605297a192a193816571a251))).map Grid.toRows)
private def box17503_5_gram650_run24 : Option (Grid 11) := box17503_5_gram650_run24Rows.map Grid.ofRows
private theorem box17503_5_gram650_run24_eq : (box17503_5_gram650_run16.bind (run row17503Orientation.signs 8 0x907670939052605297a192a193816571a251)) = box17503_5_gram650_run24 := by decide +kernel

private def box17503_5_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram650_run24.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_5_gram650_run32 : Option (Grid 11) := box17503_5_gram650_run32Rows.map Grid.ofRows
private theorem box17503_5_gram650_run32_eq : (box17503_5_gram650_run24.bind (run row17503Orientation.signs 1 0x9076)) = box17503_5_gram650_run32 := by decide +kernel

private theorem box17503_5_gram650_run : box17503_5_gram649_left.bind (run row17503Orientation.signs 33 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a851a8a1985198a69797a491a4619497a175a19381a941a31064a991a8a985a081) = box17503_5_gram650_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a851a8a1985198a69797a491a4619497a175a19381a941a31064a991a8a985a081 box17503_5_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a851a8a1985198a69797a491a4619497a1 box17503_5_gram650_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a8 box17503_5_gram650_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x907670939052605297a192a193816571a251 box17503_5_gram650_run24_eq (box17503_5_gram650_run32_eq))))

def box17503_5_gram650 : Tree 11 := .close 33 0x907670939052605297a192a193816571a251a94190315031a21081a961a995a853a851a8a1985198a69797a491a4619497a175a19381a941a31064a991a8a985a081
private theorem box17503_5_gram650_checked : box17503_5_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram649_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram650_run (by decide +kernel)

private def box17503_5_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram649_right.bind (run row17503Orientation.signs 8 0x905292a1a251903121305198329592a1938195a891a4a94153a891a850a8a985))).map Grid.toRows)
private def box17503_5_gram651_run0 : Option (Grid 11) := box17503_5_gram651_run0Rows.map Grid.ofRows
private theorem box17503_5_gram651_run0_eq : (box17503_5_gram649_right.bind (run row17503Orientation.signs 8 0x905292a1a251903121305198329592a1938195a891a4a94153a891a850a8a985)) = box17503_5_gram651_run0 := by decide +kernel

private def box17503_5_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram651_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903121305198329592a1))).map Grid.toRows)
private def box17503_5_gram651_run8 : Option (Grid 11) := box17503_5_gram651_run8Rows.map Grid.ofRows
private theorem box17503_5_gram651_run8_eq : (box17503_5_gram651_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903121305198329592a1)) = box17503_5_gram651_run8 := by decide +kernel

private theorem box17503_5_gram651_run : box17503_5_gram649_right.bind (run row17503Orientation.signs 16 0x905292a1a251903121305198329592a1938195a891a4a94153a891a850a8a985) = box17503_5_gram651_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292a1a251903121305198329592a1938195a891a4a94153a891a850a8a985 box17503_5_gram651_run0_eq (box17503_5_gram651_run8_eq)

def box17503_5_gram651 : Tree 11 := .close 16 0x905292a1a251903121305198329592a1938195a891a4a94153a891a850a8a985
private theorem box17503_5_gram651_checked : box17503_5_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram649_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram651_run (by decide +kernel)

def box17503_5_gram649 : Tree 11 := .split 1 0x74a1 8 10 (-107421595418692) box17503_5_gram650 box17503_5_gram651
private theorem box17503_5_gram649_checked : box17503_5_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram648_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram649_run box17503_5_gram649_left_eq box17503_5_gram649_right_eq box17503_5_gram650_checked box17503_5_gram651_checked

private def box17503_5_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram648_right.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3a251215064a995a853a851989381a941a31091a850a891a451a484a140a1a081))).map Grid.toRows)
private def box17503_5_gram652_run0 : Option (Grid 11) := box17503_5_gram652_run0Rows.map Grid.ofRows
private theorem box17503_5_gram652_run0_eq : (box17503_5_gram648_right.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3a251215064a995a853a851989381a941a31091a850a891a451a484a140a1a081)) = box17503_5_gram652_run0 := by decide +kernel

private def box17503_5_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram652_run0.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3a251215064a995a853a851989381a941))).map Grid.toRows)
private def box17503_5_gram652_run8 : Option (Grid 11) := box17503_5_gram652_run8Rows.map Grid.ofRows
private theorem box17503_5_gram652_run8_eq : (box17503_5_gram652_run0.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3a251215064a995a853a851989381a941)) = box17503_5_gram652_run8 := by decide +kernel

private def box17503_5_gram652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram652_run8.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3))).map Grid.toRows)
private def box17503_5_gram652_run16 : Option (Grid 11) := box17503_5_gram652_run16Rows.map Grid.ofRows
private theorem box17503_5_gram652_run16_eq : (box17503_5_gram652_run8.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3)) = box17503_5_gram652_run16 := by decide +kernel

private def box17503_5_gram652_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram652_run16.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a942968295))).map Grid.toRows)
private def box17503_5_gram652_run24 : Option (Grid 11) := box17503_5_gram652_run24Rows.map Grid.ofRows
private theorem box17503_5_gram652_run24_eq : (box17503_5_gram652_run16.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a942968295)) = box17503_5_gram652_run24 := by decide +kernel

private def box17503_5_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram652_run24.bind (run row17503Orientation.signs 2 0xa291a251))).map Grid.toRows)
private def box17503_5_gram652_run32 : Option (Grid 11) := box17503_5_gram652_run32Rows.map Grid.ofRows
private theorem box17503_5_gram652_run32_eq : (box17503_5_gram652_run24.bind (run row17503Orientation.signs 2 0xa291a251)) = box17503_5_gram652_run32 := by decide +kernel

private theorem box17503_5_gram652_run : box17503_5_gram648_right.bind (run row17503Orientation.signs 34 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3a251215064a995a853a851989381a941a31091a850a891a451a484a140a1a081) = box17503_5_gram652_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3a251215064a995a853a851989381a941a31091a850a891a451a484a140a1a081 box17503_5_gram652_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3a251215064a995a853a851989381a941 box17503_5_gram652_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3 box17503_5_gram652_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a251a241924142802130321032a942968295 box17503_5_gram652_run24_eq (box17503_5_gram652_run32_eq))))

def box17503_5_gram652 : Tree 11 := .close 34 0xa291a251a241924142802130321032a94296829592a1a2514251213032105198329592a3a251215064a995a853a851989381a941a31091a850a891a451a484a140a1a081
private theorem box17503_5_gram652_checked : box17503_5_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram648_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram652_run (by decide +kernel)

def box17503_5_gram648 : Tree 11 := .split 20 0xa985745195a8954354a1503153a8519895a393814381a941a31075a891a887a184a1a08184318031 1 10 (132957403678015) box17503_5_gram649 box17503_5_gram652
private theorem box17503_5_gram648_checked : box17503_5_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram636_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram648_run box17503_5_gram648_left_eq box17503_5_gram648_right_eq box17503_5_gram649_checked box17503_5_gram652_checked

def box17503_5_gram636 : Tree 11 := .split 1 0x53a8 1 8 (172069478299726) box17503_5_gram637 box17503_5_gram648
private theorem box17503_5_gram636_checked : box17503_5_gram636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram628_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram636_run box17503_5_gram636_left_eq box17503_5_gram636_right_eq box17503_5_gram637_checked box17503_5_gram648_checked

def box17503_5_gram628 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-120189499548354) box17503_5_gram629 box17503_5_gram636
theorem box17503_5_gram628_checked : box17503_5_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram578_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram628_run box17503_5_gram628_left_eq box17503_5_gram628_right_eq box17503_5_gram629_checked box17503_5_gram636_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
