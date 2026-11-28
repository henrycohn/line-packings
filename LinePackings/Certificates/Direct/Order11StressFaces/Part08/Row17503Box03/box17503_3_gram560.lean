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
private def box17503_3_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram512_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_3_gram560_run0 : Option (Grid 11) := box17503_3_gram560_run0Rows.map Grid.ofRows
private theorem box17503_3_gram560_run0_eq : (box17503_3_gram512_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_3_gram560_run0 := by decide +kernel

private theorem box17503_3_gram560_run : box17503_3_gram512_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_3_gram560_run0 :=
  box17503_3_gram560_run0_eq

private def box17503_3_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram560_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
private def box17503_3_gram560_left : Option (Grid 11) := box17503_3_gram560_leftRows.map Grid.ofRows
private theorem box17503_3_gram560_left_eq : splitChild? row17503Orientation.signs box17503_3_gram560_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram560_left := by decide +kernel

private def box17503_3_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram560_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
private def box17503_3_gram560_right : Option (Grid 11) := box17503_3_gram560_rightRows.map Grid.ofRows
private theorem box17503_3_gram560_right_eq : splitChild? row17503Orientation.signs box17503_3_gram560_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram560_right := by decide +kernel

private def box17503_3_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram560_left.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_3_gram561_run0 : Option (Grid 11) := box17503_3_gram561_run0Rows.map Grid.ofRows
private theorem box17503_3_gram561_run0_eq : (box17503_3_gram560_left.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_3_gram561_run0 := by decide +kernel

private theorem box17503_3_gram561_run : box17503_3_gram560_left.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_3_gram561_run0 :=
  box17503_3_gram561_run0_eq

private def box17503_3_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram561_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram561_left : Option (Grid 11) := box17503_3_gram561_leftRows.map Grid.ofRows
private theorem box17503_3_gram561_left_eq : splitChild? row17503Orientation.signs box17503_3_gram561_run0 0 0 1 8 (171043600849265) false = box17503_3_gram561_left := by decide +kernel

private def box17503_3_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram561_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram561_right : Option (Grid 11) := box17503_3_gram561_rightRows.map Grid.ofRows
private theorem box17503_3_gram561_right_eq : splitChild? row17503Orientation.signs box17503_3_gram561_run0 0 0 1 8 (171043600849265) true = box17503_3_gram561_right := by decide +kernel

private def box17503_3_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram561_left.bind (run row17503Orientation.signs 8 0x53a851984381a37175a884a193818031))).map Grid.toRows)
private def box17503_3_gram562_run0 : Option (Grid 11) := box17503_3_gram562_run0Rows.map Grid.ofRows
private theorem box17503_3_gram562_run0_eq : (box17503_3_gram561_left.bind (run row17503Orientation.signs 8 0x53a851984381a37175a884a193818031)) = box17503_3_gram562_run0 := by decide +kernel

private theorem box17503_3_gram562_run : box17503_3_gram561_left.bind (run row17503Orientation.signs 8 0x53a851984381a37175a884a193818031) = box17503_3_gram562_run0 :=
  box17503_3_gram562_run0_eq

private def box17503_3_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram562_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram562_left : Option (Grid 11) := box17503_3_gram562_leftRows.map Grid.ofRows
private theorem box17503_3_gram562_left_eq : splitChild? row17503Orientation.signs box17503_3_gram562_run0 0 0 1 10 (131618257127873) false = box17503_3_gram562_left := by decide +kernel

private def box17503_3_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram562_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram562_right : Option (Grid 11) := box17503_3_gram562_rightRows.map Grid.ofRows
private theorem box17503_3_gram562_right_eq : splitChild? row17503Orientation.signs box17503_3_gram562_run0 0 0 1 10 (131618257127873) true = box17503_3_gram562_right := by decide +kernel

private def box17503_3_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram562_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198954354a153a85198954375a154a14381a37151987183954387a184a154a1a941))).map Grid.toRows)
private def box17503_3_gram563_run0 : Option (Grid 11) := box17503_3_gram563_run0Rows.map Grid.ofRows
private theorem box17503_3_gram563_run0_eq : (box17503_3_gram562_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198954354a153a85198954375a154a14381a37151987183954387a184a154a1a941)) = box17503_3_gram563_run0 := by decide +kernel

private def box17503_3_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram563_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198954354a153a85198954375a154a14381))).map Grid.toRows)
private def box17503_3_gram563_run8 : Option (Grid 11) := box17503_3_gram563_run8Rows.map Grid.ofRows
private theorem box17503_3_gram563_run8_eq : (box17503_3_gram563_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198954354a153a85198954375a154a14381)) = box17503_3_gram563_run8 := by decide +kernel

private def box17503_3_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram563_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198))).map Grid.toRows)
private def box17503_3_gram563_run16 : Option (Grid 11) := box17503_3_gram563_run16Rows.map Grid.ofRows
private theorem box17503_3_gram563_run16_eq : (box17503_3_gram563_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198)) = box17503_3_gram563_run16 := by decide +kernel

private def box17503_3_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram563_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8))).map Grid.toRows)
private def box17503_3_gram563_run24 : Option (Grid 11) := box17503_3_gram563_run24Rows.map Grid.ofRows
private theorem box17503_3_gram563_run24_eq : (box17503_3_gram563_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8)) = box17503_3_gram563_run24 := by decide +kernel

private def box17503_3_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram563_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_3_gram563_run32 : Option (Grid 11) := box17503_3_gram563_run32Rows.map Grid.ofRows
private theorem box17503_3_gram563_run32_eq : (box17503_3_gram563_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198)) = box17503_3_gram563_run32 := by decide +kernel

private def box17503_3_gram563_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram563_run32.bind (run row17503Orientation.signs 2 0x51989543))).map Grid.toRows)
private def box17503_3_gram563_run40 : Option (Grid 11) := box17503_3_gram563_run40Rows.map Grid.ofRows
private theorem box17503_3_gram563_run40_eq : (box17503_3_gram563_run32.bind (run row17503Orientation.signs 2 0x51989543)) = box17503_3_gram563_run40 := by decide +kernel

private theorem box17503_3_gram563_run : box17503_3_gram562_left.bind (run row17503Orientation.signs 42 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198954354a153a85198954375a154a14381a37151987183954387a184a154a1a941) = box17503_3_gram563_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198954354a153a85198954375a154a14381a37151987183954387a184a154a1a941 box17503_3_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198954354a153a85198954375a154a14381 box17503_3_gram563_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198 box17503_3_gram563_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8 box17503_3_gram563_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x5198954354a15198954354a15198954354a15198 box17503_3_gram563_run32_eq (box17503_3_gram563_run40_eq)))))

private def box17503_3_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram563_run40 0 0 8 10 (-131618257127875) false).map Grid.toRows)
private def box17503_3_gram563_left : Option (Grid 11) := box17503_3_gram563_leftRows.map Grid.ofRows
private theorem box17503_3_gram563_left_eq : splitChild? row17503Orientation.signs box17503_3_gram563_run40 0 0 8 10 (-131618257127875) false = box17503_3_gram563_left := by decide +kernel

private def box17503_3_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram563_run40 0 0 8 10 (-131618257127875) true).map Grid.toRows)
private def box17503_3_gram563_right : Option (Grid 11) := box17503_3_gram563_rightRows.map Grid.ofRows
private theorem box17503_3_gram563_right_eq : splitChild? row17503Orientation.signs box17503_3_gram563_run40 0 0 8 10 (-131618257127875) true = box17503_3_gram563_right := by decide +kernel

private def box17503_3_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram563_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a851a85198a2857183954387a175a154a1))).map Grid.toRows)
private def box17503_3_gram564_run0 : Option (Grid 11) := box17503_3_gram564_run0Rows.map Grid.ofRows
private theorem box17503_3_gram564_run0_eq : (box17503_3_gram563_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a851a85198a2857183954387a175a154a1)) = box17503_3_gram564_run0 := by decide +kernel

private def box17503_3_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram564_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a8))).map Grid.toRows)
private def box17503_3_gram564_run8 : Option (Grid 11) := box17503_3_gram564_run8Rows.map Grid.ofRows
private theorem box17503_3_gram564_run8_eq : (box17503_3_gram564_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a3717251a94191a8)) = box17503_3_gram564_run8 := by decide +kernel

private def box17503_3_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram564_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_3_gram564_run16 : Option (Grid 11) := box17503_3_gram564_run16Rows.map Grid.ofRows
private theorem box17503_3_gram564_run16_eq : (box17503_3_gram564_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_3_gram564_run16 := by decide +kernel

private theorem box17503_3_gram564_run : box17503_3_gram563_left.bind (run row17503Orientation.signs 18 0x312032a921a9927697a19381a3717251a94191a851a85198a2857183954387a175a154a1) = box17503_3_gram564_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9927697a19381a3717251a94191a851a85198a2857183954387a175a154a1 box17503_3_gram564_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9927697a19381a3717251a94191a8 box17503_3_gram564_run8_eq (box17503_3_gram564_run16_eq))

def box17503_3_gram564 : Tree 11 := .close 18 0x312032a921a9927697a19381a3717251a94191a851a85198a2857183954387a175a154a1
private theorem box17503_3_gram564_checked : box17503_3_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram563_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram564_run (by decide +kernel)

private def box17503_3_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram563_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a85198a98591a495a891a851a8a985954375a154a1))).map Grid.toRows)
private def box17503_3_gram565_run0 : Option (Grid 11) := box17503_3_gram565_run0Rows.map Grid.ofRows
private theorem box17503_3_gram565_run0_eq : (box17503_3_gram563_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a85198a98591a495a891a851a8a985954375a154a1)) = box17503_3_gram565_run0 := by decide +kernel

private def box17503_3_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram565_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a85198a985))).map Grid.toRows)
private def box17503_3_gram565_run8 : Option (Grid 11) := box17503_3_gram565_run8Rows.map Grid.ofRows
private theorem box17503_3_gram565_run8_eq : (box17503_3_gram565_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94191a85198a985)) = box17503_3_gram565_run8 := by decide +kernel

private def box17503_3_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram565_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_3_gram565_run16 : Option (Grid 11) := box17503_3_gram565_run16Rows.map Grid.ofRows
private theorem box17503_3_gram565_run16_eq : (box17503_3_gram565_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_3_gram565_run16 := by decide +kernel

private theorem box17503_3_gram565_run : box17503_3_gram563_right.bind (run row17503Orientation.signs 20 0x321032a921a9927697a19381a2517251a94191a85198a98591a495a891a851a8a985954375a154a1) = box17503_3_gram565_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a19381a2517251a94191a85198a98591a495a891a851a8a985954375a154a1 box17503_3_gram565_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a19381a2517251a94191a85198a985 box17503_3_gram565_run8_eq (box17503_3_gram565_run16_eq))

def box17503_3_gram565 : Tree 11 := .close 20 0x321032a921a9927697a19381a2517251a94191a85198a98591a495a891a851a8a985954375a154a1
private theorem box17503_3_gram565_checked : box17503_3_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram563_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram565_run (by decide +kernel)

def box17503_3_gram563 : Tree 11 := .split 42 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954353a8a371718387a171a474a154a174515198954354a153a85198954375a154a14381a37151987183954387a184a154a1a941 8 10 (-131618257127875) box17503_3_gram564 box17503_3_gram565
private theorem box17503_3_gram563_checked : box17503_3_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram562_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram563_run box17503_3_gram563_left_eq box17503_3_gram563_right_eq box17503_3_gram564_checked box17503_3_gram565_checked

private def box17503_3_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram562_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a25164a995a853a8519895a397a19381a941a31091a891a4718387a1a081))).map Grid.toRows)
private def box17503_3_gram566_run0 : Option (Grid 11) := box17503_3_gram566_run0Rows.map Grid.ofRows
private theorem box17503_3_gram566_run0_eq : (box17503_3_gram562_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a25164a995a853a8519895a397a19381a941a31091a891a4718387a1a081)) = box17503_3_gram566_run0 := by decide +kernel

private def box17503_3_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram566_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a25164a995a853a8519895a397a1))).map Grid.toRows)
private def box17503_3_gram566_run8 : Option (Grid 11) := box17503_3_gram566_run8Rows.map Grid.ofRows
private theorem box17503_3_gram566_run8_eq : (box17503_3_gram566_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a25164a995a853a8519895a397a1)) = box17503_3_gram566_run8 := by decide +kernel

private def box17503_3_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram566_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a1))).map Grid.toRows)
private def box17503_3_gram566_run16 : Option (Grid 11) := box17503_3_gram566_run16Rows.map Grid.ofRows
private theorem box17503_3_gram566_run16_eq : (box17503_3_gram566_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a1)) = box17503_3_gram566_run16 := by decide +kernel

private def box17503_3_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram566_run16.bind (run row17503Orientation.signs 4 0x321032a992762176))).map Grid.toRows)
private def box17503_3_gram566_run24 : Option (Grid 11) := box17503_3_gram566_run24Rows.map Grid.ofRows
private theorem box17503_3_gram566_run24_eq : (box17503_3_gram566_run16.bind (run row17503Orientation.signs 4 0x321032a992762176)) = box17503_3_gram566_run24 := by decide +kernel

private theorem box17503_3_gram566_run : box17503_3_gram562_right.bind (run row17503Orientation.signs 28 0x321032a99276217661526571a251725121303295619475a192a1a25164a995a853a8519895a397a19381a941a31091a891a4718387a1a081) = box17503_3_gram566_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a99276217661526571a251725121303295619475a192a1a25164a995a853a8519895a397a19381a941a31091a891a4718387a1a081 box17503_3_gram566_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a99276217661526571a251725121303295619475a192a1a25164a995a853a8519895a397a1 box17503_3_gram566_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a99276217661526571a251725121303295619475a1 box17503_3_gram566_run16_eq (box17503_3_gram566_run24_eq)))

def box17503_3_gram566 : Tree 11 := .close 28 0x321032a99276217661526571a251725121303295619475a192a1a25164a995a853a8519895a397a19381a941a31091a891a4718387a1a081
private theorem box17503_3_gram566_checked : box17503_3_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram562_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram566_run (by decide +kernel)

def box17503_3_gram562 : Tree 11 := .split 8 0x53a851984381a37175a884a193818031 1 10 (131618257127873) box17503_3_gram563 box17503_3_gram566
private theorem box17503_3_gram562_checked : box17503_3_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram561_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram562_run box17503_3_gram562_left_eq box17503_3_gram562_right_eq box17503_3_gram563_checked box17503_3_gram566_checked

private def box17503_3_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram561_right.bind (run row17503Orientation.signs 8 0xa2919281a2717261a25182312130321061a932a8519882a5a194619495a3a94121a0a310a21064a953a891a8a981a3819381a081))).map Grid.toRows)
private def box17503_3_gram567_run0 : Option (Grid 11) := box17503_3_gram567_run0Rows.map Grid.ofRows
private theorem box17503_3_gram567_run0_eq : (box17503_3_gram561_right.bind (run row17503Orientation.signs 8 0xa2919281a2717261a25182312130321061a932a8519882a5a194619495a3a94121a0a310a21064a953a891a8a981a3819381a081)) = box17503_3_gram567_run0 := by decide +kernel

private def box17503_3_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram567_run0.bind (run row17503Orientation.signs 8 0xa2919281a2717261a25182312130321061a932a8519882a5a194619495a3a94121a0a310))).map Grid.toRows)
private def box17503_3_gram567_run8 : Option (Grid 11) := box17503_3_gram567_run8Rows.map Grid.ofRows
private theorem box17503_3_gram567_run8_eq : (box17503_3_gram567_run0.bind (run row17503Orientation.signs 8 0xa2919281a2717261a25182312130321061a932a8519882a5a194619495a3a94121a0a310)) = box17503_3_gram567_run8 := by decide +kernel

private def box17503_3_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram567_run8.bind (run row17503Orientation.signs 8 0xa2919281a2717261a25182312130321061a932a8))).map Grid.toRows)
private def box17503_3_gram567_run16 : Option (Grid 11) := box17503_3_gram567_run16Rows.map Grid.ofRows
private theorem box17503_3_gram567_run16_eq : (box17503_3_gram567_run8.bind (run row17503Orientation.signs 8 0xa2919281a2717261a25182312130321061a932a8)) = box17503_3_gram567_run16 := by decide +kernel

private def box17503_3_gram567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram567_run16.bind (run row17503Orientation.signs 2 0xa2919281))).map Grid.toRows)
private def box17503_3_gram567_run24 : Option (Grid 11) := box17503_3_gram567_run24Rows.map Grid.ofRows
private theorem box17503_3_gram567_run24_eq : (box17503_3_gram567_run16.bind (run row17503Orientation.signs 2 0xa2919281)) = box17503_3_gram567_run24 := by decide +kernel

private theorem box17503_3_gram567_run : box17503_3_gram561_right.bind (run row17503Orientation.signs 26 0xa2919281a2717261a25182312130321061a932a8519882a5a194619495a3a94121a0a310a21064a953a891a8a981a3819381a081) = box17503_3_gram567_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa2919281a2717261a25182312130321061a932a8519882a5a194619495a3a94121a0a310a21064a953a891a8a981a3819381a081 box17503_3_gram567_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa2919281a2717261a25182312130321061a932a8519882a5a194619495a3a94121a0a310 box17503_3_gram567_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa2919281a2717261a25182312130321061a932a8 box17503_3_gram567_run16_eq (box17503_3_gram567_run24_eq)))

def box17503_3_gram567 : Tree 11 := .close 26 0xa2919281a2717261a25182312130321061a932a8519882a5a194619495a3a94121a0a310a21064a953a891a8a981a3819381a081
private theorem box17503_3_gram567_checked : box17503_3_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram561_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram567_run (by decide +kernel)

def box17503_3_gram561 : Tree 11 := .split 2 0x91a8a285 1 8 (171043600849265) box17503_3_gram562 box17503_3_gram567
private theorem box17503_3_gram561_checked : box17503_3_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram560_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram561_run box17503_3_gram561_left_eq box17503_3_gram561_right_eq box17503_3_gram562_checked box17503_3_gram567_checked

private theorem box17503_3_gram568_run : box17503_3_gram560_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram560_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram560_right

private def box17503_3_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram560_right 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram568_left : Option (Grid 11) := box17503_3_gram568_leftRows.map Grid.ofRows
private theorem box17503_3_gram568_left_eq : splitChild? row17503Orientation.signs box17503_3_gram560_right 0 0 1 8 (171043600849265) false = box17503_3_gram568_left := by decide +kernel

private def box17503_3_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram560_right 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram568_right : Option (Grid 11) := box17503_3_gram568_rightRows.map Grid.ofRows
private theorem box17503_3_gram568_right_eq : splitChild? row17503Orientation.signs box17503_3_gram560_right 0 0 1 8 (171043600849265) true = box17503_3_gram568_right := by decide +kernel

private def box17503_3_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram568_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram569_run0 : Option (Grid 11) := box17503_3_gram569_run0Rows.map Grid.ofRows
private theorem box17503_3_gram569_run0_eq : (box17503_3_gram568_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram569_run0 := by decide +kernel

private theorem box17503_3_gram569_run : box17503_3_gram568_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram569_run0 :=
  box17503_3_gram569_run0_eq

private def box17503_3_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram569_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram569_left : Option (Grid 11) := box17503_3_gram569_leftRows.map Grid.ofRows
private theorem box17503_3_gram569_left_eq : splitChild? row17503Orientation.signs box17503_3_gram569_run0 0 0 1 10 (131618257127873) false = box17503_3_gram569_left := by decide +kernel

private def box17503_3_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram569_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram569_right : Option (Grid 11) := box17503_3_gram569_rightRows.map Grid.ofRows
private theorem box17503_3_gram569_right_eq : splitChild? row17503Orientation.signs box17503_3_gram569_run0 0 0 1 10 (131618257127873) true = box17503_3_gram569_right := by decide +kernel

private def box17503_3_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram569_left.bind (run row17503Orientation.signs 2 0x84a1a371))).map Grid.toRows)
private def box17503_3_gram570_run0 : Option (Grid 11) := box17503_3_gram570_run0Rows.map Grid.ofRows
private theorem box17503_3_gram570_run0_eq : (box17503_3_gram569_left.bind (run row17503Orientation.signs 2 0x84a1a371)) = box17503_3_gram570_run0 := by decide +kernel

private theorem box17503_3_gram570_run : box17503_3_gram569_left.bind (run row17503Orientation.signs 2 0x84a1a371) = box17503_3_gram570_run0 :=
  box17503_3_gram570_run0_eq

private def box17503_3_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram570_run0 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram570_left : Option (Grid 11) := box17503_3_gram570_leftRows.map Grid.ofRows
private theorem box17503_3_gram570_left_eq : splitChild? row17503Orientation.signs box17503_3_gram570_run0 0 0 8 10 (-105890682301291) false = box17503_3_gram570_left := by decide +kernel

private def box17503_3_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram570_run0 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram570_right : Option (Grid 11) := box17503_3_gram570_rightRows.map Grid.ofRows
private theorem box17503_3_gram570_right_eq : splitChild? row17503Orientation.signs box17503_3_gram570_run0 0 0 8 10 (-105890682301291) true = box17503_3_gram570_right := by decide +kernel

private def box17503_3_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram570_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1))).map Grid.toRows)
private def box17503_3_gram571_run0 : Option (Grid 11) := box17503_3_gram571_run0Rows.map Grid.ofRows
private theorem box17503_3_gram571_run0_eq : (box17503_3_gram570_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1)) = box17503_3_gram571_run0 := by decide +kernel

private def box17503_3_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram571_run0.bind (run row17503Orientation.signs 6 0x53a8a37171a474a1745175a1))).map Grid.toRows)
private def box17503_3_gram571_run8 : Option (Grid 11) := box17503_3_gram571_run8Rows.map Grid.ofRows
private theorem box17503_3_gram571_run8_eq : (box17503_3_gram571_run0.bind (run row17503Orientation.signs 6 0x53a8a37171a474a1745175a1)) = box17503_3_gram571_run8 := by decide +kernel

private theorem box17503_3_gram571_run : box17503_3_gram570_left.bind (run row17503Orientation.signs 14 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1) = box17503_3_gram571_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1 box17503_3_gram571_run0_eq (box17503_3_gram571_run8_eq)

private def box17503_3_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram571_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram571_left : Option (Grid 11) := box17503_3_gram571_leftRows.map Grid.ofRows
private theorem box17503_3_gram571_left_eq : splitChild? row17503Orientation.signs box17503_3_gram571_run8 0 0 1 8 (158596804176731) false = box17503_3_gram571_left := by decide +kernel

private def box17503_3_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram571_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram571_right : Option (Grid 11) := box17503_3_gram571_rightRows.map Grid.ofRows
private theorem box17503_3_gram571_right_eq : splitChild? row17503Orientation.signs box17503_3_gram571_run8 0 0 1 8 (158596804176731) true = box17503_3_gram571_right := by decide +kernel

private def box17503_3_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram571_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a98591a4a943954375a14381a081a25151a8a985a083954384a1a381938143818031))).map Grid.toRows)
private def box17503_3_gram572_run0 : Option (Grid 11) := box17503_3_gram572_run0Rows.map Grid.ofRows
private theorem box17503_3_gram572_run0_eq : (box17503_3_gram571_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a98591a4a943954375a14381a081a25151a8a985a083954384a1a381938143818031)) = box17503_3_gram572_run0 := by decide +kernel

private def box17503_3_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram572_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a98591a4a943954375a14381a081a25151a8))).map Grid.toRows)
private def box17503_3_gram572_run8 : Option (Grid 11) := box17503_3_gram572_run8Rows.map Grid.ofRows
private theorem box17503_3_gram572_run8_eq : (box17503_3_gram572_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a98591a4a943954375a14381a081a25151a8)) = box17503_3_gram572_run8 := by decide +kernel

private def box17503_3_gram572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram572_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a985))).map Grid.toRows)
private def box17503_3_gram572_run16 : Option (Grid 11) := box17503_3_gram572_run16Rows.map Grid.ofRows
private theorem box17503_3_gram572_run16_eq : (box17503_3_gram572_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a985)) = box17503_3_gram572_run16 := by decide +kernel

private def box17503_3_gram572_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram572_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a28597a4))).map Grid.toRows)
private def box17503_3_gram572_run24 : Option (Grid 11) := box17503_3_gram572_run24Rows.map Grid.ofRows
private theorem box17503_3_gram572_run24_eq : (box17503_3_gram572_run16.bind (run row17503Orientation.signs 6 0x21a7219772969276a28597a4)) = box17503_3_gram572_run24 := by decide +kernel

private theorem box17503_3_gram572_run : box17503_3_gram571_left.bind (run row17503Orientation.signs 30 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a98591a4a943954375a14381a081a25151a8a985a083954384a1a381938143818031) = box17503_3_gram572_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a98591a4a943954375a14381a081a25151a8a985a083954384a1a381938143818031 box17503_3_gram572_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a98591a4a943954375a14381a081a25151a8 box17503_3_gram572_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a985 box17503_3_gram572_run16_eq (box17503_3_gram572_run24_eq)))

def box17503_3_gram572 : Tree 11 := .close 30 0x21a7219772969276a28597a491a4976292a1a251725182a021a0a98591a4a943954375a14381a081a25151a8a985a083954384a1a381938143818031
private theorem box17503_3_gram572_checked : box17503_3_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram571_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram572_run (by decide +kernel)

private def box17503_3_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram571_right.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381a94153a891a851a850a8a9857183954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_3_gram573_run0 : Option (Grid 11) := box17503_3_gram573_run0Rows.map Grid.ofRows
private theorem box17503_3_gram573_run0_eq : (box17503_3_gram571_right.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381a94153a891a851a850a8a9857183954387a184a1a38193814381a08184318031)) = box17503_3_gram573_run0 := by decide +kernel

private def box17503_3_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram573_run0.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381a94153a891a851a850a8a98571839543))).map Grid.toRows)
private def box17503_3_gram573_run8 : Option (Grid 11) := box17503_3_gram573_run8Rows.map Grid.ofRows
private theorem box17503_3_gram573_run8_eq : (box17503_3_gram573_run0.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381a94153a891a851a850a8a98571839543)) = box17503_3_gram573_run8 := by decide +kernel

private def box17503_3_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram573_run8.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381))).map Grid.toRows)
private def box17503_3_gram573_run16 : Option (Grid 11) := box17503_3_gram573_run16Rows.map Grid.ofRows
private theorem box17503_3_gram573_run16_eq : (box17503_3_gram573_run8.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381)) = box17503_3_gram573_run16 := by decide +kernel

private def box17503_3_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram573_run16.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a4))).map Grid.toRows)
private def box17503_3_gram573_run24 : Option (Grid 11) := box17503_3_gram573_run24Rows.map Grid.ofRows
private theorem box17503_3_gram573_run24_eq : (box17503_3_gram573_run16.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a4)) = box17503_3_gram573_run24 := by decide +kernel

private def box17503_3_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram573_run24.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1))).map Grid.toRows)
private def box17503_3_gram573_run32 : Option (Grid 11) := box17503_3_gram573_run32Rows.map Grid.ofRows
private theorem box17503_3_gram573_run32_eq : (box17503_3_gram573_run24.bind (run row17503Orientation.signs 8 0x21a72197a2877296927687a5829591a4976297a175a192a1)) = box17503_3_gram573_run32 := by decide +kernel

private def box17503_3_gram573_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram573_run32.bind (run row17503Orientation.signs 4 0x21a72197a2877296))).map Grid.toRows)
private def box17503_3_gram573_run40 : Option (Grid 11) := box17503_3_gram573_run40Rows.map Grid.ofRows
private theorem box17503_3_gram573_run40_eq : (box17503_3_gram573_run32.bind (run row17503Orientation.signs 4 0x21a72197a2877296)) = box17503_3_gram573_run40 := by decide +kernel

private theorem box17503_3_gram573_run : box17503_3_gram571_right.bind (run row17503Orientation.signs 44 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381a94153a891a851a850a8a9857183954387a184a1a38193814381a08184318031) = box17503_3_gram573_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381a94153a891a851a850a8a9857183954387a184a1a38193814381a08184318031 box17503_3_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381a94153a891a851a850a8a98571839543 box17503_3_gram573_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381 box17503_3_gram573_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a4 box17503_3_gram573_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a72197a2877296927687a5829591a4976297a175a192a1 box17503_3_gram573_run32_eq (box17503_3_gram573_run40_eq)))))

def box17503_3_gram573 : Tree 11 := .close 44 0x21a72197a2877296927687a5829591a4976297a175a192a1a2517251215095a851987296a98597a491a4954375a174a154a192a193814381a94153a891a851a850a8a9857183954387a184a1a38193814381a08184318031
private theorem box17503_3_gram573_checked : box17503_3_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram571_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram573_run (by decide +kernel)

def box17503_3_gram571 : Tree 11 := .split 14 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1 1 8 (158596804176731) box17503_3_gram572 box17503_3_gram573
private theorem box17503_3_gram571_checked : box17503_3_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram570_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram571_run box17503_3_gram571_left_eq box17503_3_gram571_right_eq box17503_3_gram572_checked box17503_3_gram573_checked

private def box17503_3_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram570_right.bind (run row17503Orientation.signs 8 0x53a875a174a1a37171a4745175a154a1a251503175a853a891a851a8a381))).map Grid.toRows)
private def box17503_3_gram574_run0 : Option (Grid 11) := box17503_3_gram574_run0Rows.map Grid.ofRows
private theorem box17503_3_gram574_run0_eq : (box17503_3_gram570_right.bind (run row17503Orientation.signs 8 0x53a875a174a1a37171a4745175a154a1a251503175a853a891a851a8a381)) = box17503_3_gram574_run0 := by decide +kernel

private def box17503_3_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram574_run0.bind (run row17503Orientation.signs 7 0x53a875a174a1a37171a4745175a1))).map Grid.toRows)
private def box17503_3_gram574_run8 : Option (Grid 11) := box17503_3_gram574_run8Rows.map Grid.ofRows
private theorem box17503_3_gram574_run8_eq : (box17503_3_gram574_run0.bind (run row17503Orientation.signs 7 0x53a875a174a1a37171a4745175a1)) = box17503_3_gram574_run8 := by decide +kernel

private theorem box17503_3_gram574_run : box17503_3_gram570_right.bind (run row17503Orientation.signs 15 0x53a875a174a1a37171a4745175a154a1a251503175a853a891a851a8a381) = box17503_3_gram574_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a875a174a1a37171a4745175a154a1a251503175a853a891a851a8a381 box17503_3_gram574_run0_eq (box17503_3_gram574_run8_eq)

private def box17503_3_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram574_run8 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram574_left : Option (Grid 11) := box17503_3_gram574_leftRows.map Grid.ofRows
private theorem box17503_3_gram574_left_eq : splitChild? row17503Orientation.signs box17503_3_gram574_run8 0 0 1 8 (158596804176731) false = box17503_3_gram574_left := by decide +kernel

private def box17503_3_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram574_run8 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram574_right : Option (Grid 11) := box17503_3_gram574_rightRows.map Grid.ofRows
private theorem box17503_3_gram574_right_eq : splitChild? row17503Orientation.signs box17503_3_gram574_run8 0 0 1 8 (158596804176731) true = box17503_3_gram574_right := by decide +kernel

private def box17503_3_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram574_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954354a193814381725182a091a851a8a985954384a193814381a0818031))).map Grid.toRows)
private def box17503_3_gram575_run0 : Option (Grid 11) := box17503_3_gram575_run0Rows.map Grid.ofRows
private theorem box17503_3_gram575_run0_eq : (box17503_3_gram574_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954354a193814381725182a091a851a8a985954384a193814381a0818031)) = box17503_3_gram575_run0 := by decide +kernel

private def box17503_3_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram575_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954354a193814381725182a091a8))).map Grid.toRows)
private def box17503_3_gram575_run8 : Option (Grid 11) := box17503_3_gram575_run8Rows.map Grid.ofRows
private theorem box17503_3_gram575_run8_eq : (box17503_3_gram575_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285928597a491a4954354a193814381725182a091a8)) = box17503_3_gram575_run8 := by decide +kernel

private def box17503_3_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram575_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276a285928597a4))).map Grid.toRows)
private def box17503_3_gram575_run16 : Option (Grid 11) := box17503_3_gram575_run16Rows.map Grid.ofRows
private theorem box17503_3_gram575_run16_eq : (box17503_3_gram575_run8.bind (run row17503Orientation.signs 7 0x21a7219772969276a285928597a4)) = box17503_3_gram575_run16 := by decide +kernel

private theorem box17503_3_gram575_run : box17503_3_gram574_left.bind (run row17503Orientation.signs 23 0x21a7219772969276a285928597a491a4954354a193814381725182a091a851a8a985954384a193814381a0818031) = box17503_3_gram575_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a285928597a491a4954354a193814381725182a091a851a8a985954384a193814381a0818031 box17503_3_gram575_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a285928597a491a4954354a193814381725182a091a8 box17503_3_gram575_run8_eq (box17503_3_gram575_run16_eq))

def box17503_3_gram575 : Tree 11 := .close 23 0x21a7219772969276a285928597a491a4954354a193814381725182a091a851a8a985954384a193814381a0818031
private theorem box17503_3_gram575_checked : box17503_3_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram574_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram575_run (by decide +kernel)

private def box17503_3_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram574_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a94393814381a2517251215091a851a850a8a985954384a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_3_gram576_run0 : Option (Grid 11) := box17503_3_gram576_run0Rows.map Grid.ofRows
private theorem box17503_3_gram576_run0_eq : (box17503_3_gram574_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a94393814381a2517251215091a851a850a8a985954384a1a38193814381a08184318031)) = box17503_3_gram576_run0 := by decide +kernel

private def box17503_3_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram576_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a94393814381a2517251215091a851a850a8a985))).map Grid.toRows)
private def box17503_3_gram576_run8 : Option (Grid 11) := box17503_3_gram576_run8Rows.map Grid.ofRows
private theorem box17503_3_gram576_run8_eq : (box17503_3_gram576_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a94393814381a2517251215091a851a850a8a985)) = box17503_3_gram576_run8 := by decide +kernel

private def box17503_3_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram576_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a9439381))).map Grid.toRows)
private def box17503_3_gram576_run16 : Option (Grid 11) := box17503_3_gram576_run16Rows.map Grid.ofRows
private theorem box17503_3_gram576_run16_eq : (box17503_3_gram576_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a9439381)) = box17503_3_gram576_run16 := by decide +kernel

private theorem box17503_3_gram576_run : box17503_3_gram574_right.bind (run row17503Orientation.signs 24 0x312032a921a9927697a491a4a94393814381a2517251215091a851a850a8a985954384a1a38193814381a08184318031) = box17503_3_gram576_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a9927697a491a4a94393814381a2517251215091a851a850a8a985954384a1a38193814381a08184318031 box17503_3_gram576_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a9927697a491a4a94393814381a2517251215091a851a850a8a985 box17503_3_gram576_run8_eq (box17503_3_gram576_run16_eq))

def box17503_3_gram576 : Tree 11 := .close 24 0x312032a921a9927697a491a4a94393814381a2517251215091a851a850a8a985954384a1a38193814381a08184318031
private theorem box17503_3_gram576_checked : box17503_3_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram574_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram576_run (by decide +kernel)

def box17503_3_gram574 : Tree 11 := .split 15 0x53a875a174a1a37171a4745175a154a1a251503175a853a891a851a8a381 1 8 (158596804176731) box17503_3_gram575 box17503_3_gram576
private theorem box17503_3_gram574_checked : box17503_3_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram570_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram574_run box17503_3_gram574_left_eq box17503_3_gram574_right_eq box17503_3_gram575_checked box17503_3_gram576_checked

def box17503_3_gram570 : Tree 11 := .split 2 0x84a1a371 8 10 (-105890682301291) box17503_3_gram571 box17503_3_gram574
private theorem box17503_3_gram570_checked : box17503_3_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram569_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram570_run box17503_3_gram570_left_eq box17503_3_gram570_right_eq box17503_3_gram571_checked box17503_3_gram574_checked

private def box17503_3_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram569_right.bind (run row17503Orientation.signs 8 0x504354a19381438153a8519891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_3_gram577_run0 : Option (Grid 11) := box17503_3_gram577_run0Rows.map Grid.ofRows
private theorem box17503_3_gram577_run0_eq : (box17503_3_gram569_right.bind (run row17503Orientation.signs 8 0x504354a19381438153a8519891a451a484a140a1a081a371)) = box17503_3_gram577_run0 := by decide +kernel

private def box17503_3_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram577_run0.bind (run row17503Orientation.signs 4 0x504354a193814381))).map Grid.toRows)
private def box17503_3_gram577_run8 : Option (Grid 11) := box17503_3_gram577_run8Rows.map Grid.ofRows
private theorem box17503_3_gram577_run8_eq : (box17503_3_gram577_run0.bind (run row17503Orientation.signs 4 0x504354a193814381)) = box17503_3_gram577_run8 := by decide +kernel

private theorem box17503_3_gram577_run : box17503_3_gram569_right.bind (run row17503Orientation.signs 12 0x504354a19381438153a8519891a451a484a140a1a081a371) = box17503_3_gram577_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x504354a19381438153a8519891a451a484a140a1a081a371 box17503_3_gram577_run0_eq (box17503_3_gram577_run8_eq)

private def box17503_3_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram577_run8 0 0 8 10 (-105890682301291) false).map Grid.toRows)
private def box17503_3_gram577_left : Option (Grid 11) := box17503_3_gram577_leftRows.map Grid.ofRows
private theorem box17503_3_gram577_left_eq : splitChild? row17503Orientation.signs box17503_3_gram577_run8 0 0 8 10 (-105890682301291) false = box17503_3_gram577_left := by decide +kernel

private def box17503_3_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram577_run8 0 0 8 10 (-105890682301291) true).map Grid.toRows)
private def box17503_3_gram577_right : Option (Grid 11) := box17503_3_gram577_rightRows.map Grid.ofRows
private theorem box17503_3_gram577_right_eq : splitChild? row17503Orientation.signs box17503_3_gram577_run8 0 0 8 10 (-105890682301291) true = box17503_3_gram577_right := by decide +kernel

private def box17503_3_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram577_left.bind (run row17503Orientation.signs 8 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985954354a193814381a941903175a853a891a851a850a8a285718387a184a1a381))).map Grid.toRows)
private def box17503_3_gram578_run0 : Option (Grid 11) := box17503_3_gram578_run0Rows.map Grid.ofRows
private theorem box17503_3_gram578_run0_eq : (box17503_3_gram577_left.bind (run row17503Orientation.signs 8 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985954354a193814381a941903175a853a891a851a850a8a285718387a184a1a381)) = box17503_3_gram578_run0 := by decide +kernel

private def box17503_3_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram578_run0.bind (run row17503Orientation.signs 8 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985954354a193814381a941903175a853a8))).map Grid.toRows)
private def box17503_3_gram578_run8 : Option (Grid 11) := box17503_3_gram578_run8Rows.map Grid.ofRows
private theorem box17503_3_gram578_run8_eq : (box17503_3_gram578_run0.bind (run row17503Orientation.signs 8 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985954354a193814381a941903175a853a8)) = box17503_3_gram578_run8 := by decide +kernel

private def box17503_3_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram578_run8.bind (run row17503Orientation.signs 8 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985))).map Grid.toRows)
private def box17503_3_gram578_run16 : Option (Grid 11) := box17503_3_gram578_run16Rows.map Grid.ofRows
private theorem box17503_3_gram578_run16_eq : (box17503_3_gram578_run8.bind (run row17503Orientation.signs 8 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985)) = box17503_3_gram578_run16 := by decide +kernel

private def box17503_3_gram578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram578_run16.bind (run row17503Orientation.signs 8 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198))).map Grid.toRows)
private def box17503_3_gram578_run24 : Option (Grid 11) := box17503_3_gram578_run24Rows.map Grid.ofRows
private theorem box17503_3_gram578_run24_eq : (box17503_3_gram578_run16.bind (run row17503Orientation.signs 8 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198)) = box17503_3_gram578_run24 := by decide +kernel

private def box17503_3_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram578_run24.bind (run row17503Orientation.signs 7 0x82a77296927682a587a3a29397a1))).map Grid.toRows)
private def box17503_3_gram578_run32 : Option (Grid 11) := box17503_3_gram578_run32Rows.map Grid.ofRows
private theorem box17503_3_gram578_run32_eq : (box17503_3_gram578_run24.bind (run row17503Orientation.signs 7 0x82a77296927682a587a3a29397a1)) = box17503_3_gram578_run32 := by decide +kernel

private theorem box17503_3_gram578_run : box17503_3_gram577_left.bind (run row17503Orientation.signs 39 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985954354a193814381a941903175a853a891a851a850a8a285718387a184a1a381) = box17503_3_gram578_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985954354a193814381a941903175a853a891a851a850a8a285718387a184a1a381 box17503_3_gram578_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985954354a193814381a941903175a853a8 box17503_3_gram578_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985 box17503_3_gram578_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198 box17503_3_gram578_run24_eq (box17503_3_gram578_run32_eq))))

def box17503_3_gram578 : Tree 11 := .close 39 0x82a77296927682a587a3a29397a192a1a3919381a2517251a94121505198509891a4905275a192a195a891a8a985954354a193814381a941903175a853a891a851a850a8a285718387a184a1a381
private theorem box17503_3_gram578_checked : box17503_3_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram577_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram578_run (by decide +kernel)

private def box17503_3_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram577_right.bind (run row17503Orientation.signs 8 0x9310905292a19381a251a941903195a8519891a4a94191a8a98591a495a8a9859543938191a4a985954354a19381a94153a891a851a850a8a381))).map Grid.toRows)
private def box17503_3_gram579_run0 : Option (Grid 11) := box17503_3_gram579_run0Rows.map Grid.ofRows
private theorem box17503_3_gram579_run0_eq : (box17503_3_gram577_right.bind (run row17503Orientation.signs 8 0x9310905292a19381a251a941903195a8519891a4a94191a8a98591a495a8a9859543938191a4a985954354a19381a94153a891a851a850a8a381)) = box17503_3_gram579_run0 := by decide +kernel

private def box17503_3_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram579_run0.bind (run row17503Orientation.signs 8 0x9310905292a19381a251a941903195a8519891a4a94191a8a98591a495a8a9859543938191a4a9859543))).map Grid.toRows)
private def box17503_3_gram579_run8 : Option (Grid 11) := box17503_3_gram579_run8Rows.map Grid.ofRows
private theorem box17503_3_gram579_run8_eq : (box17503_3_gram579_run0.bind (run row17503Orientation.signs 8 0x9310905292a19381a251a941903195a8519891a4a94191a8a98591a495a8a9859543938191a4a9859543)) = box17503_3_gram579_run8 := by decide +kernel

private def box17503_3_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram579_run8.bind (run row17503Orientation.signs 8 0x9310905292a19381a251a941903195a8519891a4a94191a8a985))).map Grid.toRows)
private def box17503_3_gram579_run16 : Option (Grid 11) := box17503_3_gram579_run16Rows.map Grid.ofRows
private theorem box17503_3_gram579_run16_eq : (box17503_3_gram579_run8.bind (run row17503Orientation.signs 8 0x9310905292a19381a251a941903195a8519891a4a94191a8a985)) = box17503_3_gram579_run16 := by decide +kernel

private def box17503_3_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram579_run16.bind (run row17503Orientation.signs 5 0x9310905292a19381a251))).map Grid.toRows)
private def box17503_3_gram579_run24 : Option (Grid 11) := box17503_3_gram579_run24Rows.map Grid.ofRows
private theorem box17503_3_gram579_run24_eq : (box17503_3_gram579_run16.bind (run row17503Orientation.signs 5 0x9310905292a19381a251)) = box17503_3_gram579_run24 := by decide +kernel

private theorem box17503_3_gram579_run : box17503_3_gram577_right.bind (run row17503Orientation.signs 29 0x9310905292a19381a251a941903195a8519891a4a94191a8a98591a495a8a9859543938191a4a985954354a19381a94153a891a851a850a8a381) = box17503_3_gram579_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9310905292a19381a251a941903195a8519891a4a94191a8a98591a495a8a9859543938191a4a985954354a19381a94153a891a851a850a8a381 box17503_3_gram579_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9310905292a19381a251a941903195a8519891a4a94191a8a98591a495a8a9859543938191a4a9859543 box17503_3_gram579_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9310905292a19381a251a941903195a8519891a4a94191a8a985 box17503_3_gram579_run16_eq (box17503_3_gram579_run24_eq)))

def box17503_3_gram579 : Tree 11 := .close 29 0x9310905292a19381a251a941903195a8519891a4a94191a8a98591a495a8a9859543938191a4a985954354a19381a94153a891a851a850a8a381
private theorem box17503_3_gram579_checked : box17503_3_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram577_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram579_run (by decide +kernel)

def box17503_3_gram577 : Tree 11 := .split 12 0x504354a19381438153a8519891a451a484a140a1a081a371 8 10 (-105890682301291) box17503_3_gram578 box17503_3_gram579
private theorem box17503_3_gram577_checked : box17503_3_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram569_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram577_run box17503_3_gram577_left_eq box17503_3_gram577_right_eq box17503_3_gram578_checked box17503_3_gram579_checked

def box17503_3_gram569 : Tree 11 := .split 1 0x8031 1 10 (131618257127873) box17503_3_gram570 box17503_3_gram577
private theorem box17503_3_gram569_checked : box17503_3_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram568_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram569_run box17503_3_gram569_left_eq box17503_3_gram569_right_eq box17503_3_gram570_checked box17503_3_gram577_checked

private def box17503_3_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram568_right.bind (run row17503Orientation.signs 8 0x503153a8519893814381a31091a884a1a0818431))).map Grid.toRows)
private def box17503_3_gram580_run0 : Option (Grid 11) := box17503_3_gram580_run0Rows.map Grid.ofRows
private theorem box17503_3_gram580_run0_eq : (box17503_3_gram568_right.bind (run row17503Orientation.signs 8 0x503153a8519893814381a31091a884a1a0818431)) = box17503_3_gram580_run0 := by decide +kernel

private def box17503_3_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram580_run0.bind (run row17503Orientation.signs 2 0x503153a8))).map Grid.toRows)
private def box17503_3_gram580_run8 : Option (Grid 11) := box17503_3_gram580_run8Rows.map Grid.ofRows
private theorem box17503_3_gram580_run8_eq : (box17503_3_gram580_run0.bind (run row17503Orientation.signs 2 0x503153a8)) = box17503_3_gram580_run8 := by decide +kernel

private theorem box17503_3_gram580_run : box17503_3_gram568_right.bind (run row17503Orientation.signs 10 0x503153a8519893814381a31091a884a1a0818431) = box17503_3_gram580_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x503153a8519893814381a31091a884a1a0818431 box17503_3_gram580_run0_eq (box17503_3_gram580_run8_eq)

private def box17503_3_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram580_run8 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram580_left : Option (Grid 11) := box17503_3_gram580_leftRows.map Grid.ofRows
private theorem box17503_3_gram580_left_eq : splitChild? row17503Orientation.signs box17503_3_gram580_run8 0 0 1 10 (131618257127873) false = box17503_3_gram580_left := by decide +kernel

private def box17503_3_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram580_run8 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram580_right : Option (Grid 11) := box17503_3_gram580_rightRows.map Grid.ofRows
private theorem box17503_3_gram580_right_eq : splitChild? row17503Orientation.signs box17503_3_gram580_run8 0 0 1 10 (131618257127873) true = box17503_3_gram580_right := by decide +kernel

private def box17503_3_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram580_left.bind (run row17503Orientation.signs 8 0x905292a1a271a251903121305198509872963295905295a853a897a192a1a3919381a941903191a491a8a98595a8954354a1a941))).map Grid.toRows)
private def box17503_3_gram581_run0 : Option (Grid 11) := box17503_3_gram581_run0Rows.map Grid.ofRows
private theorem box17503_3_gram581_run0_eq : (box17503_3_gram580_left.bind (run row17503Orientation.signs 8 0x905292a1a271a251903121305198509872963295905295a853a897a192a1a3919381a941903191a491a8a98595a8954354a1a941)) = box17503_3_gram581_run0 := by decide +kernel

private def box17503_3_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram581_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a251903121305198509872963295905295a853a897a192a1a3919381a941))).map Grid.toRows)
private def box17503_3_gram581_run8 : Option (Grid 11) := box17503_3_gram581_run8Rows.map Grid.ofRows
private theorem box17503_3_gram581_run8_eq : (box17503_3_gram581_run0.bind (run row17503Orientation.signs 8 0x905292a1a271a251903121305198509872963295905295a853a897a192a1a3919381a941)) = box17503_3_gram581_run8 := by decide +kernel

private def box17503_3_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram581_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a251903121305198509872963295))).map Grid.toRows)
private def box17503_3_gram581_run16 : Option (Grid 11) := box17503_3_gram581_run16Rows.map Grid.ofRows
private theorem box17503_3_gram581_run16_eq : (box17503_3_gram581_run8.bind (run row17503Orientation.signs 8 0x905292a1a271a251903121305198509872963295)) = box17503_3_gram581_run16 := by decide +kernel

private def box17503_3_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram581_run16.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_3_gram581_run24 : Option (Grid 11) := box17503_3_gram581_run24Rows.map Grid.ofRows
private theorem box17503_3_gram581_run24_eq : (box17503_3_gram581_run16.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_3_gram581_run24 := by decide +kernel

private theorem box17503_3_gram581_run : box17503_3_gram580_left.bind (run row17503Orientation.signs 26 0x905292a1a271a251903121305198509872963295905295a853a897a192a1a3919381a941903191a491a8a98595a8954354a1a941) = box17503_3_gram581_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292a1a271a251903121305198509872963295905295a853a897a192a1a3919381a941903191a491a8a98595a8954354a1a941 box17503_3_gram581_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a1a271a251903121305198509872963295905295a853a897a192a1a3919381a941 box17503_3_gram581_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a1a271a251903121305198509872963295 box17503_3_gram581_run16_eq (box17503_3_gram581_run24_eq)))

def box17503_3_gram581 : Tree 11 := .close 26 0x905292a1a271a251903121305198509872963295905295a853a897a192a1a3919381a941903191a491a8a98595a8954354a1a941
private theorem box17503_3_gram581_checked : box17503_3_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram580_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram581_run (by decide +kernel)

private def box17503_3_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram580_right.bind (run row17503Orientation.signs 8 0x905292a1a251903150312130a198329591a492a19381a25195a853a891a85198a985a941a31095a891a891a451a4954354a1a081a941))).map Grid.toRows)
private def box17503_3_gram582_run0 : Option (Grid 11) := box17503_3_gram582_run0Rows.map Grid.ofRows
private theorem box17503_3_gram582_run0_eq : (box17503_3_gram580_right.bind (run row17503Orientation.signs 8 0x905292a1a251903150312130a198329591a492a19381a25195a853a891a85198a985a941a31095a891a891a451a4954354a1a081a941)) = box17503_3_gram582_run0 := by decide +kernel

private def box17503_3_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram582_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903150312130a198329591a492a19381a25195a853a891a85198a985a941a310))).map Grid.toRows)
private def box17503_3_gram582_run8 : Option (Grid 11) := box17503_3_gram582_run8Rows.map Grid.ofRows
private theorem box17503_3_gram582_run8_eq : (box17503_3_gram582_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903150312130a198329591a492a19381a25195a853a891a85198a985a941a310)) = box17503_3_gram582_run8 := by decide +kernel

private def box17503_3_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram582_run8.bind (run row17503Orientation.signs 8 0x905292a1a251903150312130a198329591a492a19381))).map Grid.toRows)
private def box17503_3_gram582_run16 : Option (Grid 11) := box17503_3_gram582_run16Rows.map Grid.ofRows
private theorem box17503_3_gram582_run16_eq : (box17503_3_gram582_run8.bind (run row17503Orientation.signs 8 0x905292a1a251903150312130a198329591a492a19381)) = box17503_3_gram582_run16 := by decide +kernel

private def box17503_3_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram582_run16.bind (run row17503Orientation.signs 3 0x905292a1a251))).map Grid.toRows)
private def box17503_3_gram582_run24 : Option (Grid 11) := box17503_3_gram582_run24Rows.map Grid.ofRows
private theorem box17503_3_gram582_run24_eq : (box17503_3_gram582_run16.bind (run row17503Orientation.signs 3 0x905292a1a251)) = box17503_3_gram582_run24 := by decide +kernel

private theorem box17503_3_gram582_run : box17503_3_gram580_right.bind (run row17503Orientation.signs 27 0x905292a1a251903150312130a198329591a492a19381a25195a853a891a85198a985a941a31095a891a891a451a4954354a1a081a941) = box17503_3_gram582_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292a1a251903150312130a198329591a492a19381a25195a853a891a85198a985a941a31095a891a891a451a4954354a1a081a941 box17503_3_gram582_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a1a251903150312130a198329591a492a19381a25195a853a891a85198a985a941a310 box17503_3_gram582_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a1a251903150312130a198329591a492a19381 box17503_3_gram582_run16_eq (box17503_3_gram582_run24_eq)))

def box17503_3_gram582 : Tree 11 := .close 27 0x905292a1a251903150312130a198329591a492a19381a25195a853a891a85198a985a941a31095a891a891a451a4954354a1a081a941
private theorem box17503_3_gram582_checked : box17503_3_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram580_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram582_run (by decide +kernel)

def box17503_3_gram580 : Tree 11 := .split 10 0x503153a8519893814381a31091a884a1a0818431 1 10 (131618257127873) box17503_3_gram581 box17503_3_gram582
private theorem box17503_3_gram580_checked : box17503_3_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram568_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram580_run box17503_3_gram580_left_eq box17503_3_gram580_right_eq box17503_3_gram581_checked box17503_3_gram582_checked

def box17503_3_gram568 : Tree 11 := .split 0 0x0 1 8 (171043600849265) box17503_3_gram569 box17503_3_gram580
private theorem box17503_3_gram568_checked : box17503_3_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram560_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram568_run box17503_3_gram568_left_eq box17503_3_gram568_right_eq box17503_3_gram569_checked box17503_3_gram580_checked

def box17503_3_gram560 : Tree 11 := .split 2 0x91a451a4 8 10 (-118754469714583) box17503_3_gram561 box17503_3_gram568
theorem box17503_3_gram560_checked : box17503_3_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram512_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram560_run box17503_3_gram560_left_eq box17503_3_gram560_right_eq box17503_3_gram561_checked box17503_3_gram568_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
