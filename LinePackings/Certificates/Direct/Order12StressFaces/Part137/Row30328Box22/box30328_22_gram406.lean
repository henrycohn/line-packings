module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram405_left.bind (run row30328Orientation.signs 5 0xa0b5b2a5b0a5ba75b075))).map Grid.toRows)
private def box30328_22_gram406_run0 : Option (Grid 12) := box30328_22_gram406_run0Rows.map Grid.ofRows
private theorem box30328_22_gram406_run0_eq : (box30328_22_gram405_left.bind (run row30328Orientation.signs 5 0xa0b5b2a5b0a5ba75b075)) = box30328_22_gram406_run0 := by decide +kernel

private theorem box30328_22_gram406_run : box30328_22_gram405_left.bind (run row30328Orientation.signs 5 0xa0b5b2a5b0a5ba75b075) = box30328_22_gram406_run0 :=
  box30328_22_gram406_run0_eq

private def box30328_22_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram406_run0 0 0 0 5 (196627619464293) false).map Grid.toRows)
private def box30328_22_gram406_left : Option (Grid 12) := box30328_22_gram406_leftRows.map Grid.ofRows
private theorem box30328_22_gram406_left_eq : splitChild? row30328Orientation.signs box30328_22_gram406_run0 0 0 0 5 (196627619464293) false = box30328_22_gram406_left := by decide +kernel

private def box30328_22_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram406_run0 0 0 0 5 (196627619464293) true).map Grid.toRows)
private def box30328_22_gram406_right : Option (Grid 12) := box30328_22_gram406_rightRows.map Grid.ofRows
private theorem box30328_22_gram406_right_eq : splitChild? row30328Orientation.signs box30328_22_gram406_run0 0 0 0 5 (196627619464293) true = box30328_22_gram406_right := by decide +kernel

private def box30328_22_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram406_left.bind (run row30328Orientation.signs 19 0x6072725172b571a56372a1b0b2a0327072b5b052a051a1b0b2a0a0b5b052b2a0725071502150))).map Grid.toRows)
private def box30328_22_gram407_run0 : Option (Grid 12) := box30328_22_gram407_run0Rows.map Grid.ofRows
private theorem box30328_22_gram407_run0_eq : (box30328_22_gram406_left.bind (run row30328Orientation.signs 19 0x6072725172b571a56372a1b0b2a0327072b5b052a051a1b0b2a0a0b5b052b2a0725071502150)) = box30328_22_gram407_run0 := by decide +kernel

private theorem box30328_22_gram407_run : box30328_22_gram406_left.bind (run row30328Orientation.signs 19 0x6072725172b571a56372a1b0b2a0327072b5b052a051a1b0b2a0a0b5b052b2a0725071502150) = box30328_22_gram407_run0 :=
  box30328_22_gram407_run0_eq

private def box30328_22_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram407_run0 0 0 0 7 (82539853424829) false).map Grid.toRows)
private def box30328_22_gram407_left : Option (Grid 12) := box30328_22_gram407_leftRows.map Grid.ofRows
private theorem box30328_22_gram407_left_eq : splitChild? row30328Orientation.signs box30328_22_gram407_run0 0 0 0 7 (82539853424829) false = box30328_22_gram407_left := by decide +kernel

private def box30328_22_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram407_run0 0 0 0 7 (82539853424829) true).map Grid.toRows)
private def box30328_22_gram407_right : Option (Grid 12) := box30328_22_gram407_rightRows.map Grid.ofRows
private theorem box30328_22_gram407_right_eq : splitChild? row30328Orientation.signs box30328_22_gram407_run0 0 0 0 7 (82539853424829) true = box30328_22_gram407_right := by decide +kernel

private def box30328_22_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram407_left.bind (run row30328Orientation.signs 2 0xa0516370))).map Grid.toRows)
private def box30328_22_gram408_run0 : Option (Grid 12) := box30328_22_gram408_run0Rows.map Grid.ofRows
private theorem box30328_22_gram408_run0_eq : (box30328_22_gram407_left.bind (run row30328Orientation.signs 2 0xa0516370)) = box30328_22_gram408_run0 := by decide +kernel

private theorem box30328_22_gram408_run : box30328_22_gram407_left.bind (run row30328Orientation.signs 2 0xa0516370) = box30328_22_gram408_run0 :=
  box30328_22_gram408_run0_eq

private def box30328_22_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram408_run0 0 0 5 7 (-155810546406538) false).map Grid.toRows)
private def box30328_22_gram408_left : Option (Grid 12) := box30328_22_gram408_leftRows.map Grid.ofRows
private theorem box30328_22_gram408_left_eq : splitChild? row30328Orientation.signs box30328_22_gram408_run0 0 0 5 7 (-155810546406538) false = box30328_22_gram408_left := by decide +kernel

private def box30328_22_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram408_run0 0 0 5 7 (-155810546406538) true).map Grid.toRows)
private def box30328_22_gram408_right : Option (Grid 12) := box30328_22_gram408_rightRows.map Grid.ofRows
private theorem box30328_22_gram408_right_eq : splitChild? row30328Orientation.signs box30328_22_gram408_run0 0 0 5 7 (-155810546406538) true = box30328_22_gram408_right := by decide +kernel

private def box30328_22_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram408_left.bind (run row30328Orientation.signs 32 0x85638653538285326532531063b882b686738253b3a2657263703270317063b8a2b572b5b3a5ba75b275867382738753a37231726072b3525370327072507150))).map Grid.toRows)
private def box30328_22_gram409_run0 : Option (Grid 12) := box30328_22_gram409_run0Rows.map Grid.ofRows
private theorem box30328_22_gram409_run0_eq : (box30328_22_gram408_left.bind (run row30328Orientation.signs 32 0x85638653538285326532531063b882b686738253b3a2657263703270317063b8a2b572b5b3a5ba75b275867382738753a37231726072b3525370327072507150)) = box30328_22_gram409_run0 := by decide +kernel

private theorem box30328_22_gram409_run : box30328_22_gram408_left.bind (run row30328Orientation.signs 32 0x85638653538285326532531063b882b686738253b3a2657263703270317063b8a2b572b5b3a5ba75b275867382738753a37231726072b3525370327072507150) = box30328_22_gram409_run0 :=
  box30328_22_gram409_run0_eq

def box30328_22_gram409 : Tree 12 := .close 32 0x85638653538285326532531063b882b686738253b3a2657263703270317063b8a2b572b5b3a5ba75b275867382738753a37231726072b3525370327072507150
private theorem box30328_22_gram409_checked : box30328_22_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram408_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram409_run (by decide +kernel)

private def box30328_22_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram408_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586738753607272a0b370b310531063b8a2b5b1a586738753b052b071a051a1b0b2a063703170b3105310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_22_gram410_run0 : Option (Grid 12) := box30328_22_gram410_run0Rows.map Grid.ofRows
private theorem box30328_22_gram410_run0_eq : (box30328_22_gram408_right.bind (run row30328Orientation.signs 32 0x763063b8b3a586738753607272a0b370b310531063b8a2b5b1a586738753b052b071a051a1b0b2a063703170b3105310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_22_gram410_run0 := by decide +kernel

private def box30328_22_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram410_run0.bind (run row30328Orientation.signs 12 0x763063b8b3a586738753607272a0b370b310531063b8a2b5))).map Grid.toRows)
private def box30328_22_gram410_run32 : Option (Grid 12) := box30328_22_gram410_run32Rows.map Grid.ofRows
private theorem box30328_22_gram410_run32_eq : (box30328_22_gram410_run0.bind (run row30328Orientation.signs 12 0x763063b8b3a586738753607272a0b370b310531063b8a2b5)) = box30328_22_gram410_run32 := by decide +kernel

private theorem box30328_22_gram410_run : box30328_22_gram408_right.bind (run row30328Orientation.signs 44 0x763063b8b3a586738753607272a0b370b310531063b8a2b5b1a586738753b052b071a051a1b0b2a063703170b3105310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75) = box30328_22_gram410_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x763063b8b3a586738753607272a0b370b310531063b8a2b5b1a586738753b052b071a051a1b0b2a063703170b3105310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75 box30328_22_gram410_run0_eq (box30328_22_gram410_run32_eq)

def box30328_22_gram410 : Tree 12 := .close 44 0x763063b8b3a586738753607272a0b370b310531063b8a2b5b1a586738753b052b071a051a1b0b2a063703170b3105310a2b5b1a53172a0726072b052b071a051a1b0b2a0327071207210a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_22_gram410_checked : box30328_22_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram408_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram410_run (by decide +kernel)

def box30328_22_gram408 : Tree 12 := .split 2 0xa0516370 5 7 (-155810546406538) box30328_22_gram409 box30328_22_gram410
private theorem box30328_22_gram408_checked : box30328_22_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram407_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram408_run box30328_22_gram408_left_eq box30328_22_gram408_right_eq box30328_22_gram409_checked box30328_22_gram410_checked

private def box30328_22_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram407_right.bind (run row30328Orientation.signs 32 0x807380528760873082b686738073875382538052531063b882b68653825382a08670637031708230652063b8a8b7b3a586738073a8538753657231726072b352b27163705370327072507150))).map Grid.toRows)
private def box30328_22_gram411_run0 : Option (Grid 12) := box30328_22_gram411_run0Rows.map Grid.ofRows
private theorem box30328_22_gram411_run0_eq : (box30328_22_gram407_right.bind (run row30328Orientation.signs 32 0x807380528760873082b686738073875382538052531063b882b68653825382a08670637031708230652063b8a8b7b3a586738073a8538753657231726072b352b27163705370327072507150)) = box30328_22_gram411_run0 := by decide +kernel

private def box30328_22_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram411_run0.bind (run row30328Orientation.signs 6 0x807380528760873082b68673))).map Grid.toRows)
private def box30328_22_gram411_run32 : Option (Grid 12) := box30328_22_gram411_run32Rows.map Grid.ofRows
private theorem box30328_22_gram411_run32_eq : (box30328_22_gram411_run0.bind (run row30328Orientation.signs 6 0x807380528760873082b68673)) = box30328_22_gram411_run32 := by decide +kernel

private theorem box30328_22_gram411_run : box30328_22_gram407_right.bind (run row30328Orientation.signs 38 0x807380528760873082b686738073875382538052531063b882b68653825382a08670637031708230652063b8a8b7b3a586738073a8538753657231726072b352b27163705370327072507150) = box30328_22_gram411_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x807380528760873082b686738073875382538052531063b882b68653825382a08670637031708230652063b8a8b7b3a586738073a8538753657231726072b352b27163705370327072507150 box30328_22_gram411_run0_eq (box30328_22_gram411_run32_eq)

def box30328_22_gram411 : Tree 12 := .close 38 0x807380528760873082b686738073875382538052531063b882b68653825382a08670637031708230652063b8a8b7b3a586738073a8538753657231726072b352b27163705370327072507150
private theorem box30328_22_gram411_checked : box30328_22_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram407_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram411_run (by decide +kernel)

def box30328_22_gram407 : Tree 12 := .split 19 0x6072725172b571a56372a1b0b2a0327072b5b052a051a1b0b2a0a0b5b052b2a0725071502150 0 7 (82539853424829) box30328_22_gram408 box30328_22_gram411
private theorem box30328_22_gram407_checked : box30328_22_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram406_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram407_run box30328_22_gram407_left_eq box30328_22_gram407_right_eq box30328_22_gram408_checked box30328_22_gram411_checked

private def box30328_22_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram406_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram412_run0 : Option (Grid 12) := box30328_22_gram412_run0Rows.map Grid.ofRows
private theorem box30328_22_gram412_run0_eq : (box30328_22_gram406_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram412_run0 := by decide +kernel

private theorem box30328_22_gram412_run : box30328_22_gram406_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram412_run0 :=
  box30328_22_gram412_run0_eq

def box30328_22_gram412 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram412_checked : box30328_22_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram406_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram412_run (by decide +kernel)

def box30328_22_gram406 : Tree 12 := .split 5 0xa0b5b2a5b0a5ba75b075 0 5 (196627619464293) box30328_22_gram407 box30328_22_gram412
theorem box30328_22_gram406_checked : box30328_22_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram405_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram406_run box30328_22_gram406_left_eq box30328_22_gram406_right_eq box30328_22_gram407_checked box30328_22_gram412_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
