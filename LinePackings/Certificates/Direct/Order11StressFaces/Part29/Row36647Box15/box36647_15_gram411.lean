module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram211_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_15_gram411_run0 : Option (Grid 11) := box36647_15_gram411_run0Rows.map Grid.ofRows
private theorem box36647_15_gram411_run0_eq : (box36647_15_gram211_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_15_gram411_run0 := by decide +kernel

private theorem box36647_15_gram411_run : box36647_15_gram211_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_15_gram411_run0 :=
  box36647_15_gram411_run0_eq

private def box36647_15_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram411_run0 0 0 5 6 (53751889668118) false).map Grid.toRows)
private def box36647_15_gram411_left : Option (Grid 11) := box36647_15_gram411_leftRows.map Grid.ofRows
private theorem box36647_15_gram411_left_eq : splitChild? row36647Orientation.signs box36647_15_gram411_run0 0 0 5 6 (53751889668118) false = box36647_15_gram411_left := by decide +kernel

private def box36647_15_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram411_run0 0 0 5 6 (53751889668118) true).map Grid.toRows)
private def box36647_15_gram411_right : Option (Grid 11) := box36647_15_gram411_rightRows.map Grid.ofRows
private theorem box36647_15_gram411_right_eq : splitChild? row36647Orientation.signs box36647_15_gram411_run0 0 0 5 6 (53751889668118) true = box36647_15_gram411_right := by decide +kernel

private def box36647_15_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram411_left.bind (run row36647Orientation.signs 8 0x6154546264524251654121a66194915454616451426561949564915465a25461a26561949564915465a25461a2656194915465a242a661a5a465a2659564))).map Grid.toRows)
private def box36647_15_gram412_run0 : Option (Grid 11) := box36647_15_gram412_run0Rows.map Grid.ofRows
private theorem box36647_15_gram412_run0_eq : (box36647_15_gram411_left.bind (run row36647Orientation.signs 8 0x6154546264524251654121a66194915454616451426561949564915465a25461a26561949564915465a25461a2656194915465a242a661a5a465a2659564)) = box36647_15_gram412_run0 := by decide +kernel

private def box36647_15_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram412_run0.bind (run row36647Orientation.signs 8 0x6154546264524251654121a66194915454616451426561949564915465a25461a26561949564915465a25461a265))).map Grid.toRows)
private def box36647_15_gram412_run8 : Option (Grid 11) := box36647_15_gram412_run8Rows.map Grid.ofRows
private theorem box36647_15_gram412_run8_eq : (box36647_15_gram412_run0.bind (run row36647Orientation.signs 8 0x6154546264524251654121a66194915454616451426561949564915465a25461a26561949564915465a25461a265)) = box36647_15_gram412_run8 := by decide +kernel

private def box36647_15_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram412_run8.bind (run row36647Orientation.signs 8 0x6154546264524251654121a66194915454616451426561949564915465a2))).map Grid.toRows)
private def box36647_15_gram412_run16 : Option (Grid 11) := box36647_15_gram412_run16Rows.map Grid.ofRows
private theorem box36647_15_gram412_run16_eq : (box36647_15_gram412_run8.bind (run row36647Orientation.signs 8 0x6154546264524251654121a66194915454616451426561949564915465a2)) = box36647_15_gram412_run16 := by decide +kernel

private def box36647_15_gram412_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram412_run16.bind (run row36647Orientation.signs 7 0x6154546264524251654121a66194))).map Grid.toRows)
private def box36647_15_gram412_run24 : Option (Grid 11) := box36647_15_gram412_run24Rows.map Grid.ofRows
private theorem box36647_15_gram412_run24_eq : (box36647_15_gram412_run16.bind (run row36647Orientation.signs 7 0x6154546264524251654121a66194)) = box36647_15_gram412_run24 := by decide +kernel

private theorem box36647_15_gram412_run : box36647_15_gram411_left.bind (run row36647Orientation.signs 31 0x6154546264524251654121a66194915454616451426561949564915465a25461a26561949564915465a25461a2656194915465a242a661a5a465a2659564) = box36647_15_gram412_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x6154546264524251654121a66194915454616451426561949564915465a25461a26561949564915465a25461a2656194915465a242a661a5a465a2659564 box36647_15_gram412_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x6154546264524251654121a66194915454616451426561949564915465a25461a26561949564915465a25461a265 box36647_15_gram412_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x6154546264524251654121a66194915454616451426561949564915465a2 box36647_15_gram412_run16_eq (box36647_15_gram412_run24_eq)))

def box36647_15_gram412 : Tree 11 := .close 31 0x6154546264524251654121a66194915454616451426561949564915465a25461a26561949564915465a25461a2656194915465a242a661a5a465a2659564
private theorem box36647_15_gram412_checked : box36647_15_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram411_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram412_run (by decide +kernel)

private theorem box36647_15_gram413_run : box36647_15_gram411_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram411_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram411_right

private def box36647_15_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram411_right 0 0 4 5 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram413_left : Option (Grid 11) := box36647_15_gram413_leftRows.map Grid.ofRows
private theorem box36647_15_gram413_left_eq : splitChild? row36647Orientation.signs box36647_15_gram411_right 0 0 4 5 (78309170554478) false = box36647_15_gram413_left := by decide +kernel

private def box36647_15_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram411_right 0 0 4 5 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram413_right : Option (Grid 11) := box36647_15_gram413_rightRows.map Grid.ofRows
private theorem box36647_15_gram413_right_eq : splitChild? row36647Orientation.signs box36647_15_gram411_right 0 0 4 5 (78309170554478) true = box36647_15_gram413_right := by decide +kernel

private def box36647_15_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram413_left.bind (run row36647Orientation.signs 7 0x425121a6615221a6619491549564))).map Grid.toRows)
private def box36647_15_gram414_run0 : Option (Grid 11) := box36647_15_gram414_run0Rows.map Grid.ofRows
private theorem box36647_15_gram414_run0_eq : (box36647_15_gram413_left.bind (run row36647Orientation.signs 7 0x425121a6615221a6619491549564)) = box36647_15_gram414_run0 := by decide +kernel

private theorem box36647_15_gram414_run : box36647_15_gram413_left.bind (run row36647Orientation.signs 7 0x425121a6615221a6619491549564) = box36647_15_gram414_run0 :=
  box36647_15_gram414_run0_eq

private def box36647_15_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram414_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram414_left : Option (Grid 11) := box36647_15_gram414_leftRows.map Grid.ofRows
private theorem box36647_15_gram414_left_eq : splitChild? row36647Orientation.signs box36647_15_gram414_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram414_left := by decide +kernel

private def box36647_15_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram414_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram414_right : Option (Grid 11) := box36647_15_gram414_rightRows.map Grid.ofRows
private theorem box36647_15_gram414_right_eq : splitChild? row36647Orientation.signs box36647_15_gram414_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram414_right := by decide +kernel

private def box36647_15_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram414_left.bind (run row36647Orientation.signs 8 0x65426451425142656154546261526542425142a621a66194))).map Grid.toRows)
private def box36647_15_gram415_run0 : Option (Grid 11) := box36647_15_gram415_run0Rows.map Grid.ofRows
private theorem box36647_15_gram415_run0_eq : (box36647_15_gram414_left.bind (run row36647Orientation.signs 8 0x65426451425142656154546261526542425142a621a66194)) = box36647_15_gram415_run0 := by decide +kernel

private def box36647_15_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram415_run0.bind (run row36647Orientation.signs 4 0x6542645142514265))).map Grid.toRows)
private def box36647_15_gram415_run8 : Option (Grid 11) := box36647_15_gram415_run8Rows.map Grid.ofRows
private theorem box36647_15_gram415_run8_eq : (box36647_15_gram415_run0.bind (run row36647Orientation.signs 4 0x6542645142514265)) = box36647_15_gram415_run8 := by decide +kernel

private theorem box36647_15_gram415_run : box36647_15_gram414_left.bind (run row36647Orientation.signs 12 0x65426451425142656154546261526542425142a621a66194) = box36647_15_gram415_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x65426451425142656154546261526542425142a621a66194 box36647_15_gram415_run0_eq (box36647_15_gram415_run8_eq)

def box36647_15_gram415 : Tree 11 := .close 12 0x65426451425142656154546261526542425142a621a66194
private theorem box36647_15_gram415_checked : box36647_15_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram414_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram415_run (by decide +kernel)

private def box36647_15_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram414_right.bind (run row36647Orientation.signs 4 0x6154546261526542))).map Grid.toRows)
private def box36647_15_gram416_run0 : Option (Grid 11) := box36647_15_gram416_run0Rows.map Grid.ofRows
private theorem box36647_15_gram416_run0_eq : (box36647_15_gram414_right.bind (run row36647Orientation.signs 4 0x6154546261526542)) = box36647_15_gram416_run0 := by decide +kernel

private theorem box36647_15_gram416_run : box36647_15_gram414_right.bind (run row36647Orientation.signs 4 0x6154546261526542) = box36647_15_gram416_run0 :=
  box36647_15_gram416_run0_eq

def box36647_15_gram416 : Tree 11 := .close 4 0x6154546261526542
private theorem box36647_15_gram416_checked : box36647_15_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram414_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram416_run (by decide +kernel)

def box36647_15_gram414 : Tree 11 := .split 7 0x425121a6615221a6619491549564 4 6 (-127423732327198) box36647_15_gram415 box36647_15_gram416
private theorem box36647_15_gram414_checked : box36647_15_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram413_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram414_run box36647_15_gram414_left_eq box36647_15_gram414_right_eq box36647_15_gram415_checked box36647_15_gram416_checked

private def box36647_15_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram413_right.bind (run row36647Orientation.signs 3 0x91549564a451))).map Grid.toRows)
private def box36647_15_gram417_run0 : Option (Grid 11) := box36647_15_gram417_run0Rows.map Grid.ofRows
private theorem box36647_15_gram417_run0_eq : (box36647_15_gram413_right.bind (run row36647Orientation.signs 3 0x91549564a451)) = box36647_15_gram417_run0 := by decide +kernel

private theorem box36647_15_gram417_run : box36647_15_gram413_right.bind (run row36647Orientation.signs 3 0x91549564a451) = box36647_15_gram417_run0 :=
  box36647_15_gram417_run0_eq

private def box36647_15_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram417_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram417_left : Option (Grid 11) := box36647_15_gram417_leftRows.map Grid.ofRows
private theorem box36647_15_gram417_left_eq : splitChild? row36647Orientation.signs box36647_15_gram417_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram417_left := by decide +kernel

private def box36647_15_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram417_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram417_right : Option (Grid 11) := box36647_15_gram417_rightRows.map Grid.ofRows
private theorem box36647_15_gram417_right_eq : splitChild? row36647Orientation.signs box36647_15_gram417_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram417_right := by decide +kernel

private def box36647_15_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram417_left.bind (run row36647Orientation.signs 8 0x54626542425121a661949154615242a69564))).map Grid.toRows)
private def box36647_15_gram418_run0 : Option (Grid 11) := box36647_15_gram418_run0Rows.map Grid.ofRows
private theorem box36647_15_gram418_run0_eq : (box36647_15_gram417_left.bind (run row36647Orientation.signs 8 0x54626542425121a661949154615242a69564)) = box36647_15_gram418_run0 := by decide +kernel

private def box36647_15_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram418_run0.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_15_gram418_run8 : Option (Grid 11) := box36647_15_gram418_run8Rows.map Grid.ofRows
private theorem box36647_15_gram418_run8_eq : (box36647_15_gram418_run0.bind (run row36647Orientation.signs 1 0x5462)) = box36647_15_gram418_run8 := by decide +kernel

private theorem box36647_15_gram418_run : box36647_15_gram417_left.bind (run row36647Orientation.signs 9 0x54626542425121a661949154615242a69564) = box36647_15_gram418_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x54626542425121a661949154615242a69564 box36647_15_gram418_run0_eq (box36647_15_gram418_run8_eq)

def box36647_15_gram418 : Tree 11 := .close 9 0x54626542425121a661949154615242a69564
private theorem box36647_15_gram418_checked : box36647_15_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram417_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram418_run (by decide +kernel)

private def box36647_15_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram417_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a661946152))).map Grid.toRows)
private def box36647_15_gram419_run0 : Option (Grid 11) := box36647_15_gram419_run0Rows.map Grid.ofRows
private theorem box36647_15_gram419_run0_eq : (box36647_15_gram417_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a661946152)) = box36647_15_gram419_run0 := by decide +kernel

private theorem box36647_15_gram419_run : box36647_15_gram417_right.bind (run row36647Orientation.signs 7 0x54626542425142a621a661946152) = box36647_15_gram419_run0 :=
  box36647_15_gram419_run0_eq

def box36647_15_gram419 : Tree 11 := .close 7 0x54626542425142a621a661946152
private theorem box36647_15_gram419_checked : box36647_15_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram417_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram419_run (by decide +kernel)

def box36647_15_gram417 : Tree 11 := .split 3 0x91549564a451 4 6 (-127423732327198) box36647_15_gram418 box36647_15_gram419
private theorem box36647_15_gram417_checked : box36647_15_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram413_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram417_run box36647_15_gram417_left_eq box36647_15_gram417_right_eq box36647_15_gram418_checked box36647_15_gram419_checked

def box36647_15_gram413 : Tree 11 := .split 0 0x0 4 5 (78309170554478) box36647_15_gram414 box36647_15_gram417
private theorem box36647_15_gram413_checked : box36647_15_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram411_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram413_run box36647_15_gram413_left_eq box36647_15_gram413_right_eq box36647_15_gram414_checked box36647_15_gram417_checked

def box36647_15_gram411 : Tree 11 := .split 1 0x42a6 5 6 (53751889668118) box36647_15_gram412 box36647_15_gram413
theorem box36647_15_gram411_checked : box36647_15_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram211_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram411_run box36647_15_gram411_left_eq box36647_15_gram411_right_eq box36647_15_gram412_checked box36647_15_gram413_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
