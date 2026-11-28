module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box02.Bounds

/-! # Gram checks for row 27516 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram20_left.bind (run row27516Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27516_2_gram21_run0 : Option (Grid 12) := box27516_2_gram21_run0Rows.map Grid.ofRows
private theorem box27516_2_gram21_run0_eq : (box27516_2_gram20_left.bind (run row27516Orientation.signs 1 0x7194)) = box27516_2_gram21_run0 := by decide +kernel

private theorem box27516_2_gram21_run : box27516_2_gram20_left.bind (run row27516Orientation.signs 1 0x7194) = box27516_2_gram21_run0 :=
  box27516_2_gram21_run0_eq

private def box27516_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram21_run0 0 0 5 9 (-59488447740189) false).map Grid.toRows)
private def box27516_2_gram21_left : Option (Grid 12) := box27516_2_gram21_leftRows.map Grid.ofRows
private theorem box27516_2_gram21_left_eq : splitChild? row27516Orientation.signs box27516_2_gram21_run0 0 0 5 9 (-59488447740189) false = box27516_2_gram21_left := by decide +kernel

private def box27516_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram21_run0 0 0 5 9 (-59488447740189) true).map Grid.toRows)
private def box27516_2_gram21_right : Option (Grid 12) := box27516_2_gram21_rightRows.map Grid.ofRows
private theorem box27516_2_gram21_right_eq : splitChild? row27516Orientation.signs box27516_2_gram21_run0 0 0 5 9 (-59488447740189) true = box27516_2_gram21_right := by decide +kernel

private theorem box27516_2_gram22_run : box27516_2_gram21_left.bind (run row27516Orientation.signs 0 0x0) = box27516_2_gram21_left :=
  run_from_zero row27516Orientation.signs 0 box27516_2_gram21_left

private def box27516_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram21_left 0 0 1 9 (85892912510358) false).map Grid.toRows)
private def box27516_2_gram22_left : Option (Grid 12) := box27516_2_gram22_leftRows.map Grid.ofRows
private theorem box27516_2_gram22_left_eq : splitChild? row27516Orientation.signs box27516_2_gram21_left 0 0 1 9 (85892912510358) false = box27516_2_gram22_left := by decide +kernel

private def box27516_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram21_left 0 0 1 9 (85892912510358) true).map Grid.toRows)
private def box27516_2_gram22_right : Option (Grid 12) := box27516_2_gram22_rightRows.map Grid.ofRows
private theorem box27516_2_gram22_right_eq : splitChild? row27516Orientation.signs box27516_2_gram21_left 0 0 1 9 (85892912510358) true = box27516_2_gram22_right := by decide +kernel

private def box27516_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram22_left.bind (run row27516Orientation.signs 21 0x874171906094819370627691849150619031719060949184706276918491403160948193439196419031))).map Grid.toRows)
private def box27516_2_gram23_run0 : Option (Grid 12) := box27516_2_gram23_run0Rows.map Grid.ofRows
private theorem box27516_2_gram23_run0_eq : (box27516_2_gram22_left.bind (run row27516Orientation.signs 21 0x874171906094819370627691849150619031719060949184706276918491403160948193439196419031)) = box27516_2_gram23_run0 := by decide +kernel

private theorem box27516_2_gram23_run : box27516_2_gram22_left.bind (run row27516Orientation.signs 21 0x874171906094819370627691849150619031719060949184706276918491403160948193439196419031) = box27516_2_gram23_run0 :=
  box27516_2_gram23_run0_eq

private def box27516_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram23_run0 0 0 5 9 (-81355906648340) false).map Grid.toRows)
private def box27516_2_gram23_left : Option (Grid 12) := box27516_2_gram23_leftRows.map Grid.ofRows
private theorem box27516_2_gram23_left_eq : splitChild? row27516Orientation.signs box27516_2_gram23_run0 0 0 5 9 (-81355906648340) false = box27516_2_gram23_left := by decide +kernel

private def box27516_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram23_run0 0 0 5 9 (-81355906648340) true).map Grid.toRows)
private def box27516_2_gram23_right : Option (Grid 12) := box27516_2_gram23_rightRows.map Grid.ofRows
private theorem box27516_2_gram23_right_eq : splitChild? row27516Orientation.signs box27516_2_gram23_run0 0 0 5 9 (-81355906648340) true = box27516_2_gram23_right := by decide +kernel

private theorem box27516_2_gram24_run : box27516_2_gram23_left.bind (run row27516Orientation.signs 0 0x0) = box27516_2_gram23_left :=
  run_from_zero row27516Orientation.signs 0 box27516_2_gram23_left

private def box27516_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram23_left 0 0 1 9 (66518613428062) false).map Grid.toRows)
private def box27516_2_gram24_left : Option (Grid 12) := box27516_2_gram24_leftRows.map Grid.ofRows
private theorem box27516_2_gram24_left_eq : splitChild? row27516Orientation.signs box27516_2_gram23_left 0 0 1 9 (66518613428062) false = box27516_2_gram24_left := by decide +kernel

private def box27516_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram23_left 0 0 1 9 (66518613428062) true).map Grid.toRows)
private def box27516_2_gram24_right : Option (Grid 12) := box27516_2_gram24_rightRows.map Grid.ofRows
private theorem box27516_2_gram24_right_eq : splitChild? row27516Orientation.signs box27516_2_gram23_left 0 0 1 9 (66518613428062) true = box27516_2_gram24_right := by decide +kernel

private def box27516_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram24_left.bind (run row27516Orientation.signs 13 0x70a8a095a98585938093a083706276915391a091809150919041))).map Grid.toRows)
private def box27516_2_gram25_run0 : Option (Grid 12) := box27516_2_gram25_run0Rows.map Grid.ofRows
private theorem box27516_2_gram25_run0_eq : (box27516_2_gram24_left.bind (run row27516Orientation.signs 13 0x70a8a095a98585938093a083706276915391a091809150919041)) = box27516_2_gram25_run0 := by decide +kernel

private theorem box27516_2_gram25_run : box27516_2_gram24_left.bind (run row27516Orientation.signs 13 0x70a8a095a98585938093a083706276915391a091809150919041) = box27516_2_gram25_run0 :=
  box27516_2_gram25_run0_eq

def box27516_2_gram25 : Tree 12 := .close 13 0x70a8a095a98585938093a083706276915391a091809150919041
private theorem box27516_2_gram25_checked : box27516_2_gram25.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram25_run (by decide +kernel)

private def box27516_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram24_right.bind (run row27516Orientation.signs 10 0x87a585918741759075a885938193539150919031))).map Grid.toRows)
private def box27516_2_gram26_run0 : Option (Grid 12) := box27516_2_gram26_run0Rows.map Grid.ofRows
private theorem box27516_2_gram26_run0_eq : (box27516_2_gram24_right.bind (run row27516Orientation.signs 10 0x87a585918741759075a885938193539150919031)) = box27516_2_gram26_run0 := by decide +kernel

private theorem box27516_2_gram26_run : box27516_2_gram24_right.bind (run row27516Orientation.signs 10 0x87a585918741759075a885938193539150919031) = box27516_2_gram26_run0 :=
  box27516_2_gram26_run0_eq

def box27516_2_gram26 : Tree 12 := .close 10 0x87a585918741759075a885938193539150919031
private theorem box27516_2_gram26_checked : box27516_2_gram26.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram26_run (by decide +kernel)

def box27516_2_gram24 : Tree 12 := .split 0 0x0 1 9 (66518613428062) box27516_2_gram25 box27516_2_gram26
private theorem box27516_2_gram24_checked : box27516_2_gram24.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram24_run box27516_2_gram24_left_eq box27516_2_gram24_right_eq box27516_2_gram25_checked box27516_2_gram26_checked

private def box27516_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram23_right.bind (run row27516Orientation.signs 9 0x90759074706276917590975075a885935091))).map Grid.toRows)
private def box27516_2_gram27_run0 : Option (Grid 12) := box27516_2_gram27_run0Rows.map Grid.ofRows
private theorem box27516_2_gram27_run0_eq : (box27516_2_gram23_right.bind (run row27516Orientation.signs 9 0x90759074706276917590975075a885935091)) = box27516_2_gram27_run0 := by decide +kernel

private theorem box27516_2_gram27_run : box27516_2_gram23_right.bind (run row27516Orientation.signs 9 0x90759074706276917590975075a885935091) = box27516_2_gram27_run0 :=
  box27516_2_gram27_run0_eq

def box27516_2_gram27 : Tree 12 := .close 9 0x90759074706276917590975075a885935091
private theorem box27516_2_gram27_checked : box27516_2_gram27.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram27_run (by decide +kernel)

def box27516_2_gram23 : Tree 12 := .split 21 0x874171906094819370627691849150619031719060949184706276918491403160948193439196419031 5 9 (-81355906648340) box27516_2_gram24 box27516_2_gram27
private theorem box27516_2_gram23_checked : box27516_2_gram23.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram23_run box27516_2_gram23_left_eq box27516_2_gram23_right_eq box27516_2_gram24_checked box27516_2_gram27_checked

private theorem box27516_2_gram28_run : box27516_2_gram22_right.bind (run row27516Orientation.signs 0 0x0) = box27516_2_gram22_right :=
  run_from_zero row27516Orientation.signs 0 box27516_2_gram22_right

private def box27516_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram22_right 0 0 5 9 (-81355906648340) false).map Grid.toRows)
private def box27516_2_gram28_left : Option (Grid 12) := box27516_2_gram28_leftRows.map Grid.ofRows
private theorem box27516_2_gram28_left_eq : splitChild? row27516Orientation.signs box27516_2_gram22_right 0 0 5 9 (-81355906648340) false = box27516_2_gram28_left := by decide +kernel

private def box27516_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram22_right 0 0 5 9 (-81355906648340) true).map Grid.toRows)
private def box27516_2_gram28_right : Option (Grid 12) := box27516_2_gram28_rightRows.map Grid.ofRows
private theorem box27516_2_gram28_right_eq : splitChild? row27516Orientation.signs box27516_2_gram22_right 0 0 5 9 (-81355906648340) true = box27516_2_gram28_right := by decide +kernel

private def box27516_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram28_left.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_2_gram29_run0 : Option (Grid 12) := box27516_2_gram29_run0Rows.map Grid.ofRows
private theorem box27516_2_gram29_run0_eq : (box27516_2_gram28_left.bind (run row27516Orientation.signs 1 0x8593)) = box27516_2_gram29_run0 := by decide +kernel

private theorem box27516_2_gram29_run : box27516_2_gram28_left.bind (run row27516Orientation.signs 1 0x8593) = box27516_2_gram29_run0 :=
  box27516_2_gram29_run0_eq

private def box27516_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram29_run0 0 0 1 9 (105726792235183) false).map Grid.toRows)
private def box27516_2_gram29_left : Option (Grid 12) := box27516_2_gram29_leftRows.map Grid.ofRows
private theorem box27516_2_gram29_left_eq : splitChild? row27516Orientation.signs box27516_2_gram29_run0 0 0 1 9 (105726792235183) false = box27516_2_gram29_left := by decide +kernel

private def box27516_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram29_run0 0 0 1 9 (105726792235183) true).map Grid.toRows)
private def box27516_2_gram29_right : Option (Grid 12) := box27516_2_gram29_rightRows.map Grid.ofRows
private theorem box27516_2_gram29_right_eq : splitChild? row27516Orientation.signs box27516_2_gram29_run0 0 0 1 9 (105726792235183) true = box27516_2_gram29_right := by decide +kernel

private def box27516_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram29_left.bind (run row27516Orientation.signs 13 0x7062769160948491809140318193a08343918091509196419031))).map Grid.toRows)
private def box27516_2_gram30_run0 : Option (Grid 12) := box27516_2_gram30_run0Rows.map Grid.ofRows
private theorem box27516_2_gram30_run0_eq : (box27516_2_gram29_left.bind (run row27516Orientation.signs 13 0x7062769160948491809140318193a08343918091509196419031)) = box27516_2_gram30_run0 := by decide +kernel

private theorem box27516_2_gram30_run : box27516_2_gram29_left.bind (run row27516Orientation.signs 13 0x7062769160948491809140318193a08343918091509196419031) = box27516_2_gram30_run0 :=
  box27516_2_gram30_run0_eq

private def box27516_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram30_run0 0 0 5 9 (-92289636102416) false).map Grid.toRows)
private def box27516_2_gram30_left : Option (Grid 12) := box27516_2_gram30_leftRows.map Grid.ofRows
private theorem box27516_2_gram30_left_eq : splitChild? row27516Orientation.signs box27516_2_gram30_run0 0 0 5 9 (-92289636102416) false = box27516_2_gram30_left := by decide +kernel

private def box27516_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram30_run0 0 0 5 9 (-92289636102416) true).map Grid.toRows)
private def box27516_2_gram30_right : Option (Grid 12) := box27516_2_gram30_rightRows.map Grid.ofRows
private theorem box27516_2_gram30_right_eq : splitChild? row27516Orientation.signs box27516_2_gram30_run0 0 0 5 9 (-92289636102416) true = box27516_2_gram30_right := by decide +kernel

private def box27516_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram30_left.bind (run row27516Orientation.signs 15 0x706276917190974070627691719097407062769171908593706276917190))).map Grid.toRows)
private def box27516_2_gram31_run0 : Option (Grid 12) := box27516_2_gram31_run0Rows.map Grid.ofRows
private theorem box27516_2_gram31_run0_eq : (box27516_2_gram30_left.bind (run row27516Orientation.signs 15 0x706276917190974070627691719097407062769171908593706276917190)) = box27516_2_gram31_run0 := by decide +kernel

private theorem box27516_2_gram31_run : box27516_2_gram30_left.bind (run row27516Orientation.signs 15 0x706276917190974070627691719097407062769171908593706276917190) = box27516_2_gram31_run0 :=
  box27516_2_gram31_run0_eq

private def box27516_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram31_run0 0 0 1 9 (95809852372770) false).map Grid.toRows)
private def box27516_2_gram31_left : Option (Grid 12) := box27516_2_gram31_leftRows.map Grid.ofRows
private theorem box27516_2_gram31_left_eq : splitChild? row27516Orientation.signs box27516_2_gram31_run0 0 0 1 9 (95809852372770) false = box27516_2_gram31_left := by decide +kernel

private def box27516_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram31_run0 0 0 1 9 (95809852372770) true).map Grid.toRows)
private def box27516_2_gram31_right : Option (Grid 12) := box27516_2_gram31_rightRows.map Grid.ofRows
private theorem box27516_2_gram31_right_eq : splitChild? row27516Orientation.signs box27516_2_gram31_run0 0 0 1 9 (95809852372770) true = box27516_2_gram31_right := by decide +kernel

private def box27516_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram31_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a98585935391509187419031))).map Grid.toRows)
private def box27516_2_gram32_run0 : Option (Grid 12) := box27516_2_gram32_run0Rows.map Grid.ofRows
private theorem box27516_2_gram32_run0_eq : (box27516_2_gram31_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a98585935391509187419031)) = box27516_2_gram32_run0 := by decide +kernel

private theorem box27516_2_gram32_run : box27516_2_gram31_left.bind (run row27516Orientation.signs 9 0x80a7a097a095a98585935391509187419031) = box27516_2_gram32_run0 :=
  box27516_2_gram32_run0_eq

def box27516_2_gram32 : Tree 12 := .close 9 0x80a7a097a095a98585935391509187419031
private theorem box27516_2_gram32_checked : box27516_2_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram32_run (by decide +kernel)

private def box27516_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram31_right.bind (run row27516Orientation.signs 32 0x74656574765465b363727691734154317590719054709740321075a873a8539885a77062769187414031759071902180827021609740874075a8639460948493819370627691859154914391809140918741964190317190))).map Grid.toRows)
private def box27516_2_gram33_run0 : Option (Grid 12) := box27516_2_gram33_run0Rows.map Grid.ofRows
private theorem box27516_2_gram33_run0_eq : (box27516_2_gram31_right.bind (run row27516Orientation.signs 32 0x74656574765465b363727691734154317590719054709740321075a873a8539885a77062769187414031759071902180827021609740874075a8639460948493819370627691859154914391809140918741964190317190)) = box27516_2_gram33_run0 := by decide +kernel

private def box27516_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram33_run0.bind (run row27516Orientation.signs 12 0x74656574765465b363727691734154317590719054709740))).map Grid.toRows)
private def box27516_2_gram33_run32 : Option (Grid 12) := box27516_2_gram33_run32Rows.map Grid.ofRows
private theorem box27516_2_gram33_run32_eq : (box27516_2_gram33_run0.bind (run row27516Orientation.signs 12 0x74656574765465b363727691734154317590719054709740)) = box27516_2_gram33_run32 := by decide +kernel

private theorem box27516_2_gram33_run : box27516_2_gram31_right.bind (run row27516Orientation.signs 44 0x74656574765465b363727691734154317590719054709740321075a873a8539885a77062769187414031759071902180827021609740874075a8639460948493819370627691859154914391809140918741964190317190) = box27516_2_gram33_run32 :=
  run_from_eq row27516Orientation.signs 32 12 0x74656574765465b363727691734154317590719054709740321075a873a8539885a77062769187414031759071902180827021609740874075a8639460948493819370627691859154914391809140918741964190317190 box27516_2_gram33_run0_eq (box27516_2_gram33_run32_eq)

def box27516_2_gram33 : Tree 12 := .close 44 0x74656574765465b363727691734154317590719054709740321075a873a8539885a77062769187414031759071902180827021609740874075a8639460948493819370627691859154914391809140918741964190317190
private theorem box27516_2_gram33_checked : box27516_2_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram33_run (by decide +kernel)

def box27516_2_gram31 : Tree 12 := .split 15 0x706276917190974070627691719097407062769171908593706276917190 1 9 (95809852372770) box27516_2_gram32 box27516_2_gram33
private theorem box27516_2_gram31_checked : box27516_2_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram31_run box27516_2_gram31_left_eq box27516_2_gram31_right_eq box27516_2_gram32_checked box27516_2_gram33_checked

private def box27516_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram30_right.bind (run row27516Orientation.signs 22 0x70a880a7a0957095706276915091874150317190a970974075a8a095a9858593706276918591539187417190))).map Grid.toRows)
private def box27516_2_gram34_run0 : Option (Grid 12) := box27516_2_gram34_run0Rows.map Grid.ofRows
private theorem box27516_2_gram34_run0_eq : (box27516_2_gram30_right.bind (run row27516Orientation.signs 22 0x70a880a7a0957095706276915091874150317190a970974075a8a095a9858593706276918591539187417190)) = box27516_2_gram34_run0 := by decide +kernel

private theorem box27516_2_gram34_run : box27516_2_gram30_right.bind (run row27516Orientation.signs 22 0x70a880a7a0957095706276915091874150317190a970974075a8a095a9858593706276918591539187417190) = box27516_2_gram34_run0 :=
  box27516_2_gram34_run0_eq

def box27516_2_gram34 : Tree 12 := .close 22 0x70a880a7a0957095706276915091874150317190a970974075a8a095a9858593706276918591539187417190
private theorem box27516_2_gram34_checked : box27516_2_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram34_run (by decide +kernel)

def box27516_2_gram30 : Tree 12 := .split 13 0x7062769160948491809140318193a08343918091509196419031 5 9 (-92289636102416) box27516_2_gram31 box27516_2_gram34
private theorem box27516_2_gram30_checked : box27516_2_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram30_run box27516_2_gram30_left_eq box27516_2_gram30_right_eq box27516_2_gram31_checked box27516_2_gram34_checked

private def box27516_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram29_right.bind (run row27516Orientation.signs 18 0x6021879021607062602121607640609465b180914031b19584938193b09396b143919031))).map Grid.toRows)
private def box27516_2_gram35_run0 : Option (Grid 12) := box27516_2_gram35_run0Rows.map Grid.ofRows
private theorem box27516_2_gram35_run0_eq : (box27516_2_gram29_right.bind (run row27516Orientation.signs 18 0x6021879021607062602121607640609465b180914031b19584938193b09396b143919031)) = box27516_2_gram35_run0 := by decide +kernel

private theorem box27516_2_gram35_run : box27516_2_gram29_right.bind (run row27516Orientation.signs 18 0x6021879021607062602121607640609465b180914031b19584938193b09396b143919031) = box27516_2_gram35_run0 :=
  box27516_2_gram35_run0_eq

private def box27516_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram35_run0 0 0 5 9 (-92289636102416) false).map Grid.toRows)
private def box27516_2_gram35_left : Option (Grid 12) := box27516_2_gram35_leftRows.map Grid.ofRows
private theorem box27516_2_gram35_left_eq : splitChild? row27516Orientation.signs box27516_2_gram35_run0 0 0 5 9 (-92289636102416) false = box27516_2_gram35_left := by decide +kernel

private def box27516_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram35_run0 0 0 5 9 (-92289636102416) true).map Grid.toRows)
private def box27516_2_gram35_right : Option (Grid 12) := box27516_2_gram35_rightRows.map Grid.ofRows
private theorem box27516_2_gram35_right_eq : splitChild? row27516Orientation.signs box27516_2_gram35_run0 0 0 5 9 (-92289636102416) true = box27516_2_gram35_right := by decide +kernel

private def box27516_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram35_left.bind (run row27516Orientation.signs 32 0xb592b261926152619231219092406120321065b960949264967276429231423121909740321092b670627642b2619231423121909230321092b6b26121909230321092b6b26121909230321092b6b2612190927497407062764242b6b210b095b094b481923052103210b895b195859350912160))).map Grid.toRows)
private def box27516_2_gram36_run0 : Option (Grid 12) := box27516_2_gram36_run0Rows.map Grid.ofRows
private theorem box27516_2_gram36_run0_eq : (box27516_2_gram35_left.bind (run row27516Orientation.signs 32 0xb592b261926152619231219092406120321065b960949264967276429231423121909740321092b670627642b2619231423121909230321092b6b26121909230321092b6b26121909230321092b6b2612190927497407062764242b6b210b095b094b481923052103210b895b195859350912160)) = box27516_2_gram36_run0 := by decide +kernel

private def box27516_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram36_run0.bind (run row27516Orientation.signs 26 0xb592b261926152619231219092406120321065b960949264967276429231423121909740321092b670627642b261923142312190))).map Grid.toRows)
private def box27516_2_gram36_run32 : Option (Grid 12) := box27516_2_gram36_run32Rows.map Grid.ofRows
private theorem box27516_2_gram36_run32_eq : (box27516_2_gram36_run0.bind (run row27516Orientation.signs 26 0xb592b261926152619231219092406120321065b960949264967276429231423121909740321092b670627642b261923142312190)) = box27516_2_gram36_run32 := by decide +kernel

private theorem box27516_2_gram36_run : box27516_2_gram35_left.bind (run row27516Orientation.signs 58 0xb592b261926152619231219092406120321065b960949264967276429231423121909740321092b670627642b2619231423121909230321092b6b26121909230321092b6b26121909230321092b6b2612190927497407062764242b6b210b095b094b481923052103210b895b195859350912160) = box27516_2_gram36_run32 :=
  run_from_eq row27516Orientation.signs 32 26 0xb592b261926152619231219092406120321065b960949264967276429231423121909740321092b670627642b2619231423121909230321092b6b26121909230321092b6b26121909230321092b6b2612190927497407062764242b6b210b095b094b481923052103210b895b195859350912160 box27516_2_gram36_run0_eq (box27516_2_gram36_run32_eq)

def box27516_2_gram36 : Tree 12 := .close 58 0xb592b261926152619231219092406120321065b960949264967276429231423121909740321092b670627642b2619231423121909230321092b6b26121909230321092b6b26121909230321092b6b2612190927497407062764242b6b210b095b094b481923052103210b895b195859350912160
private theorem box27516_2_gram36_checked : box27516_2_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram36_run (by decide +kernel)

private def box27516_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram35_right.bind (run row27516Orientation.signs 2 0x85933210))).map Grid.toRows)
private def box27516_2_gram37_run0 : Option (Grid 12) := box27516_2_gram37_run0Rows.map Grid.ofRows
private theorem box27516_2_gram37_run0_eq : (box27516_2_gram35_right.bind (run row27516Orientation.signs 2 0x85933210)) = box27516_2_gram37_run0 := by decide +kernel

private theorem box27516_2_gram37_run : box27516_2_gram35_right.bind (run row27516Orientation.signs 2 0x85933210) = box27516_2_gram37_run0 :=
  box27516_2_gram37_run0_eq

private def box27516_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram37_run0 0 0 1 9 (115643732097596) false).map Grid.toRows)
private def box27516_2_gram37_left : Option (Grid 12) := box27516_2_gram37_leftRows.map Grid.ofRows
private theorem box27516_2_gram37_left_eq : splitChild? row27516Orientation.signs box27516_2_gram37_run0 0 0 1 9 (115643732097596) false = box27516_2_gram37_left := by decide +kernel

private def box27516_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram37_run0 0 0 1 9 (115643732097596) true).map Grid.toRows)
private def box27516_2_gram37_right : Option (Grid 12) := box27516_2_gram37_rightRows.map Grid.ofRows
private theorem box27516_2_gram37_right_eq : splitChild? row27516Orientation.signs box27516_2_gram37_run0 0 0 1 9 (115643732097596) true = box27516_2_gram37_right := by decide +kernel

private def box27516_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram37_left.bind (run row27516Orientation.signs 32 0x765465b3637276517341543175907190547097406120321075a8509885a787a5609465b36372706276918591874173414031759071902180827097408740823075a8639484938193706276918591549143918091874190317190))).map Grid.toRows)
private def box27516_2_gram38_run0 : Option (Grid 12) := box27516_2_gram38_run0Rows.map Grid.ofRows
private theorem box27516_2_gram38_run0_eq : (box27516_2_gram37_left.bind (run row27516Orientation.signs 32 0x765465b3637276517341543175907190547097406120321075a8509885a787a5609465b36372706276918591874173414031759071902180827097408740823075a8639484938193706276918591549143918091874190317190)) = box27516_2_gram38_run0 := by decide +kernel

private def box27516_2_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram38_run0.bind (run row27516Orientation.signs 13 0x765465b3637276517341543175907190547097406120321075a8))).map Grid.toRows)
private def box27516_2_gram38_run32 : Option (Grid 12) := box27516_2_gram38_run32Rows.map Grid.ofRows
private theorem box27516_2_gram38_run32_eq : (box27516_2_gram38_run0.bind (run row27516Orientation.signs 13 0x765465b3637276517341543175907190547097406120321075a8)) = box27516_2_gram38_run32 := by decide +kernel

private theorem box27516_2_gram38_run : box27516_2_gram37_left.bind (run row27516Orientation.signs 45 0x765465b3637276517341543175907190547097406120321075a8509885a787a5609465b36372706276918591874173414031759071902180827097408740823075a8639484938193706276918591549143918091874190317190) = box27516_2_gram38_run32 :=
  run_from_eq row27516Orientation.signs 32 13 0x765465b3637276517341543175907190547097406120321075a8509885a787a5609465b36372706276918591874173414031759071902180827097408740823075a8639484938193706276918591549143918091874190317190 box27516_2_gram38_run0_eq (box27516_2_gram38_run32_eq)

def box27516_2_gram38 : Tree 12 := .close 45 0x765465b3637276517341543175907190547097406120321075a8509885a787a5609465b36372706276918591874173414031759071902180827097408740823075a8639484938193706276918591549143918091874190317190
private theorem box27516_2_gram38_checked : box27516_2_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram37_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram38_run (by decide +kernel)

private def box27516_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram37_right.bind (run row27516Orientation.signs 28 0x312032b621b6b39532b1b261534121808270823061206310b210b195b0956394b0946094b453706296b17691549143918091509190317190))).map Grid.toRows)
private def box27516_2_gram39_run0 : Option (Grid 12) := box27516_2_gram39_run0Rows.map Grid.ofRows
private theorem box27516_2_gram39_run0_eq : (box27516_2_gram37_right.bind (run row27516Orientation.signs 28 0x312032b621b6b39532b1b261534121808270823061206310b210b195b0956394b0946094b453706296b17691549143918091509190317190)) = box27516_2_gram39_run0 := by decide +kernel

private theorem box27516_2_gram39_run : box27516_2_gram37_right.bind (run row27516Orientation.signs 28 0x312032b621b6b39532b1b261534121808270823061206310b210b195b0956394b0946094b453706296b17691549143918091509190317190) = box27516_2_gram39_run0 :=
  box27516_2_gram39_run0_eq

def box27516_2_gram39 : Tree 12 := .close 28 0x312032b621b6b39532b1b261534121808270823061206310b210b195b0956394b0946094b453706296b17691549143918091509190317190
private theorem box27516_2_gram39_checked : box27516_2_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram39_run (by decide +kernel)

def box27516_2_gram37 : Tree 12 := .split 2 0x85933210 1 9 (115643732097596) box27516_2_gram38 box27516_2_gram39
private theorem box27516_2_gram37_checked : box27516_2_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram37_run box27516_2_gram37_left_eq box27516_2_gram37_right_eq box27516_2_gram38_checked box27516_2_gram39_checked

def box27516_2_gram35 : Tree 12 := .split 18 0x6021879021607062602121607640609465b180914031b19584938193b09396b143919031 5 9 (-92289636102416) box27516_2_gram36 box27516_2_gram37
private theorem box27516_2_gram35_checked : box27516_2_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram35_run box27516_2_gram35_left_eq box27516_2_gram35_right_eq box27516_2_gram36_checked box27516_2_gram37_checked

def box27516_2_gram29 : Tree 12 := .split 1 0x8593 1 9 (105726792235183) box27516_2_gram30 box27516_2_gram35
private theorem box27516_2_gram29_checked : box27516_2_gram29.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram29_run box27516_2_gram29_left_eq box27516_2_gram29_right_eq box27516_2_gram30_checked box27516_2_gram35_checked

private def box27516_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram28_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_2_gram40_run0 : Option (Grid 12) := box27516_2_gram40_run0Rows.map Grid.ofRows
private theorem box27516_2_gram40_run0_eq : (box27516_2_gram28_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_2_gram40_run0 := by decide +kernel

private theorem box27516_2_gram40_run : box27516_2_gram28_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_2_gram40_run0 :=
  box27516_2_gram40_run0_eq

private def box27516_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram40_run0 0 0 1 9 (105726792235183) false).map Grid.toRows)
private def box27516_2_gram40_left : Option (Grid 12) := box27516_2_gram40_leftRows.map Grid.ofRows
private theorem box27516_2_gram40_left_eq : splitChild? row27516Orientation.signs box27516_2_gram40_run0 0 0 1 9 (105726792235183) false = box27516_2_gram40_left := by decide +kernel

private def box27516_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram40_run0 0 0 1 9 (105726792235183) true).map Grid.toRows)
private def box27516_2_gram40_right : Option (Grid 12) := box27516_2_gram40_rightRows.map Grid.ofRows
private theorem box27516_2_gram40_right_eq : splitChild? row27516Orientation.signs box27516_2_gram40_run0 0 0 1 9 (105726792235183) true = box27516_2_gram40_right := by decide +kernel

private def box27516_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram40_left.bind (run row27516Orientation.signs 18 0x85a787a58593874153417590549071907194849381937062769154914391609150919031))).map Grid.toRows)
private def box27516_2_gram41_run0 : Option (Grid 12) := box27516_2_gram41_run0Rows.map Grid.ofRows
private theorem box27516_2_gram41_run0_eq : (box27516_2_gram40_left.bind (run row27516Orientation.signs 18 0x85a787a58593874153417590549071907194849381937062769154914391609150919031)) = box27516_2_gram41_run0 := by decide +kernel

private theorem box27516_2_gram41_run : box27516_2_gram40_left.bind (run row27516Orientation.signs 18 0x85a787a58593874153417590549071907194849381937062769154914391609150919031) = box27516_2_gram41_run0 :=
  box27516_2_gram41_run0_eq

def box27516_2_gram41 : Tree 12 := .close 18 0x85a787a58593874153417590549071907194849381937062769154914391609150919031
private theorem box27516_2_gram41_checked : box27516_2_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram41_run (by decide +kernel)

private def box27516_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram40_right.bind (run row27516Orientation.signs 17 0x75a88790706276406094809187417341403184938193b093a08396b1439180919031))).map Grid.toRows)
private def box27516_2_gram42_run0 : Option (Grid 12) := box27516_2_gram42_run0Rows.map Grid.ofRows
private theorem box27516_2_gram42_run0_eq : (box27516_2_gram40_right.bind (run row27516Orientation.signs 17 0x75a88790706276406094809187417341403184938193b093a08396b1439180919031)) = box27516_2_gram42_run0 := by decide +kernel

private theorem box27516_2_gram42_run : box27516_2_gram40_right.bind (run row27516Orientation.signs 17 0x75a88790706276406094809187417341403184938193b093a08396b1439180919031) = box27516_2_gram42_run0 :=
  box27516_2_gram42_run0_eq

private def box27516_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram42_run0 0 0 5 9 (-70422177194265) false).map Grid.toRows)
private def box27516_2_gram42_left : Option (Grid 12) := box27516_2_gram42_leftRows.map Grid.ofRows
private theorem box27516_2_gram42_left_eq : splitChild? row27516Orientation.signs box27516_2_gram42_run0 0 0 5 9 (-70422177194265) false = box27516_2_gram42_left := by decide +kernel

private def box27516_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram42_run0 0 0 5 9 (-70422177194265) true).map Grid.toRows)
private def box27516_2_gram42_right : Option (Grid 12) := box27516_2_gram42_rightRows.map Grid.ofRows
private theorem box27516_2_gram42_right_eq : splitChild? row27516Orientation.signs box27516_2_gram42_run0 0 0 5 9 (-70422177194265) true = box27516_2_gram42_right := by decide +kernel

private def box27516_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram42_left.bind (run row27516Orientation.signs 6 0x321065b975a8b89585932160))).map Grid.toRows)
private def box27516_2_gram43_run0 : Option (Grid 12) := box27516_2_gram43_run0Rows.map Grid.ofRows
private theorem box27516_2_gram43_run0_eq : (box27516_2_gram42_left.bind (run row27516Orientation.signs 6 0x321065b975a8b89585932160)) = box27516_2_gram43_run0 := by decide +kernel

private theorem box27516_2_gram43_run : box27516_2_gram42_left.bind (run row27516Orientation.signs 6 0x321065b975a8b89585932160) = box27516_2_gram43_run0 :=
  box27516_2_gram43_run0_eq

private def box27516_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram43_run0 0 0 1 9 (115643732097596) false).map Grid.toRows)
private def box27516_2_gram43_left : Option (Grid 12) := box27516_2_gram43_leftRows.map Grid.ofRows
private theorem box27516_2_gram43_left_eq : splitChild? row27516Orientation.signs box27516_2_gram43_run0 0 0 1 9 (115643732097596) false = box27516_2_gram43_left := by decide +kernel

private def box27516_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram43_run0 0 0 1 9 (115643732097596) true).map Grid.toRows)
private def box27516_2_gram43_right : Option (Grid 12) := box27516_2_gram43_rightRows.map Grid.ofRows
private theorem box27516_2_gram43_right_eq : splitChild? row27516Orientation.signs box27516_2_gram43_run0 0 0 1 9 (115643732097596) true = box27516_2_gram43_right := by decide +kernel

private def box27516_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram43_left.bind (run row27516Orientation.signs 12 0xa097a0957095a98585937062769185915391509190317190))).map Grid.toRows)
private def box27516_2_gram44_run0 : Option (Grid 12) := box27516_2_gram44_run0Rows.map Grid.ofRows
private theorem box27516_2_gram44_run0_eq : (box27516_2_gram43_left.bind (run row27516Orientation.signs 12 0xa097a0957095a98585937062769185915391509190317190)) = box27516_2_gram44_run0 := by decide +kernel

private theorem box27516_2_gram44_run : box27516_2_gram43_left.bind (run row27516Orientation.signs 12 0xa097a0957095a98585937062769185915391509190317190) = box27516_2_gram44_run0 :=
  box27516_2_gram44_run0_eq

def box27516_2_gram44 : Tree 12 := .close 12 0xa097a0957095a98585937062769185915391509190317190
private theorem box27516_2_gram44_checked : box27516_2_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram44_run (by decide +kernel)

private def box27516_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram43_right.bind (run row27516Orientation.signs 32 0x9275926452b332b196814281b26182615261923186217590428021809740823086206120b210321075a885a7b095609465b36372706282b1869176918091b26187414031759071902180827097408740734092308230612086b9b098b1956394609484938193706296b17691439180915091734190317190))).map Grid.toRows)
private def box27516_2_gram45_run0 : Option (Grid 12) := box27516_2_gram45_run0Rows.map Grid.ofRows
private theorem box27516_2_gram45_run0_eq : (box27516_2_gram43_right.bind (run row27516Orientation.signs 32 0x9275926452b332b196814281b26182615261923186217590428021809740823086206120b210321075a885a7b095609465b36372706282b1869176918091b26187414031759071902180827097408740734092308230612086b9b098b1956394609484938193706296b17691439180915091734190317190)) = box27516_2_gram45_run0 := by decide +kernel

private def box27516_2_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram45_run0.bind (run row27516Orientation.signs 28 0x9275926452b332b196814281b26182615261923186217590428021809740823086206120b210321075a885a7b095609465b36372706282b1))).map Grid.toRows)
private def box27516_2_gram45_run32 : Option (Grid 12) := box27516_2_gram45_run32Rows.map Grid.ofRows
private theorem box27516_2_gram45_run32_eq : (box27516_2_gram45_run0.bind (run row27516Orientation.signs 28 0x9275926452b332b196814281b26182615261923186217590428021809740823086206120b210321075a885a7b095609465b36372706282b1)) = box27516_2_gram45_run32 := by decide +kernel

private theorem box27516_2_gram45_run : box27516_2_gram43_right.bind (run row27516Orientation.signs 60 0x9275926452b332b196814281b26182615261923186217590428021809740823086206120b210321075a885a7b095609465b36372706282b1869176918091b26187414031759071902180827097408740734092308230612086b9b098b1956394609484938193706296b17691439180915091734190317190) = box27516_2_gram45_run32 :=
  run_from_eq row27516Orientation.signs 32 28 0x9275926452b332b196814281b26182615261923186217590428021809740823086206120b210321075a885a7b095609465b36372706282b1869176918091b26187414031759071902180827097408740734092308230612086b9b098b1956394609484938193706296b17691439180915091734190317190 box27516_2_gram45_run0_eq (box27516_2_gram45_run32_eq)

def box27516_2_gram45 : Tree 12 := .close 60 0x9275926452b332b196814281b26182615261923186217590428021809740823086206120b210321075a885a7b095609465b36372706282b1869176918091b26187414031759071902180827097408740734092308230612086b9b098b1956394609484938193706296b17691439180915091734190317190
private theorem box27516_2_gram45_checked : box27516_2_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram43_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram45_run (by decide +kernel)

def box27516_2_gram43 : Tree 12 := .split 6 0x321065b975a8b89585932160 1 9 (115643732097596) box27516_2_gram44 box27516_2_gram45
private theorem box27516_2_gram43_checked : box27516_2_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram42_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram43_run box27516_2_gram43_left_eq box27516_2_gram43_right_eq box27516_2_gram44_checked box27516_2_gram45_checked

private def box27516_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram42_right.bind (run row27516Orientation.signs 18 0xa095a074a07370627691a4907190a480a97070a8a3987395a095a9858593859153915091))).map Grid.toRows)
private def box27516_2_gram46_run0 : Option (Grid 12) := box27516_2_gram46_run0Rows.map Grid.ofRows
private theorem box27516_2_gram46_run0_eq : (box27516_2_gram42_right.bind (run row27516Orientation.signs 18 0xa095a074a07370627691a4907190a480a97070a8a3987395a095a9858593859153915091)) = box27516_2_gram46_run0 := by decide +kernel

private theorem box27516_2_gram46_run : box27516_2_gram42_right.bind (run row27516Orientation.signs 18 0xa095a074a07370627691a4907190a480a97070a8a3987395a095a9858593859153915091) = box27516_2_gram46_run0 :=
  box27516_2_gram46_run0_eq

def box27516_2_gram46 : Tree 12 := .close 18 0xa095a074a07370627691a4907190a480a97070a8a3987395a095a9858593859153915091
private theorem box27516_2_gram46_checked : box27516_2_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram46_run (by decide +kernel)

def box27516_2_gram42 : Tree 12 := .split 17 0x75a88790706276406094809187417341403184938193b093a08396b1439180919031 5 9 (-70422177194265) box27516_2_gram43 box27516_2_gram46
private theorem box27516_2_gram42_checked : box27516_2_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram40_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram42_run box27516_2_gram42_left_eq box27516_2_gram42_right_eq box27516_2_gram43_checked box27516_2_gram46_checked

def box27516_2_gram40 : Tree 12 := .split 1 0x8593 1 9 (105726792235183) box27516_2_gram41 box27516_2_gram42
private theorem box27516_2_gram40_checked : box27516_2_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram40_run box27516_2_gram40_left_eq box27516_2_gram40_right_eq box27516_2_gram41_checked box27516_2_gram42_checked

def box27516_2_gram28 : Tree 12 := .split 0 0x0 5 9 (-81355906648340) box27516_2_gram29 box27516_2_gram40
private theorem box27516_2_gram28_checked : box27516_2_gram28.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram28_run box27516_2_gram28_left_eq box27516_2_gram28_right_eq box27516_2_gram29_checked box27516_2_gram40_checked

def box27516_2_gram22 : Tree 12 := .split 0 0x0 1 9 (85892912510358) box27516_2_gram23 box27516_2_gram28
private theorem box27516_2_gram22_checked : box27516_2_gram22.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram22_run box27516_2_gram22_left_eq box27516_2_gram22_right_eq box27516_2_gram23_checked box27516_2_gram28_checked

private theorem box27516_2_gram47_run : box27516_2_gram21_right.bind (run row27516Orientation.signs 0 0x0) = box27516_2_gram21_right :=
  run_from_zero row27516Orientation.signs 0 box27516_2_gram21_right

private def box27516_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram21_right 0 0 1 9 (85892912510358) false).map Grid.toRows)
private def box27516_2_gram47_left : Option (Grid 12) := box27516_2_gram47_leftRows.map Grid.ofRows
private theorem box27516_2_gram47_left_eq : splitChild? row27516Orientation.signs box27516_2_gram21_right 0 0 1 9 (85892912510358) false = box27516_2_gram47_left := by decide +kernel

private def box27516_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram21_right 0 0 1 9 (85892912510358) true).map Grid.toRows)
private def box27516_2_gram47_right : Option (Grid 12) := box27516_2_gram47_rightRows.map Grid.ofRows
private theorem box27516_2_gram47_right_eq : splitChild? row27516Orientation.signs box27516_2_gram21_right 0 0 1 9 (85892912510358) true = box27516_2_gram47_right := by decide +kernel

private def box27516_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram47_left.bind (run row27516Orientation.signs 17 0x50636072769150619651719065107095639471946094659143915091409196419031))).map Grid.toRows)
private def box27516_2_gram48_run0 : Option (Grid 12) := box27516_2_gram48_run0Rows.map Grid.ofRows
private theorem box27516_2_gram48_run0_eq : (box27516_2_gram47_left.bind (run row27516Orientation.signs 17 0x50636072769150619651719065107095639471946094659143915091409196419031)) = box27516_2_gram48_run0 := by decide +kernel

private theorem box27516_2_gram48_run : box27516_2_gram47_left.bind (run row27516Orientation.signs 17 0x50636072769150619651719065107095639471946094659143915091409196419031) = box27516_2_gram48_run0 :=
  box27516_2_gram48_run0_eq

def box27516_2_gram48 : Tree 12 := .close 17 0x50636072769150619651719065107095639471946094659143915091409196419031
private theorem box27516_2_gram48_checked : box27516_2_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram48_run (by decide +kernel)

private def box27516_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram47_right.bind (run row27516Orientation.signs 7 0x8741803140318193b09343919031))).map Grid.toRows)
private def box27516_2_gram49_run0 : Option (Grid 12) := box27516_2_gram49_run0Rows.map Grid.ofRows
private theorem box27516_2_gram49_run0_eq : (box27516_2_gram47_right.bind (run row27516Orientation.signs 7 0x8741803140318193b09343919031)) = box27516_2_gram49_run0 := by decide +kernel

private theorem box27516_2_gram49_run : box27516_2_gram47_right.bind (run row27516Orientation.signs 7 0x8741803140318193b09343919031) = box27516_2_gram49_run0 :=
  box27516_2_gram49_run0_eq

private def box27516_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram49_run0 0 0 5 9 (-37620988832038) false).map Grid.toRows)
private def box27516_2_gram49_left : Option (Grid 12) := box27516_2_gram49_leftRows.map Grid.ofRows
private theorem box27516_2_gram49_left_eq : splitChild? row27516Orientation.signs box27516_2_gram49_run0 0 0 5 9 (-37620988832038) false = box27516_2_gram49_left := by decide +kernel

private def box27516_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram49_run0 0 0 5 9 (-37620988832038) true).map Grid.toRows)
private def box27516_2_gram49_right : Option (Grid 12) := box27516_2_gram49_rightRows.map Grid.ofRows
private theorem box27516_2_gram49_right_eq : splitChild? row27516Orientation.signs box27516_2_gram49_run0 0 0 5 9 (-37620988832038) true = box27516_2_gram49_right := by decide +kernel

private def box27516_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram49_left.bind (run row27516Orientation.signs 2 0x54905091))).map Grid.toRows)
private def box27516_2_gram50_run0 : Option (Grid 12) := box27516_2_gram50_run0Rows.map Grid.ofRows
private theorem box27516_2_gram50_run0_eq : (box27516_2_gram49_left.bind (run row27516Orientation.signs 2 0x54905091)) = box27516_2_gram50_run0 := by decide +kernel

private theorem box27516_2_gram50_run : box27516_2_gram49_left.bind (run row27516Orientation.signs 2 0x54905091) = box27516_2_gram50_run0 :=
  box27516_2_gram50_run0_eq

private def box27516_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram50_run0 0 0 1 9 (105726792235183) false).map Grid.toRows)
private def box27516_2_gram50_left : Option (Grid 12) := box27516_2_gram50_leftRows.map Grid.ofRows
private theorem box27516_2_gram50_left_eq : splitChild? row27516Orientation.signs box27516_2_gram50_run0 0 0 1 9 (105726792235183) false = box27516_2_gram50_left := by decide +kernel

private def box27516_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_2_gram50_run0 0 0 1 9 (105726792235183) true).map Grid.toRows)
private def box27516_2_gram50_right : Option (Grid 12) := box27516_2_gram50_rightRows.map Grid.ofRows
private theorem box27516_2_gram50_right_eq : splitChild? row27516Orientation.signs box27516_2_gram50_run0 0 0 1 9 (105726792235183) true = box27516_2_gram50_right := by decide +kernel

private def box27516_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram50_left.bind (run row27516Orientation.signs 31 0x7064765360727062769165919651654173415341403171907620612075a887a5709575946394719460949654859370627691549153914391609150919031))).map Grid.toRows)
private def box27516_2_gram51_run0 : Option (Grid 12) := box27516_2_gram51_run0Rows.map Grid.ofRows
private theorem box27516_2_gram51_run0_eq : (box27516_2_gram50_left.bind (run row27516Orientation.signs 31 0x7064765360727062769165919651654173415341403171907620612075a887a5709575946394719460949654859370627691549153914391609150919031)) = box27516_2_gram51_run0 := by decide +kernel

private theorem box27516_2_gram51_run : box27516_2_gram50_left.bind (run row27516Orientation.signs 31 0x7064765360727062769165919651654173415341403171907620612075a887a5709575946394719460949654859370627691549153914391609150919031) = box27516_2_gram51_run0 :=
  box27516_2_gram51_run0_eq

def box27516_2_gram51 : Tree 12 := .close 31 0x7064765360727062769165919651654173415341403171907620612075a887a5709575946394719460949654859370627691549153914391609150919031
private theorem box27516_2_gram51_checked : box27516_2_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box27516_2_gram51_run (by decide +kernel)

private def box27516_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram50_right.bind (run row27516Orientation.signs 18 0x80a7a097a095a98570628091874185416094965484938193a08376915491439150919031))).map Grid.toRows)
private def box27516_2_gram52_run0 : Option (Grid 12) := box27516_2_gram52_run0Rows.map Grid.ofRows
private theorem box27516_2_gram52_run0_eq : (box27516_2_gram50_right.bind (run row27516Orientation.signs 18 0x80a7a097a095a98570628091874185416094965484938193a08376915491439150919031)) = box27516_2_gram52_run0 := by decide +kernel

private theorem box27516_2_gram52_run : box27516_2_gram50_right.bind (run row27516Orientation.signs 18 0x80a7a097a095a98570628091874185416094965484938193a08376915491439150919031) = box27516_2_gram52_run0 :=
  box27516_2_gram52_run0_eq

def box27516_2_gram52 : Tree 12 := .close 18 0x80a7a097a095a98570628091874185416094965484938193a08376915491439150919031
private theorem box27516_2_gram52_checked : box27516_2_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram52_run (by decide +kernel)

def box27516_2_gram50 : Tree 12 := .split 2 0x54905091 1 9 (105726792235183) box27516_2_gram51 box27516_2_gram52
private theorem box27516_2_gram50_checked : box27516_2_gram50.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram50_run box27516_2_gram50_left_eq box27516_2_gram50_right_eq box27516_2_gram51_checked box27516_2_gram52_checked

private def box27516_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_2_gram49_right.bind (run row27516Orientation.signs 28 0x721070a970a880a7a09797a587a5a0957095a98590657094859390536051874175416541534150315490719085b953b9a0b5ba9570955091))).map Grid.toRows)
private def box27516_2_gram53_run0 : Option (Grid 12) := box27516_2_gram53_run0Rows.map Grid.ofRows
private theorem box27516_2_gram53_run0_eq : (box27516_2_gram49_right.bind (run row27516Orientation.signs 28 0x721070a970a880a7a09797a587a5a0957095a98590657094859390536051874175416541534150315490719085b953b9a0b5ba9570955091)) = box27516_2_gram53_run0 := by decide +kernel

private theorem box27516_2_gram53_run : box27516_2_gram49_right.bind (run row27516Orientation.signs 28 0x721070a970a880a7a09797a587a5a0957095a98590657094859390536051874175416541534150315490719085b953b9a0b5ba9570955091) = box27516_2_gram53_run0 :=
  box27516_2_gram53_run0_eq

def box27516_2_gram53 : Tree 12 := .close 28 0x721070a970a880a7a09797a587a5a0957095a98590657094859390536051874175416541534150315490719085b953b9a0b5ba9570955091
private theorem box27516_2_gram53_checked : box27516_2_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box27516_2_gram53_run (by decide +kernel)

def box27516_2_gram49 : Tree 12 := .split 7 0x8741803140318193b09343919031 5 9 (-37620988832038) box27516_2_gram50 box27516_2_gram53
private theorem box27516_2_gram49_checked : box27516_2_gram49.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram47_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram49_run box27516_2_gram49_left_eq box27516_2_gram49_right_eq box27516_2_gram50_checked box27516_2_gram53_checked

def box27516_2_gram47 : Tree 12 := .split 0 0x0 1 9 (85892912510358) box27516_2_gram48 box27516_2_gram49
private theorem box27516_2_gram47_checked : box27516_2_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box27516_2_gram47_run box27516_2_gram47_left_eq box27516_2_gram47_right_eq box27516_2_gram48_checked box27516_2_gram49_checked

def box27516_2_gram21 : Tree 12 := .split 1 0x7194 5 9 (-59488447740189) box27516_2_gram22 box27516_2_gram47
theorem box27516_2_gram21_checked : box27516_2_gram21.checkToFrom row27516Orientation.signs (fun _ => false) box27516_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box27516_2_gram21_run box27516_2_gram21_left_eq box27516_2_gram21_right_eq box27516_2_gram22_checked box27516_2_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
