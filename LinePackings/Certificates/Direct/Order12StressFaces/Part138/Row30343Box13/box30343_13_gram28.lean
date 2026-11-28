module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13.Bounds

/-! # Gram checks for row 30343 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_13_gram28_run : box30343_13_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_13_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_13_gram0_right

private def box30343_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram0_right 0 0 1 7 (-37160874596764) false).map Grid.toRows)
private def box30343_13_gram28_left : Option (Grid 12) := box30343_13_gram28_leftRows.map Grid.ofRows
private theorem box30343_13_gram28_left_eq : splitChild? row30343Orientation.signs box30343_13_gram0_right 0 0 1 7 (-37160874596764) false = box30343_13_gram28_left := by decide +kernel

private def box30343_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram0_right 0 0 1 7 (-37160874596764) true).map Grid.toRows)
private def box30343_13_gram28_right : Option (Grid 12) := box30343_13_gram28_rightRows.map Grid.ofRows
private theorem box30343_13_gram28_right_eq : splitChild? row30343Orientation.signs box30343_13_gram0_right 0 0 1 7 (-37160874596764) true = box30343_13_gram28_right := by decide +kernel

private theorem box30343_13_gram29_run : box30343_13_gram28_left.bind (run row30343Orientation.signs 0 0x0) = box30343_13_gram28_left :=
  run_from_zero row30343Orientation.signs 0 box30343_13_gram28_left

private def box30343_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram28_left 0 0 4 7 (-72912289361007) false).map Grid.toRows)
private def box30343_13_gram29_left : Option (Grid 12) := box30343_13_gram29_leftRows.map Grid.ofRows
private theorem box30343_13_gram29_left_eq : splitChild? row30343Orientation.signs box30343_13_gram28_left 0 0 4 7 (-72912289361007) false = box30343_13_gram29_left := by decide +kernel

private def box30343_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram28_left 0 0 4 7 (-72912289361007) true).map Grid.toRows)
private def box30343_13_gram29_right : Option (Grid 12) := box30343_13_gram29_rightRows.map Grid.ofRows
private theorem box30343_13_gram29_right_eq : splitChild? row30343Orientation.signs box30343_13_gram28_left 0 0 4 7 (-72912289361007) true = box30343_13_gram29_right := by decide +kernel

private def box30343_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram29_left.bind (run row30343Orientation.signs 24 0xb17474ba43b83197a9b497b481b49184ba7474baba74b174a04174baa9b8439781b471b481a461a4ba74b374b174a174))).map Grid.toRows)
private def box30343_13_gram30_run0 : Option (Grid 12) := box30343_13_gram30_run0Rows.map Grid.ofRows
private theorem box30343_13_gram30_run0_eq : (box30343_13_gram29_left.bind (run row30343Orientation.signs 24 0xb17474ba43b83197a9b497b481b49184ba7474baba74b174a04174baa9b8439781b471b481a461a4ba74b374b174a174)) = box30343_13_gram30_run0 := by decide +kernel

private theorem box30343_13_gram30_run : box30343_13_gram29_left.bind (run row30343Orientation.signs 24 0xb17474ba43b83197a9b497b481b49184ba7474baba74b174a04174baa9b8439781b471b481a461a4ba74b374b174a174) = box30343_13_gram30_run0 :=
  box30343_13_gram30_run0_eq

private def box30343_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram30_run0 0 0 1 7 (-65845367268023) false).map Grid.toRows)
private def box30343_13_gram30_left : Option (Grid 12) := box30343_13_gram30_leftRows.map Grid.ofRows
private theorem box30343_13_gram30_left_eq : splitChild? row30343Orientation.signs box30343_13_gram30_run0 0 0 1 7 (-65845367268023) false = box30343_13_gram30_left := by decide +kernel

private def box30343_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram30_run0 0 0 1 7 (-65845367268023) true).map Grid.toRows)
private def box30343_13_gram30_right : Option (Grid 12) := box30343_13_gram30_rightRows.map Grid.ofRows
private theorem box30343_13_gram30_right_eq : splitChild? row30343Orientation.signs box30343_13_gram30_run0 0 0 1 7 (-65845367268023) true = box30343_13_gram30_right := by decide +kernel

private def box30343_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram30_left.bind (run row30343Orientation.signs 3 0x54b190414031))).map Grid.toRows)
private def box30343_13_gram31_run0 : Option (Grid 12) := box30343_13_gram31_run0Rows.map Grid.ofRows
private theorem box30343_13_gram31_run0_eq : (box30343_13_gram30_left.bind (run row30343Orientation.signs 3 0x54b190414031)) = box30343_13_gram31_run0 := by decide +kernel

private theorem box30343_13_gram31_run : box30343_13_gram30_left.bind (run row30343Orientation.signs 3 0x54b190414031) = box30343_13_gram31_run0 :=
  box30343_13_gram31_run0_eq

private def box30343_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram31_run0 0 0 4 7 (-86510267719311) false).map Grid.toRows)
private def box30343_13_gram31_left : Option (Grid 12) := box30343_13_gram31_leftRows.map Grid.ofRows
private theorem box30343_13_gram31_left_eq : splitChild? row30343Orientation.signs box30343_13_gram31_run0 0 0 4 7 (-86510267719311) false = box30343_13_gram31_left := by decide +kernel

private def box30343_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram31_run0 0 0 4 7 (-86510267719311) true).map Grid.toRows)
private def box30343_13_gram31_right : Option (Grid 12) := box30343_13_gram31_rightRows.map Grid.ofRows
private theorem box30343_13_gram31_right_eq : splitChild? row30343Orientation.signs box30343_13_gram31_run0 0 0 4 7 (-86510267719311) true = box30343_13_gram31_right := by decide +kernel

private def box30343_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram31_left.bind (run row30343Orientation.signs 32 0xa096a9b460b4b694ba74b04390526052a081504190318031403174ba64a993b843b865a831979587b38792a6a9b4a8b497b487b4a5b495b475b481b491a4ba74b174a174))).map Grid.toRows)
private def box30343_13_gram32_run0 : Option (Grid 12) := box30343_13_gram32_run0Rows.map Grid.ofRows
private theorem box30343_13_gram32_run0_eq : (box30343_13_gram31_left.bind (run row30343Orientation.signs 32 0xa096a9b460b4b694ba74b04390526052a081504190318031403174ba64a993b843b865a831979587b38792a6a9b4a8b497b487b4a5b495b475b481b491a4ba74b174a174)) = box30343_13_gram32_run0 := by decide +kernel

private def box30343_13_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram32_run0.bind (run row30343Orientation.signs 2 0xa096a9b4))).map Grid.toRows)
private def box30343_13_gram32_run32 : Option (Grid 12) := box30343_13_gram32_run32Rows.map Grid.ofRows
private theorem box30343_13_gram32_run32_eq : (box30343_13_gram32_run0.bind (run row30343Orientation.signs 2 0xa096a9b4)) = box30343_13_gram32_run32 := by decide +kernel

private theorem box30343_13_gram32_run : box30343_13_gram31_left.bind (run row30343Orientation.signs 34 0xa096a9b460b4b694ba74b04390526052a081504190318031403174ba64a993b843b865a831979587b38792a6a9b4a8b497b487b4a5b495b475b481b491a4ba74b174a174) = box30343_13_gram32_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0xa096a9b460b4b694ba74b04390526052a081504190318031403174ba64a993b843b865a831979587b38792a6a9b4a8b497b487b4a5b495b475b481b491a4ba74b174a174 box30343_13_gram32_run0_eq (box30343_13_gram32_run32_eq)

def box30343_13_gram32 : Tree 12 := .close 34 0xa096a9b460b4b694ba74b04390526052a081504190318031403174ba64a993b843b865a831979587b38792a6a9b4a8b497b487b4a5b495b475b481b491a4ba74b174a174
private theorem box30343_13_gram32_checked : box30343_13_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram32_run (by decide +kernel)

private def box30343_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram31_right.bind (run row30343Orientation.signs 29 0xa0966052a0b160b1b09150419031403161a993b843b8b6a865a861a831b73197b3879387a9b4a8b497b487b4a5b481b4ba74b174a174b0749074))).map Grid.toRows)
private def box30343_13_gram33_run0 : Option (Grid 12) := box30343_13_gram33_run0Rows.map Grid.ofRows
private theorem box30343_13_gram33_run0_eq : (box30343_13_gram31_right.bind (run row30343Orientation.signs 29 0xa0966052a0b160b1b09150419031403161a993b843b8b6a865a861a831b73197b3879387a9b4a8b497b487b4a5b481b4ba74b174a174b0749074)) = box30343_13_gram33_run0 := by decide +kernel

private theorem box30343_13_gram33_run : box30343_13_gram31_right.bind (run row30343Orientation.signs 29 0xa0966052a0b160b1b09150419031403161a993b843b8b6a865a861a831b73197b3879387a9b4a8b497b487b4a5b481b4ba74b174a174b0749074) = box30343_13_gram33_run0 :=
  box30343_13_gram33_run0_eq

def box30343_13_gram33 : Tree 12 := .close 29 0xa0966052a0b160b1b09150419031403161a993b843b8b6a865a861a831b73197b3879387a9b4a8b497b487b4a5b481b4ba74b174a174b0749074
private theorem box30343_13_gram33_checked : box30343_13_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram33_run (by decide +kernel)

def box30343_13_gram31 : Tree 12 := .split 3 0x54b190414031 4 7 (-86510267719311) box30343_13_gram32 box30343_13_gram33
private theorem box30343_13_gram31_checked : box30343_13_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram31_run box30343_13_gram31_left_eq box30343_13_gram31_right_eq box30343_13_gram32_checked box30343_13_gram33_checked

private def box30343_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram30_right.bind (run row30343Orientation.signs 32 0x931093b83197b38790a6a9b497b487b49184605274b1a0b160b1b091ba7150419031403193b843b8b6a865a861a831b73197b38797b487b4a5b491b481b4a8949184ba74b174a174b07474b154b190414031))).map Grid.toRows)
private def box30343_13_gram34_run0 : Option (Grid 12) := box30343_13_gram34_run0Rows.map Grid.ofRows
private theorem box30343_13_gram34_run0_eq : (box30343_13_gram30_right.bind (run row30343Orientation.signs 32 0x931093b83197b38790a6a9b497b487b49184605274b1a0b160b1b091ba7150419031403193b843b8b6a865a861a831b73197b38797b487b4a5b491b481b4a8949184ba74b174a174b07474b154b190414031)) = box30343_13_gram34_run0 := by decide +kernel

private def box30343_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram34_run0.bind (run row30343Orientation.signs 9 0x931093b83197b38790a6a9b497b487b49184))).map Grid.toRows)
private def box30343_13_gram34_run32 : Option (Grid 12) := box30343_13_gram34_run32Rows.map Grid.ofRows
private theorem box30343_13_gram34_run32_eq : (box30343_13_gram34_run0.bind (run row30343Orientation.signs 9 0x931093b83197b38790a6a9b497b487b49184)) = box30343_13_gram34_run32 := by decide +kernel

private theorem box30343_13_gram34_run : box30343_13_gram30_right.bind (run row30343Orientation.signs 41 0x931093b83197b38790a6a9b497b487b49184605274b1a0b160b1b091ba7150419031403193b843b8b6a865a861a831b73197b38797b487b4a5b491b481b4a8949184ba74b174a174b07474b154b190414031) = box30343_13_gram34_run32 :=
  run_from_eq row30343Orientation.signs 32 9 0x931093b83197b38790a6a9b497b487b49184605274b1a0b160b1b091ba7150419031403193b843b8b6a865a861a831b73197b38797b487b4a5b491b481b4a8949184ba74b174a174b07474b154b190414031 box30343_13_gram34_run0_eq (box30343_13_gram34_run32_eq)

def box30343_13_gram34 : Tree 12 := .close 41 0x931093b83197b38790a6a9b497b487b49184605274b1a0b160b1b091ba7150419031403193b843b8b6a865a861a831b73197b38797b487b4a5b491b481b4a8949184ba74b174a174b07474b154b190414031
private theorem box30343_13_gram34_checked : box30343_13_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram34_run (by decide +kernel)

def box30343_13_gram30 : Tree 12 := .split 24 0xb17474ba43b83197a9b497b481b49184ba7474baba74b174a04174baa9b8439781b471b481a461a4ba74b374b174a174 1 7 (-65845367268023) box30343_13_gram31 box30343_13_gram34
private theorem box30343_13_gram30_checked : box30343_13_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram30_run box30343_13_gram30_left_eq box30343_13_gram30_right_eq box30343_13_gram31_checked box30343_13_gram34_checked

private theorem box30343_13_gram35_run : box30343_13_gram29_right.bind (run row30343Orientation.signs 0 0x0) = box30343_13_gram29_right :=
  run_from_zero row30343Orientation.signs 0 box30343_13_gram29_right

private def box30343_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram29_right 0 0 1 7 (-62197358701836) false).map Grid.toRows)
private def box30343_13_gram35_left : Option (Grid 12) := box30343_13_gram35_leftRows.map Grid.ofRows
private theorem box30343_13_gram35_left_eq : splitChild? row30343Orientation.signs box30343_13_gram29_right 0 0 1 7 (-62197358701836) false = box30343_13_gram35_left := by decide +kernel

private def box30343_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram29_right 0 0 1 7 (-62197358701836) true).map Grid.toRows)
private def box30343_13_gram35_right : Option (Grid 12) := box30343_13_gram35_rightRows.map Grid.ofRows
private theorem box30343_13_gram35_right_eq : splitChild? row30343Orientation.signs box30343_13_gram29_right 0 0 1 7 (-62197358701836) true = box30343_13_gram35_right := by decide +kernel

private def box30343_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram35_left.bind (run row30343Orientation.signs 3 0x75b454b1b174))).map Grid.toRows)
private def box30343_13_gram36_run0 : Option (Grid 12) := box30343_13_gram36_run0Rows.map Grid.ofRows
private theorem box30343_13_gram36_run0_eq : (box30343_13_gram35_left.bind (run row30343Orientation.signs 3 0x75b454b1b174)) = box30343_13_gram36_run0 := by decide +kernel

private theorem box30343_13_gram36_run : box30343_13_gram35_left.bind (run row30343Orientation.signs 3 0x75b454b1b174) = box30343_13_gram36_run0 :=
  box30343_13_gram36_run0_eq

private def box30343_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram36_run0 0 0 4 7 (-50297290731668) false).map Grid.toRows)
private def box30343_13_gram36_left : Option (Grid 12) := box30343_13_gram36_leftRows.map Grid.ofRows
private theorem box30343_13_gram36_left_eq : splitChild? row30343Orientation.signs box30343_13_gram36_run0 0 0 4 7 (-50297290731668) false = box30343_13_gram36_left := by decide +kernel

private def box30343_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram36_run0 0 0 4 7 (-50297290731668) true).map Grid.toRows)
private def box30343_13_gram36_right : Option (Grid 12) := box30343_13_gram36_rightRows.map Grid.ofRows
private theorem box30343_13_gram36_right_eq : splitChild? row30343Orientation.signs box30343_13_gram36_run0 0 0 4 7 (-50297290731668) true = box30343_13_gram36_right := by decide +kernel

private def box30343_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram36_left.bind (run row30343Orientation.signs 32 0xa0966052a0b1b051a0519031319065a890a6a5b485b45043506260525471531065a853b7a5b475b45043a0b15471531053b775b460b4b694b04354715041403164a8319775b4a894918454719041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b4ba74b174a174b074))).map Grid.toRows)
private def box30343_13_gram37_run0 : Option (Grid 12) := box30343_13_gram37_run0Rows.map Grid.ofRows
private theorem box30343_13_gram37_run0_eq : (box30343_13_gram36_left.bind (run row30343Orientation.signs 32 0xa0966052a0b1b051a0519031319065a890a6a5b485b45043506260525471531065a853b7a5b475b45043a0b15471531053b775b460b4b694b04354715041403164a8319775b4a894918454719041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b4ba74b174a174b074)) = box30343_13_gram37_run0 := by decide +kernel

private def box30343_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram37_run0.bind (run row30343Orientation.signs 30 0xa0966052a0b1b051a0519031319065a890a6a5b485b45043506260525471531065a853b7a5b475b45043a0b15471531053b775b460b4b694b0435471))).map Grid.toRows)
private def box30343_13_gram37_run32 : Option (Grid 12) := box30343_13_gram37_run32Rows.map Grid.ofRows
private theorem box30343_13_gram37_run32_eq : (box30343_13_gram37_run0.bind (run row30343Orientation.signs 30 0xa0966052a0b1b051a0519031319065a890a6a5b485b45043506260525471531065a853b7a5b475b45043a0b15471531053b775b460b4b694b0435471)) = box30343_13_gram37_run32 := by decide +kernel

private theorem box30343_13_gram37_run : box30343_13_gram36_left.bind (run row30343Orientation.signs 62 0xa0966052a0b1b051a0519031319065a890a6a5b485b45043506260525471531065a853b7a5b475b45043a0b15471531053b775b460b4b694b04354715041403164a8319775b4a894918454719041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b4ba74b174a174b074) = box30343_13_gram37_run32 :=
  run_from_eq row30343Orientation.signs 32 30 0xa0966052a0b1b051a0519031319065a890a6a5b485b45043506260525471531065a853b7a5b475b45043a0b15471531053b775b460b4b694b04354715041403164a8319775b4a894918454719041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b4ba74b174a174b074 box30343_13_gram37_run0_eq (box30343_13_gram37_run32_eq)

def box30343_13_gram37 : Tree 12 := .close 62 0xa0966052a0b1b051a0519031319065a890a6a5b485b45043506260525471531065a853b7a5b475b45043a0b15471531053b775b460b4b694b04354715041403164a8319775b4a894918454719041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b4ba74b174a174b074
private theorem box30343_13_gram37_checked : box30343_13_gram37.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram37_run (by decide +kernel)

private def box30343_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram36_right.bind (run row30343Orientation.signs 32 0xa086a085a5b485b4a0b4b084805440838573a073807387536052547140717051531065a8a5b485b475b4b043504354714071403153105397319795b475b4958491745471b04170415041403193b843b8a3b753b7b3973197b387a8b497b487b475b48794ba7491745471))).map Grid.toRows)
private def box30343_13_gram38_run0 : Option (Grid 12) := box30343_13_gram38_run0Rows.map Grid.ofRows
private theorem box30343_13_gram38_run0_eq : (box30343_13_gram36_right.bind (run row30343Orientation.signs 32 0xa086a085a5b485b4a0b4b084805440838573a073807387536052547140717051531065a8a5b485b475b4b043504354714071403153105397319795b475b4958491745471b04170415041403193b843b8a3b753b7b3973197b387a8b497b487b475b48794ba7491745471)) = box30343_13_gram38_run0 := by decide +kernel

private def box30343_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram38_run0.bind (run row30343Orientation.signs 21 0xa086a085a5b485b4a0b4b084805440838573a073807387536052547140717051531065a8a5b485b475b4))).map Grid.toRows)
private def box30343_13_gram38_run32 : Option (Grid 12) := box30343_13_gram38_run32Rows.map Grid.ofRows
private theorem box30343_13_gram38_run32_eq : (box30343_13_gram38_run0.bind (run row30343Orientation.signs 21 0xa086a085a5b485b4a0b4b084805440838573a073807387536052547140717051531065a8a5b485b475b4)) = box30343_13_gram38_run32 := by decide +kernel

private theorem box30343_13_gram38_run : box30343_13_gram36_right.bind (run row30343Orientation.signs 53 0xa086a085a5b485b4a0b4b084805440838573a073807387536052547140717051531065a8a5b485b475b4b043504354714071403153105397319795b475b4958491745471b04170415041403193b843b8a3b753b7b3973197b387a8b497b487b475b48794ba7491745471) = box30343_13_gram38_run32 :=
  run_from_eq row30343Orientation.signs 32 21 0xa086a085a5b485b4a0b4b084805440838573a073807387536052547140717051531065a8a5b485b475b4b043504354714071403153105397319795b475b4958491745471b04170415041403193b843b8a3b753b7b3973197b387a8b497b487b475b48794ba7491745471 box30343_13_gram38_run0_eq (box30343_13_gram38_run32_eq)

def box30343_13_gram38 : Tree 12 := .close 53 0xa086a085a5b485b4a0b4b084805440838573a073807387536052547140717051531065a8a5b485b475b4b043504354714071403153105397319795b475b4958491745471b04170415041403193b843b8a3b753b7b3973197b387a8b497b487b475b48794ba7491745471
private theorem box30343_13_gram38_checked : box30343_13_gram38.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram38_run (by decide +kernel)

def box30343_13_gram36 : Tree 12 := .split 3 0x75b454b1b174 4 7 (-50297290731668) box30343_13_gram37 box30343_13_gram38
private theorem box30343_13_gram36_checked : box30343_13_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram36_run box30343_13_gram36_left_eq box30343_13_gram36_right_eq box30343_13_gram37_checked box30343_13_gram38_checked

private def box30343_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174))).map Grid.toRows)
private def box30343_13_gram39_run0 : Option (Grid 12) := box30343_13_gram39_run0Rows.map Grid.ofRows
private theorem box30343_13_gram39_run0_eq : (box30343_13_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174)) = box30343_13_gram39_run0 := by decide +kernel

private theorem box30343_13_gram39_run : box30343_13_gram35_right.bind (run row30343Orientation.signs 2 0x54b1b174) = box30343_13_gram39_run0 :=
  box30343_13_gram39_run0_eq

private def box30343_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram39_run0 0 0 4 7 (-50297290731668) false).map Grid.toRows)
private def box30343_13_gram39_left : Option (Grid 12) := box30343_13_gram39_leftRows.map Grid.ofRows
private theorem box30343_13_gram39_left_eq : splitChild? row30343Orientation.signs box30343_13_gram39_run0 0 0 4 7 (-50297290731668) false = box30343_13_gram39_left := by decide +kernel

private def box30343_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram39_run0 0 0 4 7 (-50297290731668) true).map Grid.toRows)
private def box30343_13_gram39_right : Option (Grid 12) := box30343_13_gram39_rightRows.map Grid.ofRows
private theorem box30343_13_gram39_right_eq : splitChild? row30343Orientation.signs box30343_13_gram39_run0 0 0 4 7 (-50297290731668) true = box30343_13_gram39_right := by decide +kernel

private def box30343_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram39_left.bind (run row30343Orientation.signs 32 0x95329571927172517230321053b795b42193709390629231321060b42193531032102197b0435471725150414031213064a9b6a83197219792a6a9b475b470b4a89491849084a974b04354b154717251b041803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174b074))).map Grid.toRows)
private def box30343_13_gram40_run0 : Option (Grid 12) := box30343_13_gram40_run0Rows.map Grid.ofRows
private theorem box30343_13_gram40_run0_eq : (box30343_13_gram39_left.bind (run row30343Orientation.signs 32 0x95329571927172517230321053b795b42193709390629231321060b42193531032102197b0435471725150414031213064a9b6a83197219792a6a9b475b470b4a89491849084a974b04354b154717251b041803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174b074)) = box30343_13_gram40_run0 := by decide +kernel

private def box30343_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram40_run0.bind (run row30343Orientation.signs 27 0x95329571927172517230321053b795b42193709390629231321060b42193531032102197b0435471725150414031213064a9b6a83197))).map Grid.toRows)
private def box30343_13_gram40_run32 : Option (Grid 12) := box30343_13_gram40_run32Rows.map Grid.ofRows
private theorem box30343_13_gram40_run32_eq : (box30343_13_gram40_run0.bind (run row30343Orientation.signs 27 0x95329571927172517230321053b795b42193709390629231321060b42193531032102197b0435471725150414031213064a9b6a83197)) = box30343_13_gram40_run32 := by decide +kernel

private theorem box30343_13_gram40_run : box30343_13_gram39_left.bind (run row30343Orientation.signs 59 0x95329571927172517230321053b795b42193709390629231321060b42193531032102197b0435471725150414031213064a9b6a83197219792a6a9b475b470b4a89491849084a974b04354b154717251b041803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174b074) = box30343_13_gram40_run32 :=
  run_from_eq row30343Orientation.signs 32 27 0x95329571927172517230321053b795b42193709390629231321060b42193531032102197b0435471725150414031213064a9b6a83197219792a6a9b475b470b4a89491849084a974b04354b154717251b041803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174b074 box30343_13_gram40_run0_eq (box30343_13_gram40_run32_eq)

def box30343_13_gram40 : Tree 12 := .close 59 0x95329571927172517230321053b795b42193709390629231321060b42193531032102197b0435471725150414031213064a9b6a83197219792a6a9b475b470b4a89491849084a974b04354b154717251b041803140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174b074
private theorem box30343_13_gram40_checked : box30343_13_gram40.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram40_run (by decide +kernel)

private def box30343_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram39_right.bind (run row30343Orientation.signs 32 0x807585b475b45074709375838073906250629052605254719271725170512130531093b865a860a83295a085a5b495b485b475b4a0b4b0845084b35475838073547170515310539795b485b475b45043a0b154715310539775b450b45471b051531095b475b4b04395715471a04150414031319775b491745471b041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174))).map Grid.toRows)
private def box30343_13_gram41_run0 : Option (Grid 12) := box30343_13_gram41_run0Rows.map Grid.ofRows
private theorem box30343_13_gram41_run0_eq : (box30343_13_gram39_right.bind (run row30343Orientation.signs 32 0x807585b475b45074709375838073906250629052605254719271725170512130531093b865a860a83295a085a5b495b485b475b4a0b4b0845084b35475838073547170515310539795b485b475b45043a0b154715310539775b450b45471b051531095b475b4b04395715471a04150414031319775b491745471b041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174)) = box30343_13_gram41_run0 := by decide +kernel

private def box30343_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram41_run0.bind (run row30343Orientation.signs 32 0x807585b475b45074709375838073906250629052605254719271725170512130531093b865a860a83295a085a5b495b485b475b4a0b4b0845084b35475838073547170515310539795b485b475b45043a0b1547153105397))).map Grid.toRows)
private def box30343_13_gram41_run32 : Option (Grid 12) := box30343_13_gram41_run32Rows.map Grid.ofRows
private theorem box30343_13_gram41_run32_eq : (box30343_13_gram41_run0.bind (run row30343Orientation.signs 32 0x807585b475b45074709375838073906250629052605254719271725170512130531093b865a860a83295a085a5b495b485b475b4a0b4b0845084b35475838073547170515310539795b485b475b45043a0b1547153105397)) = box30343_13_gram41_run32 := by decide +kernel

private def box30343_13_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram41_run32.bind (run row30343Orientation.signs 12 0x807585b475b4507470937583807390625062905260525471))).map Grid.toRows)
private def box30343_13_gram41_run64 : Option (Grid 12) := box30343_13_gram41_run64Rows.map Grid.ofRows
private theorem box30343_13_gram41_run64_eq : (box30343_13_gram41_run32.bind (run row30343Orientation.signs 12 0x807585b475b4507470937583807390625062905260525471)) = box30343_13_gram41_run64 := by decide +kernel

private theorem box30343_13_gram41_run : box30343_13_gram39_right.bind (run row30343Orientation.signs 76 0x807585b475b45074709375838073906250629052605254719271725170512130531093b865a860a83295a085a5b495b485b475b4a0b4b0845084b35475838073547170515310539795b485b475b45043a0b154715310539775b450b45471b051531095b475b4b04395715471a04150414031319775b491745471b041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174) = box30343_13_gram41_run64 :=
  run_from_eq row30343Orientation.signs 32 44 0x807585b475b45074709375838073906250629052605254719271725170512130531093b865a860a83295a085a5b495b485b475b4a0b4b0845084b35475838073547170515310539795b485b475b45043a0b154715310539775b450b45471b051531095b475b4b04395715471a04150414031319775b491745471b041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174 box30343_13_gram41_run0_eq (run_from_eq row30343Orientation.signs 32 12 0x807585b475b45074709375838073906250629052605254719271725170512130531093b865a860a83295a085a5b495b485b475b4a0b4b0845084b35475838073547170515310539795b485b475b45043a0b1547153105397 box30343_13_gram41_run32_eq (box30343_13_gram41_run64_eq))

def box30343_13_gram41 : Tree 12 := .close 76 0x807585b475b45074709375838073906250629052605254719271725170512130531093b865a860a83295a085a5b495b485b475b4a0b4b0845084b35475838073547170515310539795b485b475b45043a0b154715310539775b450b45471b051531095b475b4b04395715471a04150414031319775b491745471b041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174
private theorem box30343_13_gram41_checked : box30343_13_gram41.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram41_run (by decide +kernel)

def box30343_13_gram39 : Tree 12 := .split 2 0x54b1b174 4 7 (-50297290731668) box30343_13_gram40 box30343_13_gram41
private theorem box30343_13_gram39_checked : box30343_13_gram39.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram39_run box30343_13_gram39_left_eq box30343_13_gram39_right_eq box30343_13_gram40_checked box30343_13_gram41_checked

def box30343_13_gram35 : Tree 12 := .split 0 0x0 1 7 (-62197358701836) box30343_13_gram36 box30343_13_gram39
private theorem box30343_13_gram35_checked : box30343_13_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram35_run box30343_13_gram35_left_eq box30343_13_gram35_right_eq box30343_13_gram36_checked box30343_13_gram39_checked

def box30343_13_gram29 : Tree 12 := .split 0 0x0 4 7 (-72912289361007) box30343_13_gram30 box30343_13_gram35
private theorem box30343_13_gram29_checked : box30343_13_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram29_run box30343_13_gram29_left_eq box30343_13_gram29_right_eq box30343_13_gram30_checked box30343_13_gram35_checked

private def box30343_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram28_right.bind (run row30343Orientation.signs 12 0x918475b481b4b17474b121308197319787b461a4b174a174))).map Grid.toRows)
private def box30343_13_gram42_run0 : Option (Grid 12) := box30343_13_gram42_run0Rows.map Grid.ofRows
private theorem box30343_13_gram42_run0_eq : (box30343_13_gram28_right.bind (run row30343Orientation.signs 12 0x918475b481b4b17474b121308197319787b461a4b174a174)) = box30343_13_gram42_run0 := by decide +kernel

private theorem box30343_13_gram42_run : box30343_13_gram28_right.bind (run row30343Orientation.signs 12 0x918475b481b4b17474b121308197319787b461a4b174a174) = box30343_13_gram42_run0 :=
  box30343_13_gram42_run0_eq

private def box30343_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram42_run0 0 0 1 7 (-12124390491693) false).map Grid.toRows)
private def box30343_13_gram42_left : Option (Grid 12) := box30343_13_gram42_leftRows.map Grid.ofRows
private theorem box30343_13_gram42_left_eq : splitChild? row30343Orientation.signs box30343_13_gram42_run0 0 0 1 7 (-12124390491693) false = box30343_13_gram42_left := by decide +kernel

private def box30343_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram42_run0 0 0 1 7 (-12124390491693) true).map Grid.toRows)
private def box30343_13_gram42_right : Option (Grid 12) := box30343_13_gram42_rightRows.map Grid.ofRows
private theorem box30343_13_gram42_right_eq : splitChild? row30343Orientation.signs box30343_13_gram42_run0 0 0 1 7 (-12124390491693) true = box30343_13_gram42_right := by decide +kernel

private theorem box30343_13_gram43_run : box30343_13_gram42_left.bind (run row30343Orientation.signs 0 0x0) = box30343_13_gram42_left :=
  run_from_zero row30343Orientation.signs 0 box30343_13_gram42_left

private def box30343_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram42_left 0 0 4 7 (-50516509792305) false).map Grid.toRows)
private def box30343_13_gram43_left : Option (Grid 12) := box30343_13_gram43_leftRows.map Grid.ofRows
private theorem box30343_13_gram43_left_eq : splitChild? row30343Orientation.signs box30343_13_gram42_left 0 0 4 7 (-50516509792305) false = box30343_13_gram43_left := by decide +kernel

private def box30343_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram42_left 0 0 4 7 (-50516509792305) true).map Grid.toRows)
private def box30343_13_gram43_right : Option (Grid 12) := box30343_13_gram43_rightRows.map Grid.ofRows
private theorem box30343_13_gram43_right_eq : splitChild? row30343Orientation.signs box30343_13_gram42_left 0 0 4 7 (-50516509792305) true = box30343_13_gram43_right := by decide +kernel

private def box30343_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram43_left.bind (run row30343Orientation.signs 30 0x72a1a291729192717251213072ba21a9319792a6a296a9b49184ba74a17475b174b1a9719271b25172512130321093b83197b38797b487b481b4b174))).map Grid.toRows)
private def box30343_13_gram44_run0 : Option (Grid 12) := box30343_13_gram44_run0Rows.map Grid.ofRows
private theorem box30343_13_gram44_run0_eq : (box30343_13_gram43_left.bind (run row30343Orientation.signs 30 0x72a1a291729192717251213072ba21a9319792a6a296a9b49184ba74a17475b174b1a9719271b25172512130321093b83197b38797b487b481b4b174)) = box30343_13_gram44_run0 := by decide +kernel

private theorem box30343_13_gram44_run : box30343_13_gram43_left.bind (run row30343Orientation.signs 30 0x72a1a291729192717251213072ba21a9319792a6a296a9b49184ba74a17475b174b1a9719271b25172512130321093b83197b38797b487b481b4b174) = box30343_13_gram44_run0 :=
  box30343_13_gram44_run0_eq

def box30343_13_gram44 : Tree 12 := .close 30 0x72a1a291729192717251213072ba21a9319792a6a296a9b49184ba74a17475b174b1a9719271b25172512130321093b83197b38797b487b481b4b174
private theorem box30343_13_gram44_checked : box30343_13_gram44.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram44_run (by decide +kernel)

private def box30343_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram43_right.bind (run row30343Orientation.signs 25 0x7043407170434031319772a675b4708354b1b041a0419041403193b843b876a8b397b387a8b497b487b48794ba74b174a174))).map Grid.toRows)
private def box30343_13_gram45_run0 : Option (Grid 12) := box30343_13_gram45_run0Rows.map Grid.ofRows
private theorem box30343_13_gram45_run0_eq : (box30343_13_gram43_right.bind (run row30343Orientation.signs 25 0x7043407170434031319772a675b4708354b1b041a0419041403193b843b876a8b397b387a8b497b487b48794ba74b174a174)) = box30343_13_gram45_run0 := by decide +kernel

private theorem box30343_13_gram45_run : box30343_13_gram43_right.bind (run row30343Orientation.signs 25 0x7043407170434031319772a675b4708354b1b041a0419041403193b843b876a8b397b387a8b497b487b48794ba74b174a174) = box30343_13_gram45_run0 :=
  box30343_13_gram45_run0_eq

private def box30343_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram45_run0 0 0 1 7 (-24642632544229) false).map Grid.toRows)
private def box30343_13_gram45_left : Option (Grid 12) := box30343_13_gram45_leftRows.map Grid.ofRows
private theorem box30343_13_gram45_left_eq : splitChild? row30343Orientation.signs box30343_13_gram45_run0 0 0 1 7 (-24642632544229) false = box30343_13_gram45_left := by decide +kernel

private def box30343_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram45_run0 0 0 1 7 (-24642632544229) true).map Grid.toRows)
private def box30343_13_gram45_right : Option (Grid 12) := box30343_13_gram45_rightRows.map Grid.ofRows
private theorem box30343_13_gram45_right_eq : splitChild? row30343Orientation.signs box30343_13_gram45_run0 0 0 1 7 (-24642632544229) true = box30343_13_gram45_right := by decide +kernel

private def box30343_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram45_left.bind (run row30343Orientation.signs 32 0x741040b970b4b0949084b07470939062605250714071652060a880b4b0547093807390626052a0b1547150714071705160a875b4b05470938073b04390626052a0b1547192719071507140717251b051705160a875b450b4a0b15471b05180312130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471))).map Grid.toRows)
private def box30343_13_gram46_run0 : Option (Grid 12) := box30343_13_gram46_run0Rows.map Grid.ofRows
private theorem box30343_13_gram46_run0_eq : (box30343_13_gram45_left.bind (run row30343Orientation.signs 32 0x741040b970b4b0949084b07470939062605250714071652060a880b4b0547093807390626052a0b1547150714071705160a875b4b05470938073b04390626052a0b1547192719071507140717251b051705160a875b450b4a0b15471b05180312130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471)) = box30343_13_gram46_run0 := by decide +kernel

private def box30343_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram46_run0.bind (run row30343Orientation.signs 32 0x741040b970b4b0949084b07470939062605250714071652060a880b4b0547093807390626052a0b1547150714071705160a875b4b05470938073b04390626052a0b1))).map Grid.toRows)
private def box30343_13_gram46_run32 : Option (Grid 12) := box30343_13_gram46_run32Rows.map Grid.ofRows
private theorem box30343_13_gram46_run32_eq : (box30343_13_gram46_run0.bind (run row30343Orientation.signs 32 0x741040b970b4b0949084b07470939062605250714071652060a880b4b0547093807390626052a0b1547150714071705160a875b4b05470938073b04390626052a0b1)) = box30343_13_gram46_run32 := by decide +kernel

private def box30343_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram46_run32.bind (run row30343Orientation.signs 1 0x7410))).map Grid.toRows)
private def box30343_13_gram46_run64 : Option (Grid 12) := box30343_13_gram46_run64Rows.map Grid.ofRows
private theorem box30343_13_gram46_run64_eq : (box30343_13_gram46_run32.bind (run row30343Orientation.signs 1 0x7410)) = box30343_13_gram46_run64 := by decide +kernel

private theorem box30343_13_gram46_run : box30343_13_gram45_left.bind (run row30343Orientation.signs 65 0x741040b970b4b0949084b07470939062605250714071652060a880b4b0547093807390626052a0b1547150714071705160a875b4b05470938073b04390626052a0b1547192719071507140717251b051705160a875b450b4a0b15471b05180312130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471) = box30343_13_gram46_run64 :=
  run_from_eq row30343Orientation.signs 32 33 0x741040b970b4b0949084b07470939062605250714071652060a880b4b0547093807390626052a0b1547150714071705160a875b4b05470938073b04390626052a0b1547192719071507140717251b051705160a875b450b4a0b15471b05180312130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471 box30343_13_gram46_run0_eq (run_from_eq row30343Orientation.signs 32 1 0x741040b970b4b0949084b07470939062605250714071652060a880b4b0547093807390626052a0b1547150714071705160a875b4b05470938073b04390626052a0b1 box30343_13_gram46_run32_eq (box30343_13_gram46_run64_eq))

def box30343_13_gram46 : Tree 12 := .close 65 0x741040b970b4b0949084b07470939062605250714071652060a880b4b0547093807390626052a0b1547150714071705160a875b4b05470938073b04390626052a0b1547192719071507140717251b051705160a875b450b4a0b15471b05180312130319775b450b4a89491845471b0515041a9b475b481b4b174a174b043a9715471
private theorem box30343_13_gram46_checked : box30343_13_gram46.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram46_run (by decide +kernel)

private def box30343_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram45_right.bind (run row30343Orientation.signs 32 0x9062605290715071652060a8a8948094a074709380739052605297b1a0b1b0917091957192719071507140717251213032103197a9b495b475b4918450747093905275b1a9719571547192717251b0515041903121303210319795b475b481b4b174a17475b154714071))).map Grid.toRows)
private def box30343_13_gram47_run0 : Option (Grid 12) := box30343_13_gram47_run0Rows.map Grid.ofRows
private theorem box30343_13_gram47_run0_eq : (box30343_13_gram45_right.bind (run row30343Orientation.signs 32 0x9062605290715071652060a8a8948094a074709380739052605297b1a0b1b0917091957192719071507140717251213032103197a9b495b475b4918450747093905275b1a9719571547192717251b0515041903121303210319795b475b481b4b174a17475b154714071)) = box30343_13_gram47_run0 := by decide +kernel

private def box30343_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram47_run0.bind (run row30343Orientation.signs 21 0x9062605290715071652060a8a8948094a074709380739052605297b1a0b1b09170919571927190715071))).map Grid.toRows)
private def box30343_13_gram47_run32 : Option (Grid 12) := box30343_13_gram47_run32Rows.map Grid.ofRows
private theorem box30343_13_gram47_run32_eq : (box30343_13_gram47_run0.bind (run row30343Orientation.signs 21 0x9062605290715071652060a8a8948094a074709380739052605297b1a0b1b09170919571927190715071)) = box30343_13_gram47_run32 := by decide +kernel

private theorem box30343_13_gram47_run : box30343_13_gram45_right.bind (run row30343Orientation.signs 53 0x9062605290715071652060a8a8948094a074709380739052605297b1a0b1b0917091957192719071507140717251213032103197a9b495b475b4918450747093905275b1a9719571547192717251b0515041903121303210319795b475b481b4b174a17475b154714071) = box30343_13_gram47_run32 :=
  run_from_eq row30343Orientation.signs 32 21 0x9062605290715071652060a8a8948094a074709380739052605297b1a0b1b0917091957192719071507140717251213032103197a9b495b475b4918450747093905275b1a9719571547192717251b0515041903121303210319795b475b481b4b174a17475b154714071 box30343_13_gram47_run0_eq (box30343_13_gram47_run32_eq)

def box30343_13_gram47 : Tree 12 := .close 53 0x9062605290715071652060a8a8948094a074709380739052605297b1a0b1b0917091957192719071507140717251213032103197a9b495b475b4918450747093905275b1a9719571547192717251b0515041903121303210319795b475b481b4b174a17475b154714071
private theorem box30343_13_gram47_checked : box30343_13_gram47.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram47_run (by decide +kernel)

def box30343_13_gram45 : Tree 12 := .split 25 0x7043407170434031319772a675b4708354b1b041a0419041403193b843b876a8b397b387a8b497b487b48794ba74b174a174 1 7 (-24642632544229) box30343_13_gram46 box30343_13_gram47
private theorem box30343_13_gram45_checked : box30343_13_gram45.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram45_run box30343_13_gram45_left_eq box30343_13_gram45_right_eq box30343_13_gram46_checked box30343_13_gram47_checked

def box30343_13_gram43 : Tree 12 := .split 0 0x0 4 7 (-50516509792305) box30343_13_gram44 box30343_13_gram45
private theorem box30343_13_gram43_checked : box30343_13_gram43.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram43_run box30343_13_gram43_left_eq box30343_13_gram43_right_eq box30343_13_gram44_checked box30343_13_gram45_checked

private def box30343_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram42_right.bind (run row30343Orientation.signs 32 0x9052953292719071507153415340213053107210321021a943b8a29672b5a9b450747093906297b160b140b1ba719271b2517251b0512130321093b8b6a861a8b39731972197b38772b5a8b497b487b495b475b4a1b470b491849084ba749574b04397b175b174b154b1b0814081ba715471b2517251a94180312130321043b8b3973197b38797b487b475b4a1b481b48794b174a174917474b1ba715471))).map Grid.toRows)
private def box30343_13_gram48_run0 : Option (Grid 12) := box30343_13_gram48_run0Rows.map Grid.ofRows
private theorem box30343_13_gram48_run0_eq : (box30343_13_gram42_right.bind (run row30343Orientation.signs 32 0x9052953292719071507153415340213053107210321021a943b8a29672b5a9b450747093906297b160b140b1ba719271b2517251b0512130321093b8b6a861a8b39731972197b38772b5a8b497b487b495b475b4a1b470b491849084ba749574b04397b175b174b154b1b0814081ba715471b2517251a94180312130321043b8b3973197b38797b487b475b4a1b481b48794b174a174917474b1ba715471)) = box30343_13_gram48_run0 := by decide +kernel

private def box30343_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram48_run0.bind (run row30343Orientation.signs 32 0x9052953292719071507153415340213053107210321021a943b8a29672b5a9b450747093906297b160b140b1ba719271b2517251b0512130321093b8b6a861a8b39731972197b38772b5a8b497b487b495b475b4a1b470b491849084ba74))).map Grid.toRows)
private def box30343_13_gram48_run32 : Option (Grid 12) := box30343_13_gram48_run32Rows.map Grid.ofRows
private theorem box30343_13_gram48_run32_eq : (box30343_13_gram48_run0.bind (run row30343Orientation.signs 32 0x9052953292719071507153415340213053107210321021a943b8a29672b5a9b450747093906297b160b140b1ba719271b2517251b0512130321093b8b6a861a8b39731972197b38772b5a8b497b487b495b475b4a1b470b491849084ba74)) = box30343_13_gram48_run32 := by decide +kernel

private def box30343_13_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram48_run32.bind (run row30343Orientation.signs 15 0x9052953292719071507153415340213053107210321021a943b8a29672b5))).map Grid.toRows)
private def box30343_13_gram48_run64 : Option (Grid 12) := box30343_13_gram48_run64Rows.map Grid.ofRows
private theorem box30343_13_gram48_run64_eq : (box30343_13_gram48_run32.bind (run row30343Orientation.signs 15 0x9052953292719071507153415340213053107210321021a943b8a29672b5)) = box30343_13_gram48_run64 := by decide +kernel

private theorem box30343_13_gram48_run : box30343_13_gram42_right.bind (run row30343Orientation.signs 79 0x9052953292719071507153415340213053107210321021a943b8a29672b5a9b450747093906297b160b140b1ba719271b2517251b0512130321093b8b6a861a8b39731972197b38772b5a8b497b487b495b475b4a1b470b491849084ba749574b04397b175b174b154b1b0814081ba715471b2517251a94180312130321043b8b3973197b38797b487b475b4a1b481b48794b174a174917474b1ba715471) = box30343_13_gram48_run64 :=
  run_from_eq row30343Orientation.signs 32 47 0x9052953292719071507153415340213053107210321021a943b8a29672b5a9b450747093906297b160b140b1ba719271b2517251b0512130321093b8b6a861a8b39731972197b38772b5a8b497b487b495b475b4a1b470b491849084ba749574b04397b175b174b154b1b0814081ba715471b2517251a94180312130321043b8b3973197b38797b487b475b4a1b481b48794b174a174917474b1ba715471 box30343_13_gram48_run0_eq (run_from_eq row30343Orientation.signs 32 15 0x9052953292719071507153415340213053107210321021a943b8a29672b5a9b450747093906297b160b140b1ba719271b2517251b0512130321093b8b6a861a8b39731972197b38772b5a8b497b487b495b475b4a1b470b491849084ba74 box30343_13_gram48_run32_eq (box30343_13_gram48_run64_eq))

def box30343_13_gram48 : Tree 12 := .close 79 0x9052953292719071507153415340213053107210321021a943b8a29672b5a9b450747093906297b160b140b1ba719271b2517251b0512130321093b8b6a861a8b39731972197b38772b5a8b497b487b495b475b4a1b470b491849084ba749574b04397b175b174b154b1b0814081ba715471b2517251a94180312130321043b8b3973197b38797b487b475b4a1b481b48794b174a174917474b1ba715471
private theorem box30343_13_gram48_checked : box30343_13_gram48.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram48_run (by decide +kernel)

def box30343_13_gram42 : Tree 12 := .split 12 0x918475b481b4b17474b121308197319787b461a4b174a174 1 7 (-12124390491693) box30343_13_gram43 box30343_13_gram48
private theorem box30343_13_gram42_checked : box30343_13_gram42.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram42_run box30343_13_gram42_left_eq box30343_13_gram42_right_eq box30343_13_gram43_checked box30343_13_gram48_checked

def box30343_13_gram28 : Tree 12 := .split 0 0x0 1 7 (-37160874596764) box30343_13_gram29 box30343_13_gram42
theorem box30343_13_gram28_checked : box30343_13_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram28_run box30343_13_gram28_left_eq box30343_13_gram28_right_eq box30343_13_gram29_checked box30343_13_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
