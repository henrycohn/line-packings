module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box12.Bounds

/-! # Gram checks for row 30343 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_12_gram26_run : box30343_12_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_12_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_12_gram0_right

private def box30343_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram0_right 0 0 1 7 (-33996994634172) false).map Grid.toRows)
private def box30343_12_gram26_left : Option (Grid 12) := box30343_12_gram26_leftRows.map Grid.ofRows
private theorem box30343_12_gram26_left_eq : splitChild? row30343Orientation.signs box30343_12_gram0_right 0 0 1 7 (-33996994634172) false = box30343_12_gram26_left := by decide +kernel

private def box30343_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram0_right 0 0 1 7 (-33996994634172) true).map Grid.toRows)
private def box30343_12_gram26_right : Option (Grid 12) := box30343_12_gram26_rightRows.map Grid.ofRows
private theorem box30343_12_gram26_right_eq : splitChild? row30343Orientation.signs box30343_12_gram0_right 0 0 1 7 (-33996994634172) true = box30343_12_gram26_right := by decide +kernel

private theorem box30343_12_gram27_run : box30343_12_gram26_left.bind (run row30343Orientation.signs 0 0x0) = box30343_12_gram26_left :=
  run_from_zero row30343Orientation.signs 0 box30343_12_gram26_left

private def box30343_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram26_left 0 0 4 7 (-72665008770827) false).map Grid.toRows)
private def box30343_12_gram27_left : Option (Grid 12) := box30343_12_gram27_leftRows.map Grid.ofRows
private theorem box30343_12_gram27_left_eq : splitChild? row30343Orientation.signs box30343_12_gram26_left 0 0 4 7 (-72665008770827) false = box30343_12_gram27_left := by decide +kernel

private def box30343_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram26_left 0 0 4 7 (-72665008770827) true).map Grid.toRows)
private def box30343_12_gram27_right : Option (Grid 12) := box30343_12_gram27_rightRows.map Grid.ofRows
private theorem box30343_12_gram27_right_eq : splitChild? row30343Orientation.signs box30343_12_gram26_left 0 0 4 7 (-72665008770827) true = box30343_12_gram27_right := by decide +kernel

private def box30343_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram27_left.bind (run row30343Orientation.signs 26 0x3197a9b497b481b4ba74b1747691a04174ba61a89184ba74a17474baa9b843b8439775b481b471b481a461a4ba74b374b174a174))).map Grid.toRows)
private def box30343_12_gram28_run0 : Option (Grid 12) := box30343_12_gram28_run0Rows.map Grid.ofRows
private theorem box30343_12_gram28_run0_eq : (box30343_12_gram27_left.bind (run row30343Orientation.signs 26 0x3197a9b497b481b4ba74b1747691a04174ba61a89184ba74a17474baa9b843b8439775b481b471b481a461a4ba74b374b174a174)) = box30343_12_gram28_run0 := by decide +kernel

private theorem box30343_12_gram28_run : box30343_12_gram27_left.bind (run row30343Orientation.signs 26 0x3197a9b497b481b4ba74b1747691a04174ba61a89184ba74a17474baa9b843b8439775b481b471b481a461a4ba74b374b174a174) = box30343_12_gram28_run0 :=
  box30343_12_gram28_run0_eq

private def box30343_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram28_run0 0 0 1 7 (-62929800786028) false).map Grid.toRows)
private def box30343_12_gram28_left : Option (Grid 12) := box30343_12_gram28_leftRows.map Grid.ofRows
private theorem box30343_12_gram28_left_eq : splitChild? row30343Orientation.signs box30343_12_gram28_run0 0 0 1 7 (-62929800786028) false = box30343_12_gram28_left := by decide +kernel

private def box30343_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram28_run0 0 0 1 7 (-62929800786028) true).map Grid.toRows)
private def box30343_12_gram28_right : Option (Grid 12) := box30343_12_gram28_rightRows.map Grid.ofRows
private theorem box30343_12_gram28_right_eq : splitChild? row30343Orientation.signs box30343_12_gram28_run0 0 0 1 7 (-62929800786028) true = box30343_12_gram28_right := by decide +kernel

private def box30343_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram28_left.bind (run row30343Orientation.signs 16 0x725175b4b694a39464a8a89474ba64a9a9b49184ba7454b154719041403174ba))).map Grid.toRows)
private def box30343_12_gram29_run0 : Option (Grid 12) := box30343_12_gram29_run0Rows.map Grid.ofRows
private theorem box30343_12_gram29_run0_eq : (box30343_12_gram28_left.bind (run row30343Orientation.signs 16 0x725175b4b694a39464a8a89474ba64a9a9b49184ba7454b154719041403174ba)) = box30343_12_gram29_run0 := by decide +kernel

private theorem box30343_12_gram29_run : box30343_12_gram28_left.bind (run row30343Orientation.signs 16 0x725175b4b694a39464a8a89474ba64a9a9b49184ba7454b154719041403174ba) = box30343_12_gram29_run0 :=
  box30343_12_gram29_run0_eq

private def box30343_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram29_run0 0 0 4 7 (-86700261569051) false).map Grid.toRows)
private def box30343_12_gram29_left : Option (Grid 12) := box30343_12_gram29_leftRows.map Grid.ofRows
private theorem box30343_12_gram29_left_eq : splitChild? row30343Orientation.signs box30343_12_gram29_run0 0 0 4 7 (-86700261569051) false = box30343_12_gram29_left := by decide +kernel

private def box30343_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram29_run0 0 0 4 7 (-86700261569051) true).map Grid.toRows)
private def box30343_12_gram29_right : Option (Grid 12) := box30343_12_gram29_rightRows.map Grid.ofRows
private theorem box30343_12_gram29_right_eq : splitChild? row30343Orientation.signs box30343_12_gram29_run0 0 0 4 7 (-86700261569051) true = box30343_12_gram29_right := by decide +kernel

private def box30343_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram29_left.bind (run row30343Orientation.signs 32 0x70b550b4b074b064b05470934093b04390625062605275b154b160b1b091547150419231903140312130321074ba64a961a993b843b8b6a865a864a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b475b481b491a4ba74b174a174b074))).map Grid.toRows)
private def box30343_12_gram30_run0 : Option (Grid 12) := box30343_12_gram30_run0Rows.map Grid.ofRows
private theorem box30343_12_gram30_run0_eq : (box30343_12_gram29_left.bind (run row30343Orientation.signs 32 0x70b550b4b074b064b05470934093b04390625062605275b154b160b1b091547150419231903140312130321074ba64a961a993b843b8b6a865a864a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b475b481b491a4ba74b174a174b074)) = box30343_12_gram30_run0 := by decide +kernel

private def box30343_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram30_run0.bind (run row30343Orientation.signs 19 0x70b550b4b074b064b05470934093b04390625062605275b154b160b1b0915471504192319031))).map Grid.toRows)
private def box30343_12_gram30_run32 : Option (Grid 12) := box30343_12_gram30_run32Rows.map Grid.ofRows
private theorem box30343_12_gram30_run32_eq : (box30343_12_gram30_run0.bind (run row30343Orientation.signs 19 0x70b550b4b074b064b05470934093b04390625062605275b154b160b1b0915471504192319031)) = box30343_12_gram30_run32 := by decide +kernel

private theorem box30343_12_gram30_run : box30343_12_gram29_left.bind (run row30343Orientation.signs 51 0x70b550b4b074b064b05470934093b04390625062605275b154b160b1b091547150419231903140312130321074ba64a961a993b843b8b6a865a864a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b475b481b491a4ba74b174a174b074) = box30343_12_gram30_run32 :=
  run_from_eq row30343Orientation.signs 32 19 0x70b550b4b074b064b05470934093b04390625062605275b154b160b1b091547150419231903140312130321074ba64a961a993b843b8b6a865a864a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b475b481b491a4ba74b174a174b074 box30343_12_gram30_run0_eq (box30343_12_gram30_run32_eq)

def box30343_12_gram30 : Tree 12 := .close 51 0x70b550b4b074b064b05470934093b04390625062605275b154b160b1b091547150419231903140312130321074ba64a961a993b843b8b6a865a864a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b475b481b491a4ba74b174a174b074
private theorem box30343_12_gram30_checked : box30343_12_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram30_run (by decide +kernel)

private def box30343_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram29_right.bind (run row30343Orientation.signs 32 0x706470939062605260b1b09150419231903140312130321064a961a993b843b876a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b4ba74b1746174b074))).map Grid.toRows)
private def box30343_12_gram31_run0 : Option (Grid 12) := box30343_12_gram31_run0Rows.map Grid.ofRows
private theorem box30343_12_gram31_run0_eq : (box30343_12_gram29_right.bind (run row30343Orientation.signs 32 0x706470939062605260b1b09150419231903140312130321064a961a993b843b876a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b4ba74b1746174b074)) = box30343_12_gram31_run0 := by decide +kernel

private def box30343_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram31_run0.bind (run row30343Orientation.signs 2 0x70647093))).map Grid.toRows)
private def box30343_12_gram31_run32 : Option (Grid 12) := box30343_12_gram31_run32Rows.map Grid.ofRows
private theorem box30343_12_gram31_run32_eq : (box30343_12_gram31_run0.bind (run row30343Orientation.signs 2 0x70647093)) = box30343_12_gram31_run32 := by decide +kernel

private theorem box30343_12_gram31_run : box30343_12_gram29_right.bind (run row30343Orientation.signs 34 0x706470939062605260b1b09150419231903140312130321064a961a993b843b876a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b4ba74b1746174b074) = box30343_12_gram31_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0x706470939062605260b1b09150419231903140312130321064a961a993b843b876a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b4ba74b1746174b074 box30343_12_gram31_run0_eq (box30343_12_gram31_run32_eq)

def box30343_12_gram31 : Tree 12 := .close 34 0x706470939062605260b1b09150419231903140312130321064a961a993b843b876a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b4ba74b1746174b074
private theorem box30343_12_gram31_checked : box30343_12_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram31_run (by decide +kernel)

def box30343_12_gram29 : Tree 12 := .split 16 0x725175b4b694a39464a8a89474ba64a9a9b49184ba7454b154719041403174ba 4 7 (-86700261569051) box30343_12_gram30 box30343_12_gram31
private theorem box30343_12_gram29_checked : box30343_12_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram29_run box30343_12_gram29_left_eq box30343_12_gram29_right_eq box30343_12_gram30_checked box30343_12_gram31_checked

private def box30343_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram28_right.bind (run row30343Orientation.signs 32 0x109790a697b4918470939062605274b1a0b160b1b091ba7150419231903140312130321061a993b843b8b6a865a861a831b731972197b38792a6a9b497b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031))).map Grid.toRows)
private def box30343_12_gram32_run0 : Option (Grid 12) := box30343_12_gram32_run0Rows.map Grid.ofRows
private theorem box30343_12_gram32_run0_eq : (box30343_12_gram28_right.bind (run row30343Orientation.signs 32 0x109790a697b4918470939062605274b1a0b160b1b091ba7150419231903140312130321061a993b843b8b6a865a861a831b731972197b38792a6a9b497b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031)) = box30343_12_gram32_run0 := by decide +kernel

private def box30343_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram32_run0.bind (run row30343Orientation.signs 14 0x109790a697b4918470939062605274b1a0b160b1b091ba7150419231))).map Grid.toRows)
private def box30343_12_gram32_run32 : Option (Grid 12) := box30343_12_gram32_run32Rows.map Grid.ofRows
private theorem box30343_12_gram32_run32_eq : (box30343_12_gram32_run0.bind (run row30343Orientation.signs 14 0x109790a697b4918470939062605274b1a0b160b1b091ba7150419231)) = box30343_12_gram32_run32 := by decide +kernel

private theorem box30343_12_gram32_run : box30343_12_gram28_right.bind (run row30343Orientation.signs 46 0x109790a697b4918470939062605274b1a0b160b1b091ba7150419231903140312130321061a993b843b8b6a865a861a831b731972197b38792a6a9b497b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031) = box30343_12_gram32_run32 :=
  run_from_eq row30343Orientation.signs 32 14 0x109790a697b4918470939062605274b1a0b160b1b091ba7150419231903140312130321061a993b843b8b6a865a861a831b731972197b38792a6a9b497b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031 box30343_12_gram32_run0_eq (box30343_12_gram32_run32_eq)

def box30343_12_gram32 : Tree 12 := .close 46 0x109790a697b4918470939062605274b1a0b160b1b091ba7150419231903140312130321061a993b843b8b6a865a861a831b731972197b38792a6a9b497b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031
private theorem box30343_12_gram32_checked : box30343_12_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram32_run (by decide +kernel)

def box30343_12_gram28 : Tree 12 := .split 26 0x3197a9b497b481b4ba74b1747691a04174ba61a89184ba74a17474baa9b843b8439775b481b471b481a461a4ba74b374b174a174 1 7 (-62929800786028) box30343_12_gram29 box30343_12_gram32
private theorem box30343_12_gram28_checked : box30343_12_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram28_run box30343_12_gram28_left_eq box30343_12_gram28_right_eq box30343_12_gram29_checked box30343_12_gram32_checked

private theorem box30343_12_gram33_run : box30343_12_gram27_right.bind (run row30343Orientation.signs 0 0x0) = box30343_12_gram27_right :=
  run_from_zero row30343Orientation.signs 0 box30343_12_gram27_right

private def box30343_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram27_right 0 0 1 7 (-59742392547902) false).map Grid.toRows)
private def box30343_12_gram33_left : Option (Grid 12) := box30343_12_gram33_leftRows.map Grid.ofRows
private theorem box30343_12_gram33_left_eq : splitChild? row30343Orientation.signs box30343_12_gram27_right 0 0 1 7 (-59742392547902) false = box30343_12_gram33_left := by decide +kernel

private def box30343_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram27_right 0 0 1 7 (-59742392547902) true).map Grid.toRows)
private def box30343_12_gram33_right : Option (Grid 12) := box30343_12_gram33_rightRows.map Grid.ofRows
private theorem box30343_12_gram33_right_eq : splitChild? row30343Orientation.signs box30343_12_gram27_right 0 0 1 7 (-59742392547902) true = box30343_12_gram33_right := by decide +kernel

private def box30343_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram33_left.bind (run row30343Orientation.signs 3 0x75b454b1b174))).map Grid.toRows)
private def box30343_12_gram34_run0 : Option (Grid 12) := box30343_12_gram34_run0Rows.map Grid.ofRows
private theorem box30343_12_gram34_run0_eq : (box30343_12_gram33_left.bind (run row30343Orientation.signs 3 0x75b454b1b174)) = box30343_12_gram34_run0 := by decide +kernel

private theorem box30343_12_gram34_run : box30343_12_gram33_left.bind (run row30343Orientation.signs 3 0x75b454b1b174) = box30343_12_gram34_run0 :=
  box30343_12_gram34_run0_eq

private def box30343_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram34_run0 0 0 4 7 (-49626585127643) false).map Grid.toRows)
private def box30343_12_gram34_left : Option (Grid 12) := box30343_12_gram34_leftRows.map Grid.ofRows
private theorem box30343_12_gram34_left_eq : splitChild? row30343Orientation.signs box30343_12_gram34_run0 0 0 4 7 (-49626585127643) false = box30343_12_gram34_left := by decide +kernel

private def box30343_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram34_run0 0 0 4 7 (-49626585127643) true).map Grid.toRows)
private def box30343_12_gram34_right : Option (Grid 12) := box30343_12_gram34_rightRows.map Grid.ofRows
private theorem box30343_12_gram34_right_eq : splitChild? row30343Orientation.signs box30343_12_gram34_run0 0 0 4 7 (-49626585127643) true = box30343_12_gram34_right := by decide +kernel

private def box30343_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram34_left.bind (run row30343Orientation.signs 32 0x7064709397836052769150919031403131909130931065a890a6a5b495b485b460b46052a0b195715471b05165a8a5b475b4b0435043547190314031531061a9b6a876a864a853b7319775b4a8949184547190415041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b461a4ba74b174a174))).map Grid.toRows)
private def box30343_12_gram35_run0 : Option (Grid 12) := box30343_12_gram35_run0Rows.map Grid.ofRows
private theorem box30343_12_gram35_run0_eq : (box30343_12_gram34_left.bind (run row30343Orientation.signs 32 0x7064709397836052769150919031403131909130931065a890a6a5b495b485b460b46052a0b195715471b05165a8a5b475b4b0435043547190314031531061a9b6a876a864a853b7319775b4a8949184547190415041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b461a4ba74b174a174)) = box30343_12_gram35_run0 := by decide +kernel

private def box30343_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram35_run0.bind (run row30343Orientation.signs 32 0x7064709397836052769150919031403131909130931065a890a6a5b495b485b460b46052a0b195715471b05165a8a5b475b4b0435043547190314031531061a9b6a876a8))).map Grid.toRows)
private def box30343_12_gram35_run32 : Option (Grid 12) := box30343_12_gram35_run32Rows.map Grid.ofRows
private theorem box30343_12_gram35_run32_eq : (box30343_12_gram35_run0.bind (run row30343Orientation.signs 32 0x7064709397836052769150919031403131909130931065a890a6a5b495b485b460b46052a0b195715471b05165a8a5b475b4b0435043547190314031531061a9b6a876a8)) = box30343_12_gram35_run32 := by decide +kernel

private def box30343_12_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram35_run32.bind (run row30343Orientation.signs 2 0x70647093))).map Grid.toRows)
private def box30343_12_gram35_run64 : Option (Grid 12) := box30343_12_gram35_run64Rows.map Grid.ofRows
private theorem box30343_12_gram35_run64_eq : (box30343_12_gram35_run32.bind (run row30343Orientation.signs 2 0x70647093)) = box30343_12_gram35_run64 := by decide +kernel

private theorem box30343_12_gram35_run : box30343_12_gram34_left.bind (run row30343Orientation.signs 66 0x7064709397836052769150919031403131909130931065a890a6a5b495b485b460b46052a0b195715471b05165a8a5b475b4b0435043547190314031531061a9b6a876a864a853b7319775b4a8949184547190415041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b461a4ba74b174a174) = box30343_12_gram35_run64 :=
  run_from_eq row30343Orientation.signs 32 34 0x7064709397836052769150919031403131909130931065a890a6a5b495b485b460b46052a0b195715471b05165a8a5b475b4b0435043547190314031531061a9b6a876a864a853b7319775b4a8949184547190415041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b461a4ba74b174a174 box30343_12_gram35_run0_eq (run_from_eq row30343Orientation.signs 32 2 0x7064709397836052769150919031403131909130931065a890a6a5b495b485b460b46052a0b195715471b05165a8a5b475b4b0435043547190314031531061a9b6a876a8 box30343_12_gram35_run32_eq (box30343_12_gram35_run64_eq))

def box30343_12_gram35 : Tree 12 := .close 66 0x7064709397836052769150919031403131909130931065a890a6a5b495b485b460b46052a0b195715471b05165a8a5b475b4b0435043547190314031531061a9b6a876a864a853b7319775b4a8949184547190415041403164a93197a9b475b481b4917454b1b041a0414031a9b893b843b881973197b38797b487b461a4ba74b174a174
private theorem box30343_12_gram35_checked : box30343_12_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram35_run (by decide +kernel)

private def box30343_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram34_right.bind (run row30343Orientation.signs 32 0x85747583875354715310539795b485b475b450435471403153105397319795b475b49584917454715041403193b843b853b7b3973197b38797b487b475b487945471))).map Grid.toRows)
private def box30343_12_gram36_run0 : Option (Grid 12) := box30343_12_gram36_run0Rows.map Grid.ofRows
private theorem box30343_12_gram36_run0_eq : (box30343_12_gram34_right.bind (run row30343Orientation.signs 32 0x85747583875354715310539795b485b475b450435471403153105397319795b475b49584917454715041403193b843b853b7b3973197b38797b487b475b487945471)) = box30343_12_gram36_run0 := by decide +kernel

private def box30343_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram36_run0.bind (run row30343Orientation.signs 1 0x8574))).map Grid.toRows)
private def box30343_12_gram36_run32 : Option (Grid 12) := box30343_12_gram36_run32Rows.map Grid.ofRows
private theorem box30343_12_gram36_run32_eq : (box30343_12_gram36_run0.bind (run row30343Orientation.signs 1 0x8574)) = box30343_12_gram36_run32 := by decide +kernel

private theorem box30343_12_gram36_run : box30343_12_gram34_right.bind (run row30343Orientation.signs 33 0x85747583875354715310539795b485b475b450435471403153105397319795b475b49584917454715041403193b843b853b7b3973197b38797b487b475b487945471) = box30343_12_gram36_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x85747583875354715310539795b485b475b450435471403153105397319795b475b49584917454715041403193b843b853b7b3973197b38797b487b475b487945471 box30343_12_gram36_run0_eq (box30343_12_gram36_run32_eq)

def box30343_12_gram36 : Tree 12 := .close 33 0x85747583875354715310539795b485b475b450435471403153105397319795b475b49584917454715041403193b843b853b7b3973197b38797b487b475b487945471
private theorem box30343_12_gram36_checked : box30343_12_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram36_run (by decide +kernel)

def box30343_12_gram34 : Tree 12 := .split 3 0x75b454b1b174 4 7 (-49626585127643) box30343_12_gram35 box30343_12_gram36
private theorem box30343_12_gram34_checked : box30343_12_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram34_run box30343_12_gram34_left_eq box30343_12_gram34_right_eq box30343_12_gram35_checked box30343_12_gram36_checked

private def box30343_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram33_right.bind (run row30343Orientation.signs 2 0x54b1b174))).map Grid.toRows)
private def box30343_12_gram37_run0 : Option (Grid 12) := box30343_12_gram37_run0Rows.map Grid.ofRows
private theorem box30343_12_gram37_run0_eq : (box30343_12_gram33_right.bind (run row30343Orientation.signs 2 0x54b1b174)) = box30343_12_gram37_run0 := by decide +kernel

private theorem box30343_12_gram37_run : box30343_12_gram33_right.bind (run row30343Orientation.signs 2 0x54b1b174) = box30343_12_gram37_run0 :=
  box30343_12_gram37_run0_eq

private def box30343_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram37_run0 0 0 4 7 (-49626585127643) false).map Grid.toRows)
private def box30343_12_gram37_left : Option (Grid 12) := box30343_12_gram37_leftRows.map Grid.ofRows
private theorem box30343_12_gram37_left_eq : splitChild? row30343Orientation.signs box30343_12_gram37_run0 0 0 4 7 (-49626585127643) false = box30343_12_gram37_left := by decide +kernel

private def box30343_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram37_run0 0 0 4 7 (-49626585127643) true).map Grid.toRows)
private def box30343_12_gram37_right : Option (Grid 12) := box30343_12_gram37_rightRows.map Grid.ofRows
private theorem box30343_12_gram37_right_eq : splitChild? row30343Orientation.signs box30343_12_gram37_run0 0 0 4 7 (-49626585127643) true = box30343_12_gram37_right := by decide +kernel

private def box30343_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram37_left.bind (run row30343Orientation.signs 32 0x95329571927172517210321072ba53b7a29695b475b421937093b24390626032427192314231321063b8b6a82193213032103197219792a6a9b49184908454b172514251803140312130a9b893b843b83197b387a8b497b487b475b491b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_12_gram38_run0 : Option (Grid 12) := box30343_12_gram38_run0Rows.map Grid.ofRows
private theorem box30343_12_gram38_run0_eq : (box30343_12_gram37_left.bind (run row30343Orientation.signs 32 0x95329571927172517210321072ba53b7a29695b475b421937093b24390626032427192314231321063b8b6a82193213032103197219792a6a9b49184908454b172514251803140312130a9b893b843b83197b387a8b497b487b475b491b481b481a4ba74b174a174)) = box30343_12_gram38_run0 := by decide +kernel

private def box30343_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram38_run0.bind (run row30343Orientation.signs 20 0x95329571927172517210321072ba53b7a29695b475b421937093b243906260324271923142313210))).map Grid.toRows)
private def box30343_12_gram38_run32 : Option (Grid 12) := box30343_12_gram38_run32Rows.map Grid.ofRows
private theorem box30343_12_gram38_run32_eq : (box30343_12_gram38_run0.bind (run row30343Orientation.signs 20 0x95329571927172517210321072ba53b7a29695b475b421937093b243906260324271923142313210)) = box30343_12_gram38_run32 := by decide +kernel

private theorem box30343_12_gram38_run : box30343_12_gram37_left.bind (run row30343Orientation.signs 52 0x95329571927172517210321072ba53b7a29695b475b421937093b24390626032427192314231321063b8b6a82193213032103197219792a6a9b49184908454b172514251803140312130a9b893b843b83197b387a8b497b487b475b491b481b481a4ba74b174a174) = box30343_12_gram38_run32 :=
  run_from_eq row30343Orientation.signs 32 20 0x95329571927172517210321072ba53b7a29695b475b421937093b24390626032427192314231321063b8b6a82193213032103197219792a6a9b49184908454b172514251803140312130a9b893b843b83197b387a8b497b487b475b491b481b481a4ba74b174a174 box30343_12_gram38_run0_eq (box30343_12_gram38_run32_eq)

def box30343_12_gram38 : Tree 12 := .close 52 0x95329571927172517210321072ba53b7a29695b475b421937093b24390626032427192314231321063b8b6a82193213032103197219792a6a9b49184908454b172514251803140312130a9b893b843b83197b387a8b497b487b475b491b481b481a4ba74b174a174
private theorem box30343_12_gram38_checked : box30343_12_gram38.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram38_run (by decide +kernel)

private def box30343_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram37_right.bind (run row30343Orientation.signs 32 0x907390626052927172517051213093b865a860a83295a085a5b495b485b475b453b45084b35475838073a0b15471b0517051531085b475b450435471531075b453b4504395715471403153b75397319775b4908491748073b0435471b041a041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174))).map Grid.toRows)
private def box30343_12_gram39_run0 : Option (Grid 12) := box30343_12_gram39_run0Rows.map Grid.ofRows
private theorem box30343_12_gram39_run0_eq : (box30343_12_gram37_right.bind (run row30343Orientation.signs 32 0x907390626052927172517051213093b865a860a83295a085a5b495b485b475b453b45084b35475838073a0b15471b0517051531085b475b450435471531075b453b4504395715471403153b75397319775b4908491748073b0435471b041a041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174)) = box30343_12_gram39_run0 := by decide +kernel

private def box30343_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram39_run0.bind (run row30343Orientation.signs 30 0x907390626052927172517051213093b865a860a83295a085a5b495b485b475b453b45084b35475838073a0b15471b0517051531085b475b450435471))).map Grid.toRows)
private def box30343_12_gram39_run32 : Option (Grid 12) := box30343_12_gram39_run32Rows.map Grid.ofRows
private theorem box30343_12_gram39_run32_eq : (box30343_12_gram39_run0.bind (run row30343Orientation.signs 30 0x907390626052927172517051213093b865a860a83295a085a5b495b485b475b453b45084b35475838073a0b15471b0517051531085b475b450435471)) = box30343_12_gram39_run32 := by decide +kernel

private theorem box30343_12_gram39_run : box30343_12_gram37_right.bind (run row30343Orientation.signs 62 0x907390626052927172517051213093b865a860a83295a085a5b495b485b475b453b45084b35475838073a0b15471b0517051531085b475b450435471531075b453b4504395715471403153b75397319775b4908491748073b0435471b041a041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174) = box30343_12_gram39_run32 :=
  run_from_eq row30343Orientation.signs 32 30 0x907390626052927172517051213093b865a860a83295a085a5b495b485b475b453b45084b35475838073a0b15471b0517051531085b475b450435471531075b453b4504395715471403153b75397319775b4908491748073b0435471b041a041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174 box30343_12_gram39_run0_eq (box30343_12_gram39_run32_eq)

def box30343_12_gram39 : Tree 12 := .close 62 0x907390626052927172517051213093b865a860a83295a085a5b495b485b475b453b45084b35475838073a0b15471b0517051531085b475b450435471531075b453b4504395715471403153b75397319775b4908491748073b0435471b041a041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a174
private theorem box30343_12_gram39_checked : box30343_12_gram39.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram39_run (by decide +kernel)

def box30343_12_gram37 : Tree 12 := .split 2 0x54b1b174 4 7 (-49626585127643) box30343_12_gram38 box30343_12_gram39
private theorem box30343_12_gram37_checked : box30343_12_gram37.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram37_run box30343_12_gram37_left_eq box30343_12_gram37_right_eq box30343_12_gram38_checked box30343_12_gram39_checked

def box30343_12_gram33 : Tree 12 := .split 0 0x0 1 7 (-59742392547902) box30343_12_gram34 box30343_12_gram37
private theorem box30343_12_gram33_checked : box30343_12_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram33_run box30343_12_gram33_left_eq box30343_12_gram33_right_eq box30343_12_gram34_checked box30343_12_gram37_checked

def box30343_12_gram27 : Tree 12 := .split 0 0x0 4 7 (-72665008770827) box30343_12_gram28 box30343_12_gram33
private theorem box30343_12_gram27_checked : box30343_12_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram27_run box30343_12_gram27_left_eq box30343_12_gram27_right_eq box30343_12_gram28_checked box30343_12_gram33_checked

private def box30343_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram26_right.bind (run row30343Orientation.signs 12 0x918475b481b4b17474b121308197319787b461a4b174a174))).map Grid.toRows)
private def box30343_12_gram40_run0 : Option (Grid 12) := box30343_12_gram40_run0Rows.map Grid.ofRows
private theorem box30343_12_gram40_run0_eq : (box30343_12_gram26_right.bind (run row30343Orientation.signs 12 0x918475b481b4b17474b121308197319787b461a4b174a174)) = box30343_12_gram40_run0 := by decide +kernel

private theorem box30343_12_gram40_run : box30343_12_gram26_right.bind (run row30343Orientation.signs 12 0x918475b481b4b17474b121308197319787b461a4b174a174) = box30343_12_gram40_run0 :=
  box30343_12_gram40_run0_eq

private def box30343_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram40_run0 0 0 1 7 (-8251596720442) false).map Grid.toRows)
private def box30343_12_gram40_left : Option (Grid 12) := box30343_12_gram40_leftRows.map Grid.ofRows
private theorem box30343_12_gram40_left_eq : splitChild? row30343Orientation.signs box30343_12_gram40_run0 0 0 1 7 (-8251596720442) false = box30343_12_gram40_left := by decide +kernel

private def box30343_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram40_run0 0 0 1 7 (-8251596720442) true).map Grid.toRows)
private def box30343_12_gram40_right : Option (Grid 12) := box30343_12_gram40_rightRows.map Grid.ofRows
private theorem box30343_12_gram40_right_eq : splitChild? row30343Orientation.signs box30343_12_gram40_run0 0 0 1 7 (-8251596720442) true = box30343_12_gram40_right := by decide +kernel

private def box30343_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram40_left.bind (run row30343Orientation.signs 1 0x5471))).map Grid.toRows)
private def box30343_12_gram41_run0 : Option (Grid 12) := box30343_12_gram41_run0Rows.map Grid.ofRows
private theorem box30343_12_gram41_run0_eq : (box30343_12_gram40_left.bind (run row30343Orientation.signs 1 0x5471)) = box30343_12_gram41_run0 := by decide +kernel

private theorem box30343_12_gram41_run : box30343_12_gram40_left.bind (run row30343Orientation.signs 1 0x5471) = box30343_12_gram41_run0 :=
  box30343_12_gram41_run0_eq

private def box30343_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram41_run0 0 0 4 7 (-50132336598722) false).map Grid.toRows)
private def box30343_12_gram41_left : Option (Grid 12) := box30343_12_gram41_leftRows.map Grid.ofRows
private theorem box30343_12_gram41_left_eq : splitChild? row30343Orientation.signs box30343_12_gram41_run0 0 0 4 7 (-50132336598722) false = box30343_12_gram41_left := by decide +kernel

private def box30343_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram41_run0 0 0 4 7 (-50132336598722) true).map Grid.toRows)
private def box30343_12_gram41_right : Option (Grid 12) := box30343_12_gram41_rightRows.map Grid.ofRows
private theorem box30343_12_gram41_right_eq : splitChild? row30343Orientation.signs box30343_12_gram41_run0 0 0 4 7 (-50132336598722) true = box30343_12_gram41_right := by decide +kernel

private def box30343_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram41_left.bind (run row30343Orientation.signs 28 0xa29192717251219792a6a29672b5a9b497b475b49184ba74a17475b174b1a97154719271b251725121303210319797b475b481b4b1745471))).map Grid.toRows)
private def box30343_12_gram42_run0 : Option (Grid 12) := box30343_12_gram42_run0Rows.map Grid.ofRows
private theorem box30343_12_gram42_run0_eq : (box30343_12_gram41_left.bind (run row30343Orientation.signs 28 0xa29192717251219792a6a29672b5a9b497b475b49184ba74a17475b174b1a97154719271b251725121303210319797b475b481b4b1745471)) = box30343_12_gram42_run0 := by decide +kernel

private theorem box30343_12_gram42_run : box30343_12_gram41_left.bind (run row30343Orientation.signs 28 0xa29192717251219792a6a29672b5a9b497b475b49184ba74a17475b174b1a97154719271b251725121303210319797b475b481b4b1745471) = box30343_12_gram42_run0 :=
  box30343_12_gram42_run0_eq

def box30343_12_gram42 : Tree 12 := .close 28 0xa29192717251219792a6a29672b5a9b497b475b49184ba74a17475b174b1a97154719271b251725121303210319797b475b481b4b1745471
private theorem box30343_12_gram42_checked : box30343_12_gram42.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram42_run (by decide +kernel)

private def box30343_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram41_right.bind (run row30343Orientation.signs 31 0x7043407170434251403121303210319772a675b49184708354b1b041a0419041403193b843b8b6a876a8b397b387a8b497b487b481b48794ba74b174a174))).map Grid.toRows)
private def box30343_12_gram43_run0 : Option (Grid 12) := box30343_12_gram43_run0Rows.map Grid.ofRows
private theorem box30343_12_gram43_run0_eq : (box30343_12_gram41_right.bind (run row30343Orientation.signs 31 0x7043407170434251403121303210319772a675b49184708354b1b041a0419041403193b843b8b6a876a8b397b387a8b497b487b481b48794ba74b174a174)) = box30343_12_gram43_run0 := by decide +kernel

private theorem box30343_12_gram43_run : box30343_12_gram41_right.bind (run row30343Orientation.signs 31 0x7043407170434251403121303210319772a675b49184708354b1b041a0419041403193b843b8b6a876a8b397b387a8b497b487b481b48794ba74b174a174) = box30343_12_gram43_run0 :=
  box30343_12_gram43_run0_eq

private def box30343_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram43_run0 0 0 1 7 (-21124295677307) false).map Grid.toRows)
private def box30343_12_gram43_left : Option (Grid 12) := box30343_12_gram43_leftRows.map Grid.ofRows
private theorem box30343_12_gram43_left_eq : splitChild? row30343Orientation.signs box30343_12_gram43_run0 0 0 1 7 (-21124295677307) false = box30343_12_gram43_left := by decide +kernel

private def box30343_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_12_gram43_run0 0 0 1 7 (-21124295677307) true).map Grid.toRows)
private def box30343_12_gram43_right : Option (Grid 12) := box30343_12_gram43_rightRows.map Grid.ofRows
private theorem box30343_12_gram43_right_eq : splitChild? row30343Orientation.signs box30343_12_gram43_run0 0 0 1 7 (-21124295677307) true = box30343_12_gram43_right := by decide +kernel

private def box30343_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram43_left.bind (run row30343Orientation.signs 32 0x9062605292719071507172a0652060a8709380739062605290715071705160a8a29675b47093807390626052a0b15471927150717251b051705160a875b450b4a894a0b15471b051504180313197a9b475b481b4b174a174b043a9715471))).map Grid.toRows)
private def box30343_12_gram44_run0 : Option (Grid 12) := box30343_12_gram44_run0Rows.map Grid.ofRows
private theorem box30343_12_gram44_run0_eq : (box30343_12_gram43_left.bind (run row30343Orientation.signs 32 0x9062605292719071507172a0652060a8709380739062605290715071705160a8a29675b47093807390626052a0b15471927150717251b051705160a875b450b4a894a0b15471b051504180313197a9b475b481b4b174a174b043a9715471)) = box30343_12_gram44_run0 := by decide +kernel

private def box30343_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram44_run0.bind (run row30343Orientation.signs 15 0x9062605292719071507172a0652060a87093807390626052907150717051))).map Grid.toRows)
private def box30343_12_gram44_run32 : Option (Grid 12) := box30343_12_gram44_run32Rows.map Grid.ofRows
private theorem box30343_12_gram44_run32_eq : (box30343_12_gram44_run0.bind (run row30343Orientation.signs 15 0x9062605292719071507172a0652060a87093807390626052907150717051)) = box30343_12_gram44_run32 := by decide +kernel

private theorem box30343_12_gram44_run : box30343_12_gram43_left.bind (run row30343Orientation.signs 47 0x9062605292719071507172a0652060a8709380739062605290715071705160a8a29675b47093807390626052a0b15471927150717251b051705160a875b450b4a894a0b15471b051504180313197a9b475b481b4b174a174b043a9715471) = box30343_12_gram44_run32 :=
  run_from_eq row30343Orientation.signs 32 15 0x9062605292719071507172a0652060a8709380739062605290715071705160a8a29675b47093807390626052a0b15471927150717251b051705160a875b450b4a894a0b15471b051504180313197a9b475b481b4b174a174b043a9715471 box30343_12_gram44_run0_eq (box30343_12_gram44_run32_eq)

def box30343_12_gram44 : Tree 12 := .close 47 0x9062605292719071507172a0652060a8709380739062605290715071705160a8a29675b47093807390626052a0b15471927150717251b051705160a875b450b4a894a0b15471b051504180313197a9b475b481b4b174a174b043a9715471
private theorem box30343_12_gram44_checked : box30343_12_gram44.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box30343_12_gram44_run (by decide +kernel)

private def box30343_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram43_right.bind (run row30343Orientation.signs 32 0x741040b9b098b09480949084709380739062605297b160b1b09170919271b071507140712130321060a872b591845074b254709365929052a0b19571927142717251b051504180312130321061a8319772b595b475b481b4b174a174b254b04375b154714271907140717251))).map Grid.toRows)
private def box30343_12_gram45_run0 : Option (Grid 12) := box30343_12_gram45_run0Rows.map Grid.ofRows
private theorem box30343_12_gram45_run0_eq : (box30343_12_gram43_right.bind (run row30343Orientation.signs 32 0x741040b9b098b09480949084709380739062605297b160b1b09170919271b071507140712130321060a872b591845074b254709365929052a0b19571927142717251b051504180312130321061a8319772b595b475b481b4b174a174b254b04375b154714271907140717251)) = box30343_12_gram45_run0 := by decide +kernel

private def box30343_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram45_run0.bind (run row30343Orientation.signs 22 0x741040b9b098b09480949084709380739062605297b160b1b09170919271b071507140712130321060a872b5))).map Grid.toRows)
private def box30343_12_gram45_run32 : Option (Grid 12) := box30343_12_gram45_run32Rows.map Grid.ofRows
private theorem box30343_12_gram45_run32_eq : (box30343_12_gram45_run0.bind (run row30343Orientation.signs 22 0x741040b9b098b09480949084709380739062605297b160b1b09170919271b071507140712130321060a872b5)) = box30343_12_gram45_run32 := by decide +kernel

private theorem box30343_12_gram45_run : box30343_12_gram43_right.bind (run row30343Orientation.signs 54 0x741040b9b098b09480949084709380739062605297b160b1b09170919271b071507140712130321060a872b591845074b254709365929052a0b19571927142717251b051504180312130321061a8319772b595b475b481b4b174a174b254b04375b154714271907140717251) = box30343_12_gram45_run32 :=
  run_from_eq row30343Orientation.signs 32 22 0x741040b9b098b09480949084709380739062605297b160b1b09170919271b071507140712130321060a872b591845074b254709365929052a0b19571927142717251b051504180312130321061a8319772b595b475b481b4b174a174b254b04375b154714271907140717251 box30343_12_gram45_run0_eq (box30343_12_gram45_run32_eq)

def box30343_12_gram45 : Tree 12 := .close 54 0x741040b9b098b09480949084709380739062605297b160b1b09170919271b071507140712130321060a872b591845074b254709365929052a0b19571927142717251b051504180312130321061a8319772b595b475b481b4b174a174b254b04375b154714271907140717251
private theorem box30343_12_gram45_checked : box30343_12_gram45.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram45_run (by decide +kernel)

def box30343_12_gram43 : Tree 12 := .split 31 0x7043407170434251403121303210319772a675b49184708354b1b041a0419041403193b843b8b6a876a8b397b387a8b497b487b481b48794ba74b174a174 1 7 (-21124295677307) box30343_12_gram44 box30343_12_gram45
private theorem box30343_12_gram43_checked : box30343_12_gram43.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram43_run box30343_12_gram43_left_eq box30343_12_gram43_right_eq box30343_12_gram44_checked box30343_12_gram45_checked

def box30343_12_gram41 : Tree 12 := .split 1 0x5471 4 7 (-50132336598722) box30343_12_gram42 box30343_12_gram43
private theorem box30343_12_gram41_checked : box30343_12_gram41.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box30343_12_gram41_run box30343_12_gram41_left_eq box30343_12_gram41_right_eq box30343_12_gram42_checked box30343_12_gram43_checked

private def box30343_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram40_right.bind (run row30343Orientation.signs 32 0x90529532927190715071213053107210321021a9a29672b5a9b4957450747093906297b160b1ba719271b25172512130321021a993b8b6a861a853b7b397b387a29672b5a9b4a8b497b487b495b475b4a1b470b491849084ba74b04375b174b154b1b0814081ba7154719271b2517251b051a94180312130321043b83197b38797b487b475b4a1b481b48794b174a17474b1ba715471))).map Grid.toRows)
private def box30343_12_gram46_run0 : Option (Grid 12) := box30343_12_gram46_run0Rows.map Grid.ofRows
private theorem box30343_12_gram46_run0_eq : (box30343_12_gram40_right.bind (run row30343Orientation.signs 32 0x90529532927190715071213053107210321021a9a29672b5a9b4957450747093906297b160b1ba719271b25172512130321021a993b8b6a861a853b7b397b387a29672b5a9b4a8b497b487b495b475b4a1b470b491849084ba74b04375b174b154b1b0814081ba7154719271b2517251b051a94180312130321043b83197b38797b487b475b4a1b481b48794b174a17474b1ba715471)) = box30343_12_gram46_run0 := by decide +kernel

private def box30343_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram46_run0.bind (run row30343Orientation.signs 32 0x90529532927190715071213053107210321021a9a29672b5a9b4957450747093906297b160b1ba719271b25172512130321021a993b8b6a861a853b7b397b387a29672b5a9b4a8b497b487b495b475b4a1b470b49184))).map Grid.toRows)
private def box30343_12_gram46_run32 : Option (Grid 12) := box30343_12_gram46_run32Rows.map Grid.ofRows
private theorem box30343_12_gram46_run32_eq : (box30343_12_gram46_run0.bind (run row30343Orientation.signs 32 0x90529532927190715071213053107210321021a9a29672b5a9b4957450747093906297b160b1ba719271b25172512130321021a993b8b6a861a853b7b397b387a29672b5a9b4a8b497b487b495b475b4a1b470b49184)) = box30343_12_gram46_run32 := by decide +kernel

private def box30343_12_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_12_gram46_run32.bind (run row30343Orientation.signs 11 0x90529532927190715071213053107210321021a9a296))).map Grid.toRows)
private def box30343_12_gram46_run64 : Option (Grid 12) := box30343_12_gram46_run64Rows.map Grid.ofRows
private theorem box30343_12_gram46_run64_eq : (box30343_12_gram46_run32.bind (run row30343Orientation.signs 11 0x90529532927190715071213053107210321021a9a296)) = box30343_12_gram46_run64 := by decide +kernel

private theorem box30343_12_gram46_run : box30343_12_gram40_right.bind (run row30343Orientation.signs 75 0x90529532927190715071213053107210321021a9a29672b5a9b4957450747093906297b160b1ba719271b25172512130321021a993b8b6a861a853b7b397b387a29672b5a9b4a8b497b487b495b475b4a1b470b491849084ba74b04375b174b154b1b0814081ba7154719271b2517251b051a94180312130321043b83197b38797b487b475b4a1b481b48794b174a17474b1ba715471) = box30343_12_gram46_run64 :=
  run_from_eq row30343Orientation.signs 32 43 0x90529532927190715071213053107210321021a9a29672b5a9b4957450747093906297b160b1ba719271b25172512130321021a993b8b6a861a853b7b397b387a29672b5a9b4a8b497b487b495b475b4a1b470b491849084ba74b04375b174b154b1b0814081ba7154719271b2517251b051a94180312130321043b83197b38797b487b475b4a1b481b48794b174a17474b1ba715471 box30343_12_gram46_run0_eq (run_from_eq row30343Orientation.signs 32 11 0x90529532927190715071213053107210321021a9a29672b5a9b4957450747093906297b160b1ba719271b25172512130321021a993b8b6a861a853b7b397b387a29672b5a9b4a8b497b487b495b475b4a1b470b49184 box30343_12_gram46_run32_eq (box30343_12_gram46_run64_eq))

def box30343_12_gram46 : Tree 12 := .close 75 0x90529532927190715071213053107210321021a9a29672b5a9b4957450747093906297b160b1ba719271b25172512130321021a993b8b6a861a853b7b397b387a29672b5a9b4a8b497b487b495b475b4a1b470b491849084ba74b04375b174b154b1b0814081ba7154719271b2517251b051a94180312130321043b83197b38797b487b475b4a1b481b48794b174a17474b1ba715471
private theorem box30343_12_gram46_checked : box30343_12_gram46.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box30343_12_gram46_run (by decide +kernel)

def box30343_12_gram40 : Tree 12 := .split 12 0x918475b481b4b17474b121308197319787b461a4b174a174 1 7 (-8251596720442) box30343_12_gram41 box30343_12_gram46
private theorem box30343_12_gram40_checked : box30343_12_gram40.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram40_run box30343_12_gram40_left_eq box30343_12_gram40_right_eq box30343_12_gram41_checked box30343_12_gram46_checked

def box30343_12_gram26 : Tree 12 := .split 0 0x0 1 7 (-33996994634172) box30343_12_gram27 box30343_12_gram40
theorem box30343_12_gram26_checked : box30343_12_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_12_gram26_run box30343_12_gram26_left_eq box30343_12_gram26_right_eq box30343_12_gram27_checked box30343_12_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
