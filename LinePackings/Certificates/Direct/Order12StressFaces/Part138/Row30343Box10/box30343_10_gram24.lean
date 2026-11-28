module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box10.Bounds

/-! # Gram checks for row 30343 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_10_gram24_run : box30343_10_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_10_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_10_gram0_right

private def box30343_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram0_right 0 0 1 7 (-27814720141779) false).map Grid.toRows)
private def box30343_10_gram24_left : Option (Grid 12) := box30343_10_gram24_leftRows.map Grid.ofRows
private theorem box30343_10_gram24_left_eq : splitChild? row30343Orientation.signs box30343_10_gram0_right 0 0 1 7 (-27814720141779) false = box30343_10_gram24_left := by decide +kernel

private def box30343_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram0_right 0 0 1 7 (-27814720141779) true).map Grid.toRows)
private def box30343_10_gram24_right : Option (Grid 12) := box30343_10_gram24_rightRows.map Grid.ofRows
private theorem box30343_10_gram24_right_eq : splitChild? row30343Orientation.signs box30343_10_gram0_right 0 0 1 7 (-27814720141779) true = box30343_10_gram24_right := by decide +kernel

private theorem box30343_10_gram25_run : box30343_10_gram24_left.bind (run row30343Orientation.signs 0 0x0) = box30343_10_gram24_left :=
  run_from_zero row30343Orientation.signs 0 box30343_10_gram24_left

private def box30343_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram24_left 0 0 4 7 (-72139745292246) false).map Grid.toRows)
private def box30343_10_gram25_left : Option (Grid 12) := box30343_10_gram25_leftRows.map Grid.ofRows
private theorem box30343_10_gram25_left_eq : splitChild? row30343Orientation.signs box30343_10_gram24_left 0 0 4 7 (-72139745292246) false = box30343_10_gram25_left := by decide +kernel

private def box30343_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram24_left 0 0 4 7 (-72139745292246) true).map Grid.toRows)
private def box30343_10_gram25_right : Option (Grid 12) := box30343_10_gram25_rightRows.map Grid.ofRows
private theorem box30343_10_gram25_right_eq : splitChild? row30343Orientation.signs box30343_10_gram24_left 0 0 4 7 (-72139745292246) true = box30343_10_gram25_right := by decide +kernel

private def box30343_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram25_left.bind (run row30343Orientation.signs 32 0x93b843b876a864a83197b387a9b497b487b481b4a894ba74b17474ba64a9a9b4ba7474ba76a49184ba7474ba64a8a894ba74b041a041403174ba64a93197a9b497b481b49184ba74b174879174baa9b8439775b481b471b481a461a4ba74b174a174))).map Grid.toRows)
private def box30343_10_gram26_run0 : Option (Grid 12) := box30343_10_gram26_run0Rows.map Grid.ofRows
private theorem box30343_10_gram26_run0_eq : (box30343_10_gram25_left.bind (run row30343Orientation.signs 32 0x93b843b876a864a83197b387a9b497b487b481b4a894ba74b17474ba64a9a9b4ba7474ba76a49184ba7474ba64a8a894ba74b041a041403174ba64a93197a9b497b481b49184ba74b174879174baa9b8439775b481b471b481a461a4ba74b174a174)) = box30343_10_gram26_run0 := by decide +kernel

private def box30343_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram26_run0.bind (run row30343Orientation.signs 17 0x93b843b876a864a83197b387a9b497b487b481b4a894ba74b17474ba64a9a9b4ba74))).map Grid.toRows)
private def box30343_10_gram26_run32 : Option (Grid 12) := box30343_10_gram26_run32Rows.map Grid.ofRows
private theorem box30343_10_gram26_run32_eq : (box30343_10_gram26_run0.bind (run row30343Orientation.signs 17 0x93b843b876a864a83197b387a9b497b487b481b4a894ba74b17474ba64a9a9b4ba74)) = box30343_10_gram26_run32 := by decide +kernel

private theorem box30343_10_gram26_run : box30343_10_gram25_left.bind (run row30343Orientation.signs 49 0x93b843b876a864a83197b387a9b497b487b481b4a894ba74b17474ba64a9a9b4ba7474ba76a49184ba7474ba64a8a894ba74b041a041403174ba64a93197a9b497b481b49184ba74b174879174baa9b8439775b481b471b481a461a4ba74b174a174) = box30343_10_gram26_run32 :=
  run_from_eq row30343Orientation.signs 32 17 0x93b843b876a864a83197b387a9b497b487b481b4a894ba74b17474ba64a9a9b4ba7474ba76a49184ba7474ba64a8a894ba74b041a041403174ba64a93197a9b497b481b49184ba74b174879174baa9b8439775b481b471b481a461a4ba74b174a174 box30343_10_gram26_run0_eq (box30343_10_gram26_run32_eq)

private def box30343_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram26_run32 0 0 1 7 (-57200337372553) false).map Grid.toRows)
private def box30343_10_gram26_left : Option (Grid 12) := box30343_10_gram26_leftRows.map Grid.ofRows
private theorem box30343_10_gram26_left_eq : splitChild? row30343Orientation.signs box30343_10_gram26_run32 0 0 1 7 (-57200337372553) false = box30343_10_gram26_left := by decide +kernel

private def box30343_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram26_run32 0 0 1 7 (-57200337372553) true).map Grid.toRows)
private def box30343_10_gram26_right : Option (Grid 12) := box30343_10_gram26_rightRows.map Grid.ofRows
private theorem box30343_10_gram26_right_eq : splitChild? row30343Orientation.signs box30343_10_gram26_run32 0 0 1 7 (-57200337372553) true = box30343_10_gram26_right := by decide +kernel

private def box30343_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram26_left.bind (run row30343Orientation.signs 8 0xb6949184b04354b172519041403131b7))).map Grid.toRows)
private def box30343_10_gram27_run0 : Option (Grid 12) := box30343_10_gram27_run0Rows.map Grid.ofRows
private theorem box30343_10_gram27_run0_eq : (box30343_10_gram26_left.bind (run row30343Orientation.signs 8 0xb6949184b04354b172519041403131b7)) = box30343_10_gram27_run0 := by decide +kernel

private theorem box30343_10_gram27_run : box30343_10_gram26_left.bind (run row30343Orientation.signs 8 0xb6949184b04354b172519041403131b7) = box30343_10_gram27_run0 :=
  box30343_10_gram27_run0_eq

private def box30343_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram27_run0 0 0 4 7 (-87054152305698) false).map Grid.toRows)
private def box30343_10_gram27_left : Option (Grid 12) := box30343_10_gram27_leftRows.map Grid.ofRows
private theorem box30343_10_gram27_left_eq : splitChild? row30343Orientation.signs box30343_10_gram27_run0 0 0 4 7 (-87054152305698) false = box30343_10_gram27_left := by decide +kernel

private def box30343_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram27_run0 0 0 4 7 (-87054152305698) true).map Grid.toRows)
private def box30343_10_gram27_right : Option (Grid 12) := box30343_10_gram27_rightRows.map Grid.ofRows
private theorem box30343_10_gram27_right_eq : splitChild? row30343Orientation.signs box30343_10_gram27_run0 0 0 4 7 (-87054152305698) true = box30343_10_gram27_right := by decide +kernel

private def box30343_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram27_left.bind (run row30343Orientation.signs 31 0x9062605260b1b09150419231903140312130321061a993b843b865a861a831b731972197b38792a6a296a9b4a8b497b487b4a5b481b460b4ba74b174a174))).map Grid.toRows)
private def box30343_10_gram28_run0 : Option (Grid 12) := box30343_10_gram28_run0Rows.map Grid.ofRows
private theorem box30343_10_gram28_run0_eq : (box30343_10_gram27_left.bind (run row30343Orientation.signs 31 0x9062605260b1b09150419231903140312130321061a993b843b865a861a831b731972197b38792a6a296a9b4a8b497b487b4a5b481b460b4ba74b174a174)) = box30343_10_gram28_run0 := by decide +kernel

private theorem box30343_10_gram28_run : box30343_10_gram27_left.bind (run row30343Orientation.signs 31 0x9062605260b1b09150419231903140312130321061a993b843b865a861a831b731972197b38792a6a296a9b4a8b497b487b4a5b481b460b4ba74b174a174) = box30343_10_gram28_run0 :=
  box30343_10_gram28_run0_eq

def box30343_10_gram28 : Tree 12 := .close 31 0x9062605260b1b09150419231903140312130321061a993b843b865a861a831b731972197b38792a6a296a9b4a8b497b487b4a5b481b460b4ba74b174a174
private theorem box30343_10_gram28_checked : box30343_10_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram28_run (by decide +kernel)

private def box30343_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram27_right.bind (run row30343Orientation.signs 32 0x9062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174))).map Grid.toRows)
private def box30343_10_gram29_run0 : Option (Grid 12) := box30343_10_gram29_run0Rows.map Grid.ofRows
private theorem box30343_10_gram29_run0_eq : (box30343_10_gram27_right.bind (run row30343Orientation.signs 32 0x9062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174)) = box30343_10_gram29_run0 := by decide +kernel

private theorem box30343_10_gram29_run : box30343_10_gram27_right.bind (run row30343Orientation.signs 32 0x9062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174) = box30343_10_gram29_run0 :=
  box30343_10_gram29_run0_eq

def box30343_10_gram29 : Tree 12 := .close 32 0x9062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174
private theorem box30343_10_gram29_checked : box30343_10_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram29_run (by decide +kernel)

def box30343_10_gram27 : Tree 12 := .split 8 0xb6949184b04354b172519041403131b7 4 7 (-87054152305698) box30343_10_gram28 box30343_10_gram29
private theorem box30343_10_gram27_checked : box30343_10_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram27_run box30343_10_gram27_left_eq box30343_10_gram27_right_eq box30343_10_gram28_checked box30343_10_gram29_checked

private def box30343_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram26_right.bind (run row30343Orientation.signs 32 0xa096a0b5a9b4a5b4a0b460b4b094ba74b07470934093509290625062605274b154b160b1b091547150419231903140312130321064a993b843b8b6a865a861a831b76197319721979587b38792a6a9b497b487b4a5b495b475b481b4a894b6949184ba74b1749174b07475b174b154b154717251904140312130))).map Grid.toRows)
private def box30343_10_gram30_run0 : Option (Grid 12) := box30343_10_gram30_run0Rows.map Grid.ofRows
private theorem box30343_10_gram30_run0_eq : (box30343_10_gram26_right.bind (run row30343Orientation.signs 32 0xa096a0b5a9b4a5b4a0b460b4b094ba74b07470934093509290625062605274b154b160b1b091547150419231903140312130321064a993b843b8b6a865a861a831b76197319721979587b38792a6a9b497b487b4a5b495b475b481b4a894b6949184ba74b1749174b07475b174b154b154717251904140312130)) = box30343_10_gram30_run0 := by decide +kernel

private def box30343_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram30_run0.bind (run row30343Orientation.signs 29 0xa096a0b5a9b4a5b4a0b460b4b094ba74b07470934093509290625062605274b154b160b1b091547150419231903140312130321064a993b843b8))).map Grid.toRows)
private def box30343_10_gram30_run32 : Option (Grid 12) := box30343_10_gram30_run32Rows.map Grid.ofRows
private theorem box30343_10_gram30_run32_eq : (box30343_10_gram30_run0.bind (run row30343Orientation.signs 29 0xa096a0b5a9b4a5b4a0b460b4b094ba74b07470934093509290625062605274b154b160b1b091547150419231903140312130321064a993b843b8)) = box30343_10_gram30_run32 := by decide +kernel

private theorem box30343_10_gram30_run : box30343_10_gram26_right.bind (run row30343Orientation.signs 61 0xa096a0b5a9b4a5b4a0b460b4b094ba74b07470934093509290625062605274b154b160b1b091547150419231903140312130321064a993b843b8b6a865a861a831b76197319721979587b38792a6a9b497b487b4a5b495b475b481b4a894b6949184ba74b1749174b07475b174b154b154717251904140312130) = box30343_10_gram30_run32 :=
  run_from_eq row30343Orientation.signs 32 29 0xa096a0b5a9b4a5b4a0b460b4b094ba74b07470934093509290625062605274b154b160b1b091547150419231903140312130321064a993b843b8b6a865a861a831b76197319721979587b38792a6a9b497b487b4a5b495b475b481b4a894b6949184ba74b1749174b07475b174b154b154717251904140312130 box30343_10_gram30_run0_eq (box30343_10_gram30_run32_eq)

def box30343_10_gram30 : Tree 12 := .close 61 0xa096a0b5a9b4a5b4a0b460b4b094ba74b07470934093509290625062605274b154b160b1b091547150419231903140312130321064a993b843b8b6a865a861a831b76197319721979587b38792a6a9b497b487b4a5b495b475b481b4a894b6949184ba74b1749174b07475b174b154b154717251904140312130
private theorem box30343_10_gram30_checked : box30343_10_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram30_run (by decide +kernel)

def box30343_10_gram26 : Tree 12 := .split 49 0x93b843b876a864a83197b387a9b497b487b481b4a894ba74b17474ba64a9a9b4ba7474ba76a49184ba7474ba64a8a894ba74b041a041403174ba64a93197a9b497b481b49184ba74b174879174baa9b8439775b481b471b481a461a4ba74b174a174 1 7 (-57200337372553) box30343_10_gram27 box30343_10_gram30
private theorem box30343_10_gram26_checked : box30343_10_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram26_run box30343_10_gram26_left_eq box30343_10_gram26_right_eq box30343_10_gram27_checked box30343_10_gram30_checked

private def box30343_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram25_right.bind (run row30343Orientation.signs 3 0x54b18794b174))).map Grid.toRows)
private def box30343_10_gram31_run0 : Option (Grid 12) := box30343_10_gram31_run0Rows.map Grid.ofRows
private theorem box30343_10_gram31_run0_eq : (box30343_10_gram25_right.bind (run row30343Orientation.signs 3 0x54b18794b174)) = box30343_10_gram31_run0 := by decide +kernel

private theorem box30343_10_gram31_run : box30343_10_gram25_right.bind (run row30343Orientation.signs 3 0x54b18794b174) = box30343_10_gram31_run0 :=
  box30343_10_gram31_run0_eq

private def box30343_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram31_run0 0 0 1 7 (-54947475225440) false).map Grid.toRows)
private def box30343_10_gram31_left : Option (Grid 12) := box30343_10_gram31_leftRows.map Grid.ofRows
private theorem box30343_10_gram31_left_eq : splitChild? row30343Orientation.signs box30343_10_gram31_run0 0 0 1 7 (-54947475225440) false = box30343_10_gram31_left := by decide +kernel

private def box30343_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram31_run0 0 0 1 7 (-54947475225440) true).map Grid.toRows)
private def box30343_10_gram31_right : Option (Grid 12) := box30343_10_gram31_rightRows.map Grid.ofRows
private theorem box30343_10_gram31_right_eq : splitChild? row30343Orientation.signs box30343_10_gram31_run0 0 0 1 7 (-54947475225440) true = box30343_10_gram31_right := by decide +kernel

private def box30343_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram31_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4))).map Grid.toRows)
private def box30343_10_gram32_run0 : Option (Grid 12) := box30343_10_gram32_run0Rows.map Grid.ofRows
private theorem box30343_10_gram32_run0_eq : (box30343_10_gram31_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4)) = box30343_10_gram32_run0 := by decide +kernel

private theorem box30343_10_gram32_run : box30343_10_gram31_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4) = box30343_10_gram32_run0 :=
  box30343_10_gram32_run0_eq

private def box30343_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram32_run0 0 0 4 7 (-48272732078248) false).map Grid.toRows)
private def box30343_10_gram32_left : Option (Grid 12) := box30343_10_gram32_leftRows.map Grid.ofRows
private theorem box30343_10_gram32_left_eq : splitChild? row30343Orientation.signs box30343_10_gram32_run0 0 0 4 7 (-48272732078248) false = box30343_10_gram32_left := by decide +kernel

private def box30343_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram32_run0 0 0 4 7 (-48272732078248) true).map Grid.toRows)
private def box30343_10_gram32_right : Option (Grid 12) := box30343_10_gram32_rightRows.map Grid.ofRows
private theorem box30343_10_gram32_right_eq : splitChild? row30343Orientation.signs box30343_10_gram32_run0 0 0 4 7 (-48272732078248) true = box30343_10_gram32_right := by decide +kernel

private def box30343_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram32_left.bind (run row30343Orientation.signs 32 0x431040b93197b09790a6a9b4a0b4917490747093b04390626052b051b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b485b4ba74b174a17491745471))).map Grid.toRows)
private def box30343_10_gram33_run0 : Option (Grid 12) := box30343_10_gram33_run0Rows.map Grid.ofRows
private theorem box30343_10_gram33_run0_eq : (box30343_10_gram32_left.bind (run row30343Orientation.signs 32 0x431040b93197b09790a6a9b4a0b4917490747093b04390626052b051b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b485b4ba74b174a17491745471)) = box30343_10_gram33_run0 := by decide +kernel

private def box30343_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram33_run0.bind (run row30343Orientation.signs 4 0x431040b93197b097))).map Grid.toRows)
private def box30343_10_gram33_run32 : Option (Grid 12) := box30343_10_gram33_run32Rows.map Grid.ofRows
private theorem box30343_10_gram33_run32_eq : (box30343_10_gram33_run0.bind (run row30343Orientation.signs 4 0x431040b93197b097)) = box30343_10_gram33_run32 := by decide +kernel

private theorem box30343_10_gram33_run : box30343_10_gram32_left.bind (run row30343Orientation.signs 36 0x431040b93197b09790a6a9b4a0b4917490747093b04390626052b051b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b485b4ba74b174a17491745471) = box30343_10_gram33_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x431040b93197b09790a6a9b4a0b4917490747093b04390626052b051b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b485b4ba74b174a17491745471 box30343_10_gram33_run0_eq (box30343_10_gram33_run32_eq)

def box30343_10_gram33 : Tree 12 := .close 36 0x431040b93197b09790a6a9b4a0b4917490747093b04390626052b051b041a0419041704150414031a9b893b843b865a83197b387a8b497b487b4a5b485b4ba74b174a17491745471
private theorem box30343_10_gram33_checked : box30343_10_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram33_run (by decide +kernel)

private def box30343_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram32_right.bind (run row30343Orientation.signs 32 0x80a6a086a085a5b485b4a0b4b0848054a0738073b043605254717051b0415041403143b865a8a3b7b3973197b387a8b497b487b4a5b485b475b4ba7491745471))).map Grid.toRows)
private def box30343_10_gram34_run0 : Option (Grid 12) := box30343_10_gram34_run0Rows.map Grid.ofRows
private theorem box30343_10_gram34_run0_eq : (box30343_10_gram32_right.bind (run row30343Orientation.signs 32 0x80a6a086a085a5b485b4a0b4b0848054a0738073b043605254717051b0415041403143b865a8a3b7b3973197b387a8b497b487b4a5b485b475b4ba7491745471)) = box30343_10_gram34_run0 := by decide +kernel

private theorem box30343_10_gram34_run : box30343_10_gram32_right.bind (run row30343Orientation.signs 32 0x80a6a086a085a5b485b4a0b4b0848054a0738073b043605254717051b0415041403143b865a8a3b7b3973197b387a8b497b487b4a5b485b475b4ba7491745471) = box30343_10_gram34_run0 :=
  box30343_10_gram34_run0_eq

def box30343_10_gram34 : Tree 12 := .close 32 0x80a6a086a085a5b485b4a0b4b0848054a0738073b043605254717051b0415041403143b865a8a3b7b3973197b387a8b497b487b4a5b485b475b4ba7491745471
private theorem box30343_10_gram34_checked : box30343_10_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram34_run (by decide +kernel)

def box30343_10_gram32 : Tree 12 := .split 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4 4 7 (-48272732078248) box30343_10_gram33 box30343_10_gram34
private theorem box30343_10_gram32_checked : box30343_10_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram32_run box30343_10_gram32_left_eq box30343_10_gram32_right_eq box30343_10_gram33_checked box30343_10_gram34_checked

private theorem box30343_10_gram35_run : box30343_10_gram31_right.bind (run row30343Orientation.signs 0 0x0) = box30343_10_gram31_right :=
  run_from_zero row30343Orientation.signs 0 box30343_10_gram31_right

private def box30343_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram31_right 0 0 4 7 (-48272732078248) false).map Grid.toRows)
private def box30343_10_gram35_left : Option (Grid 12) := box30343_10_gram35_leftRows.map Grid.ofRows
private theorem box30343_10_gram35_left_eq : splitChild? row30343Orientation.signs box30343_10_gram31_right 0 0 4 7 (-48272732078248) false = box30343_10_gram35_left := by decide +kernel

private def box30343_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram31_right 0 0 4 7 (-48272732078248) true).map Grid.toRows)
private def box30343_10_gram35_right : Option (Grid 12) := box30343_10_gram35_rightRows.map Grid.ofRows
private theorem box30343_10_gram35_right_eq : splitChild? row30343Orientation.signs box30343_10_gram31_right 0 0 4 7 (-48272732078248) true = box30343_10_gram35_right := by decide +kernel

private def box30343_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram35_left.bind (run row30343Orientation.signs 32 0x9532927172517230532032102193709390527091957150419231903140312130321053b73197219792a6a9b495b475b49184908454b17251803140312130a9b893b843b83197b38797b487b475b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_10_gram36_run0 : Option (Grid 12) := box30343_10_gram36_run0Rows.map Grid.ofRows
private theorem box30343_10_gram36_run0_eq : (box30343_10_gram35_left.bind (run row30343Orientation.signs 32 0x9532927172517230532032102193709390527091957150419231903140312130321053b73197219792a6a9b495b475b49184908454b17251803140312130a9b893b843b83197b38797b487b475b481b481a4ba74b174a174)) = box30343_10_gram36_run0 := by decide +kernel

private def box30343_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram36_run0.bind (run row30343Orientation.signs 12 0x953292717251723053203210219370939052709195715041))).map Grid.toRows)
private def box30343_10_gram36_run32 : Option (Grid 12) := box30343_10_gram36_run32Rows.map Grid.ofRows
private theorem box30343_10_gram36_run32_eq : (box30343_10_gram36_run0.bind (run row30343Orientation.signs 12 0x953292717251723053203210219370939052709195715041)) = box30343_10_gram36_run32 := by decide +kernel

private theorem box30343_10_gram36_run : box30343_10_gram35_left.bind (run row30343Orientation.signs 44 0x9532927172517230532032102193709390527091957150419231903140312130321053b73197219792a6a9b495b475b49184908454b17251803140312130a9b893b843b83197b38797b487b475b481b481a4ba74b174a174) = box30343_10_gram36_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0x9532927172517230532032102193709390527091957150419231903140312130321053b73197219792a6a9b495b475b49184908454b17251803140312130a9b893b843b83197b38797b487b475b481b481a4ba74b174a174 box30343_10_gram36_run0_eq (box30343_10_gram36_run32_eq)

def box30343_10_gram36 : Tree 12 := .close 44 0x9532927172517230532032102193709390527091957150419231903140312130321053b73197219792a6a9b495b475b49184908454b17251803140312130a9b893b843b83197b38797b487b475b481b481a4ba74b174a174
private theorem box30343_10_gram36_checked : box30343_10_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram36_run (by decide +kernel)

private def box30343_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram35_right.bind (run row30343Orientation.signs 32 0x5062504140b865a860a8a085a5b485b4a0b4b084b0548073a0b15471b051705175b450b45471b05150414031319775b491747083b04354b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a174))).map Grid.toRows)
private def box30343_10_gram37_run0 : Option (Grid 12) := box30343_10_gram37_run0Rows.map Grid.ofRows
private theorem box30343_10_gram37_run0_eq : (box30343_10_gram35_right.bind (run row30343Orientation.signs 32 0x5062504140b865a860a8a085a5b485b4a0b4b084b0548073a0b15471b051705175b450b45471b05150414031319775b491747083b04354b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a174)) = box30343_10_gram37_run0 := by decide +kernel

private def box30343_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram37_run0.bind (run row30343Orientation.signs 10 0x5062504140b865a860a8a085a5b485b4a0b4b084))).map Grid.toRows)
private def box30343_10_gram37_run32 : Option (Grid 12) := box30343_10_gram37_run32Rows.map Grid.ofRows
private theorem box30343_10_gram37_run32_eq : (box30343_10_gram37_run0.bind (run row30343Orientation.signs 10 0x5062504140b865a860a8a085a5b485b4a0b4b084)) = box30343_10_gram37_run32 := by decide +kernel

private theorem box30343_10_gram37_run : box30343_10_gram35_right.bind (run row30343Orientation.signs 42 0x5062504140b865a860a8a085a5b485b4a0b4b084b0548073a0b15471b051705175b450b45471b05150414031319775b491747083b04354b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a174) = box30343_10_gram37_run32 :=
  run_from_eq row30343Orientation.signs 32 10 0x5062504140b865a860a8a085a5b485b4a0b4b084b0548073a0b15471b051705175b450b45471b05150414031319775b491747083b04354b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a174 box30343_10_gram37_run0_eq (box30343_10_gram37_run32_eq)

def box30343_10_gram37 : Tree 12 := .close 42 0x5062504140b865a860a8a085a5b485b4a0b4b084b0548073a0b15471b051705175b450b45471b05150414031319775b491747083b04354b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a174
private theorem box30343_10_gram37_checked : box30343_10_gram37.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram37_run (by decide +kernel)

def box30343_10_gram35 : Tree 12 := .split 0 0x0 4 7 (-48272732078248) box30343_10_gram36 box30343_10_gram37
private theorem box30343_10_gram35_checked : box30343_10_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram35_run box30343_10_gram35_left_eq box30343_10_gram35_right_eq box30343_10_gram36_checked box30343_10_gram37_checked

def box30343_10_gram31 : Tree 12 := .split 3 0x54b18794b174 1 7 (-54947475225440) box30343_10_gram32 box30343_10_gram35
private theorem box30343_10_gram31_checked : box30343_10_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram31_run box30343_10_gram31_left_eq box30343_10_gram31_right_eq box30343_10_gram32_checked box30343_10_gram35_checked

def box30343_10_gram25 : Tree 12 := .split 0 0x0 4 7 (-72139745292246) box30343_10_gram26 box30343_10_gram31
private theorem box30343_10_gram25_checked : box30343_10_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram25_run box30343_10_gram25_left_eq box30343_10_gram25_right_eq box30343_10_gram26_checked box30343_10_gram31_checked

private def box30343_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram24_right.bind (run row30343Orientation.signs 18 0x9041408180312130319797b481b49184b17474b181b4b17474b181b961a4b174a17474b1))).map Grid.toRows)
private def box30343_10_gram38_run0 : Option (Grid 12) := box30343_10_gram38_run0Rows.map Grid.ofRows
private theorem box30343_10_gram38_run0_eq : (box30343_10_gram24_right.bind (run row30343Orientation.signs 18 0x9041408180312130319797b481b49184b17474b181b4b17474b181b961a4b174a17474b1)) = box30343_10_gram38_run0 := by decide +kernel

private theorem box30343_10_gram38_run : box30343_10_gram24_right.bind (run row30343Orientation.signs 18 0x9041408180312130319797b481b49184b17474b181b4b17474b181b961a4b174a17474b1) = box30343_10_gram38_run0 :=
  box30343_10_gram38_run0_eq

private def box30343_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram38_run0 0 0 1 7 (-681965058119) false).map Grid.toRows)
private def box30343_10_gram38_left : Option (Grid 12) := box30343_10_gram38_leftRows.map Grid.ofRows
private theorem box30343_10_gram38_left_eq : splitChild? row30343Orientation.signs box30343_10_gram38_run0 0 0 1 7 (-681965058119) false = box30343_10_gram38_left := by decide +kernel

private def box30343_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram38_run0 0 0 1 7 (-681965058119) true).map Grid.toRows)
private def box30343_10_gram38_right : Option (Grid 12) := box30343_10_gram38_rightRows.map Grid.ofRows
private theorem box30343_10_gram38_right_eq : splitChild? row30343Orientation.signs box30343_10_gram38_run0 0 0 1 7 (-681965058119) true = box30343_10_gram38_right := by decide +kernel

private theorem box30343_10_gram39_run : box30343_10_gram38_left.bind (run row30343Orientation.signs 0 0x0) = box30343_10_gram38_left :=
  run_from_zero row30343Orientation.signs 0 box30343_10_gram38_left

private def box30343_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram38_left 0 0 4 7 (-49410545027083) false).map Grid.toRows)
private def box30343_10_gram39_left : Option (Grid 12) := box30343_10_gram39_leftRows.map Grid.ofRows
private theorem box30343_10_gram39_left_eq : splitChild? row30343Orientation.signs box30343_10_gram38_left 0 0 4 7 (-49410545027083) false = box30343_10_gram39_left := by decide +kernel

private def box30343_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram38_left 0 0 4 7 (-49410545027083) true).map Grid.toRows)
private def box30343_10_gram39_right : Option (Grid 12) := box30343_10_gram39_rightRows.map Grid.ofRows
private theorem box30343_10_gram39_right_eq : splitChild? row30343Orientation.signs box30343_10_gram38_left 0 0 4 7 (-49410545027083) true = box30343_10_gram39_right := by decide +kernel

private def box30343_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram39_left.bind (run row30343Orientation.signs 20 0x932121303120321021ba92a6a296a9b49271725121303210a9b8319797b475b471b4ba74b174a174))).map Grid.toRows)
private def box30343_10_gram40_run0 : Option (Grid 12) := box30343_10_gram40_run0Rows.map Grid.ofRows
private theorem box30343_10_gram40_run0_eq : (box30343_10_gram39_left.bind (run row30343Orientation.signs 20 0x932121303120321021ba92a6a296a9b49271725121303210a9b8319797b475b471b4ba74b174a174)) = box30343_10_gram40_run0 := by decide +kernel

private theorem box30343_10_gram40_run : box30343_10_gram39_left.bind (run row30343Orientation.signs 20 0x932121303120321021ba92a6a296a9b49271725121303210a9b8319797b475b471b4ba74b174a174) = box30343_10_gram40_run0 :=
  box30343_10_gram40_run0_eq

def box30343_10_gram40 : Tree 12 := .close 20 0x932121303120321021ba92a6a296a9b49271725121303210a9b8319797b475b471b4ba74b174a174
private theorem box30343_10_gram40_checked : box30343_10_gram40.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram40_run (by decide +kernel)

private def box30343_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram39_right.bind (run row30343Orientation.signs 26 0x704340b172a675b49184a0747083b04354b1b051b04140312130321093b843b876a8b3973197b38797b487b481b48794ba74b174))).map Grid.toRows)
private def box30343_10_gram41_run0 : Option (Grid 12) := box30343_10_gram41_run0Rows.map Grid.ofRows
private theorem box30343_10_gram41_run0_eq : (box30343_10_gram39_right.bind (run row30343Orientation.signs 26 0x704340b172a675b49184a0747083b04354b1b051b04140312130321093b843b876a8b3973197b38797b487b481b48794ba74b174)) = box30343_10_gram41_run0 := by decide +kernel

private theorem box30343_10_gram41_run : box30343_10_gram39_right.bind (run row30343Orientation.signs 26 0x704340b172a675b49184a0747083b04354b1b051b04140312130321093b843b876a8b3973197b38797b487b481b48794ba74b174) = box30343_10_gram41_run0 :=
  box30343_10_gram41_run0_eq

private def box30343_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram41_run0 0 0 1 7 (-14248342599949) false).map Grid.toRows)
private def box30343_10_gram41_left : Option (Grid 12) := box30343_10_gram41_leftRows.map Grid.ofRows
private theorem box30343_10_gram41_left_eq : splitChild? row30343Orientation.signs box30343_10_gram41_run0 0 0 1 7 (-14248342599949) false = box30343_10_gram41_left := by decide +kernel

private def box30343_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_10_gram41_run0 0 0 1 7 (-14248342599949) true).map Grid.toRows)
private def box30343_10_gram41_right : Option (Grid 12) := box30343_10_gram41_rightRows.map Grid.ofRows
private theorem box30343_10_gram41_right_eq : splitChild? row30343Orientation.signs box30343_10_gram41_run0 0 0 1 7 (-14248342599949) true = box30343_10_gram41_right := by decide +kernel

private def box30343_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram41_left.bind (run row30343Orientation.signs 32 0x97313190931090849062605292715071725170512130321060a8319775b450b4a89491845074a0b15471b05180313197a9b475b481b4a0b4b174a1745074b043a9715471))).map Grid.toRows)
private def box30343_10_gram42_run0 : Option (Grid 12) := box30343_10_gram42_run0Rows.map Grid.ofRows
private theorem box30343_10_gram42_run0_eq : (box30343_10_gram41_left.bind (run row30343Orientation.signs 32 0x97313190931090849062605292715071725170512130321060a8319775b450b4a89491845074a0b15471b05180313197a9b475b481b4a0b4b174a1745074b043a9715471)) = box30343_10_gram42_run0 := by decide +kernel

private def box30343_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram42_run0.bind (run row30343Orientation.signs 2 0x97313190))).map Grid.toRows)
private def box30343_10_gram42_run32 : Option (Grid 12) := box30343_10_gram42_run32Rows.map Grid.ofRows
private theorem box30343_10_gram42_run32_eq : (box30343_10_gram42_run0.bind (run row30343Orientation.signs 2 0x97313190)) = box30343_10_gram42_run32 := by decide +kernel

private theorem box30343_10_gram42_run : box30343_10_gram41_left.bind (run row30343Orientation.signs 34 0x97313190931090849062605292715071725170512130321060a8319775b450b4a89491845074a0b15471b05180313197a9b475b481b4a0b4b174a1745074b043a9715471) = box30343_10_gram42_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0x97313190931090849062605292715071725170512130321060a8319775b450b4a89491845074a0b15471b05180313197a9b475b481b4a0b4b174a1745074b043a9715471 box30343_10_gram42_run0_eq (box30343_10_gram42_run32_eq)

def box30343_10_gram42 : Tree 12 := .close 34 0x97313190931090849062605292715071725170512130321060a8319775b450b4a89491845074a0b15471b05180313197a9b475b481b4a0b4b174a1745074b043a9715471
private theorem box30343_10_gram42_checked : box30343_10_gram42.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box30343_10_gram42_run (by decide +kernel)

private def box30343_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram41_right.bind (run row30343Orientation.signs 32 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a8a296a9b4a8b4a0b49184b07450747093905297b1a0b1ba71a9719571927190717251b051a0415041803121303210319795b475b481b4b174a17454714071))).map Grid.toRows)
private def box30343_10_gram43_run0 : Option (Grid 12) := box30343_10_gram43_run0Rows.map Grid.ofRows
private theorem box30343_10_gram43_run0_eq : (box30343_10_gram41_right.bind (run row30343Orientation.signs 32 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a8a296a9b4a8b4a0b49184b07450747093905297b1a0b1ba71a9719571927190717251b051a0415041803121303210319795b475b481b4b174a17454714071)) = box30343_10_gram43_run0 := by decide +kernel

private def box30343_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram43_run0.bind (run row30343Orientation.signs 15 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a8))).map Grid.toRows)
private def box30343_10_gram43_run32 : Option (Grid 12) := box30343_10_gram43_run32Rows.map Grid.ofRows
private theorem box30343_10_gram43_run32_eq : (box30343_10_gram43_run0.bind (run row30343Orientation.signs 15 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a8)) = box30343_10_gram43_run32 := by decide +kernel

private theorem box30343_10_gram43_run : box30343_10_gram41_right.bind (run row30343Orientation.signs 47 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a8a296a9b4a8b4a0b49184b07450747093905297b1a0b1ba71a9719571927190717251b051a0415041803121303210319795b475b481b4b174a17454714071) = box30343_10_gram43_run32 :=
  run_from_eq row30343Orientation.signs 32 15 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a8a296a9b4a8b4a0b49184b07450747093905297b1a0b1ba71a9719571927190717251b051a0415041803121303210319795b475b481b4b174a17454714071 box30343_10_gram43_run0_eq (box30343_10_gram43_run32_eq)

def box30343_10_gram43 : Tree 12 := .close 47 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a8a296a9b4a8b4a0b49184b07450747093905297b1a0b1ba71a9719571927190717251b051a0415041803121303210319795b475b481b4b174a17454714071
private theorem box30343_10_gram43_checked : box30343_10_gram43.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram43_run (by decide +kernel)

def box30343_10_gram41 : Tree 12 := .split 26 0x704340b172a675b49184a0747083b04354b1b051b04140312130321093b843b876a8b3973197b38797b487b481b48794ba74b174 1 7 (-14248342599949) box30343_10_gram42 box30343_10_gram43
private theorem box30343_10_gram41_checked : box30343_10_gram41.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram41_run box30343_10_gram41_left_eq box30343_10_gram41_right_eq box30343_10_gram42_checked box30343_10_gram43_checked

def box30343_10_gram39 : Tree 12 := .split 0 0x0 4 7 (-49410545027083) box30343_10_gram40 box30343_10_gram41
private theorem box30343_10_gram39_checked : box30343_10_gram39.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box30343_10_gram39_run box30343_10_gram39_left_eq box30343_10_gram39_right_eq box30343_10_gram40_checked box30343_10_gram41_checked

private def box30343_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram38_right.bind (run row30343Orientation.signs 32 0x97107093906297b1927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba715471b251b051a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba71))).map Grid.toRows)
private def box30343_10_gram44_run0 : Option (Grid 12) := box30343_10_gram44_run0Rows.map Grid.ofRows
private theorem box30343_10_gram44_run0_eq : (box30343_10_gram38_right.bind (run row30343Orientation.signs 32 0x97107093906297b1927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba715471b251b051a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba71)) = box30343_10_gram44_run0 := by decide +kernel

private def box30343_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_10_gram44_run0.bind (run row30343Orientation.signs 23 0x97107093906297b1927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b49184ba747083b04397b1))).map Grid.toRows)
private def box30343_10_gram44_run32 : Option (Grid 12) := box30343_10_gram44_run32Rows.map Grid.ofRows
private theorem box30343_10_gram44_run32_eq : (box30343_10_gram44_run0.bind (run row30343Orientation.signs 23 0x97107093906297b1927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b49184ba747083b04397b1)) = box30343_10_gram44_run32 := by decide +kernel

private theorem box30343_10_gram44_run : box30343_10_gram38_right.bind (run row30343Orientation.signs 55 0x97107093906297b1927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba715471b251b051a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba71) = box30343_10_gram44_run32 :=
  run_from_eq row30343Orientation.signs 32 23 0x97107093906297b1927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba715471b251b051a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba71 box30343_10_gram44_run0_eq (box30343_10_gram44_run32_eq)

def box30343_10_gram44 : Tree 12 := .close 55 0x97107093906297b1927172512130321093b860a8b397b38772b5a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba715471b251b051a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba71
private theorem box30343_10_gram44_checked : box30343_10_gram44.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box30343_10_gram44_run (by decide +kernel)

def box30343_10_gram38 : Tree 12 := .split 18 0x9041408180312130319797b481b49184b17474b181b4b17474b181b961a4b174a17474b1 1 7 (-681965058119) box30343_10_gram39 box30343_10_gram44
private theorem box30343_10_gram38_checked : box30343_10_gram38.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram38_run box30343_10_gram38_left_eq box30343_10_gram38_right_eq box30343_10_gram39_checked box30343_10_gram44_checked

def box30343_10_gram24 : Tree 12 := .split 0 0x0 1 7 (-27814720141779) box30343_10_gram25 box30343_10_gram38
theorem box30343_10_gram24_checked : box30343_10_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_10_gram24_run box30343_10_gram24_left_eq box30343_10_gram24_right_eq box30343_10_gram25_checked box30343_10_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
