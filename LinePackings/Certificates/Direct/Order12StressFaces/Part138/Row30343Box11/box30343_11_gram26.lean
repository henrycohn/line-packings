module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box11.Bounds

/-! # Gram checks for row 30343 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_11_gram26_run : box30343_11_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_11_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_11_gram0_right

private def box30343_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram0_right 0 0 1 7 (-30881887193617) false).map Grid.toRows)
private def box30343_11_gram26_left : Option (Grid 12) := box30343_11_gram26_leftRows.map Grid.ofRows
private theorem box30343_11_gram26_left_eq : splitChild? row30343Orientation.signs box30343_11_gram0_right 0 0 1 7 (-30881887193617) false = box30343_11_gram26_left := by decide +kernel

private def box30343_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram0_right 0 0 1 7 (-30881887193617) true).map Grid.toRows)
private def box30343_11_gram26_right : Option (Grid 12) := box30343_11_gram26_rightRows.map Grid.ofRows
private theorem box30343_11_gram26_right_eq : splitChild? row30343Orientation.signs box30343_11_gram0_right 0 0 1 7 (-30881887193617) true = box30343_11_gram26_right := by decide +kernel

private theorem box30343_11_gram27_run : box30343_11_gram26_left.bind (run row30343Orientation.signs 0 0x0) = box30343_11_gram26_left :=
  run_from_zero row30343Orientation.signs 0 box30343_11_gram26_left

private def box30343_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram26_left 0 0 4 7 (-72407424970673) false).map Grid.toRows)
private def box30343_11_gram27_left : Option (Grid 12) := box30343_11_gram27_leftRows.map Grid.ofRows
private theorem box30343_11_gram27_left_eq : splitChild? row30343Orientation.signs box30343_11_gram26_left 0 0 4 7 (-72407424970673) false = box30343_11_gram27_left := by decide +kernel

private def box30343_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram26_left 0 0 4 7 (-72407424970673) true).map Grid.toRows)
private def box30343_11_gram27_right : Option (Grid 12) := box30343_11_gram27_rightRows.map Grid.ofRows
private theorem box30343_11_gram27_right_eq : splitChild? row30343Orientation.signs box30343_11_gram26_left 0 0 4 7 (-72407424970673) true = box30343_11_gram27_right := by decide +kernel

private def box30343_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram27_left.bind (run row30343Orientation.signs 31 0x74ba3197a9b497b481b49184ba74b1747691b041a041403174ba61a8319797b4ba748791a97174ba43b8439775b481b471b481a461a4ba74b374b174a174))).map Grid.toRows)
private def box30343_11_gram28_run0 : Option (Grid 12) := box30343_11_gram28_run0Rows.map Grid.ofRows
private theorem box30343_11_gram28_run0_eq : (box30343_11_gram27_left.bind (run row30343Orientation.signs 31 0x74ba3197a9b497b481b49184ba74b1747691b041a041403174ba61a8319797b4ba748791a97174ba43b8439775b481b471b481a461a4ba74b374b174a174)) = box30343_11_gram28_run0 := by decide +kernel

private theorem box30343_11_gram28_run : box30343_11_gram27_left.bind (run row30343Orientation.signs 31 0x74ba3197a9b497b481b49184ba74b1747691b041a041403174ba61a8319797b4ba748791a97174ba43b8439775b481b471b481a461a4ba74b374b174a174) = box30343_11_gram28_run0 :=
  box30343_11_gram28_run0_eq

private def box30343_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram28_run0 0 0 1 7 (-60048243212019) false).map Grid.toRows)
private def box30343_11_gram28_left : Option (Grid 12) := box30343_11_gram28_leftRows.map Grid.ofRows
private theorem box30343_11_gram28_left_eq : splitChild? row30343Orientation.signs box30343_11_gram28_run0 0 0 1 7 (-60048243212019) false = box30343_11_gram28_left := by decide +kernel

private def box30343_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram28_run0 0 0 1 7 (-60048243212019) true).map Grid.toRows)
private def box30343_11_gram28_right : Option (Grid 12) := box30343_11_gram28_rightRows.map Grid.ofRows
private theorem box30343_11_gram28_right_eq : splitChild? row30343Orientation.signs box30343_11_gram28_run0 0 0 1 7 (-60048243212019) true = box30343_11_gram28_right := by decide +kernel

private def box30343_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram28_left.bind (run row30343Orientation.signs 18 0xb694a394b043403174ba64a964a83197a894918454b1a9b481b4ba74b174725190414031))).map Grid.toRows)
private def box30343_11_gram29_run0 : Option (Grid 12) := box30343_11_gram29_run0Rows.map Grid.ofRows
private theorem box30343_11_gram29_run0_eq : (box30343_11_gram28_left.bind (run row30343Orientation.signs 18 0xb694a394b043403174ba64a964a83197a894918454b1a9b481b4ba74b174725190414031)) = box30343_11_gram29_run0 := by decide +kernel

private theorem box30343_11_gram29_run : box30343_11_gram28_left.bind (run row30343Orientation.signs 18 0xb694a394b043403174ba64a964a83197a894918454b1a9b481b4ba74b174725190414031) = box30343_11_gram29_run0 :=
  box30343_11_gram29_run0_eq

private def box30343_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram29_run0 0 0 4 7 (-86881512829669) false).map Grid.toRows)
private def box30343_11_gram29_left : Option (Grid 12) := box30343_11_gram29_leftRows.map Grid.ofRows
private theorem box30343_11_gram29_left_eq : splitChild? row30343Orientation.signs box30343_11_gram29_run0 0 0 4 7 (-86881512829669) false = box30343_11_gram29_left := by decide +kernel

private def box30343_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram29_run0 0 0 4 7 (-86881512829669) true).map Grid.toRows)
private def box30343_11_gram29_right : Option (Grid 12) := box30343_11_gram29_rightRows.map Grid.ofRows
private theorem box30343_11_gram29_right_eq : splitChild? row30343Orientation.signs box30343_11_gram29_run0 0 0 4 7 (-86881512829669) true = box30343_11_gram29_right := by decide +kernel

private def box30343_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram29_left.bind (run row30343Orientation.signs 32 0x706470939062605260b1b09150419231903140312130321074ba64a961a993b843b8b6a876a865a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b481b4ba74b174a174))).map Grid.toRows)
private def box30343_11_gram30_run0 : Option (Grid 12) := box30343_11_gram30_run0Rows.map Grid.ofRows
private theorem box30343_11_gram30_run0_eq : (box30343_11_gram29_left.bind (run row30343Orientation.signs 32 0x706470939062605260b1b09150419231903140312130321074ba64a961a993b843b8b6a876a865a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b481b4ba74b174a174)) = box30343_11_gram30_run0 := by decide +kernel

private def box30343_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram30_run0.bind (run row30343Orientation.signs 6 0x706470939062605260b1b091))).map Grid.toRows)
private def box30343_11_gram30_run32 : Option (Grid 12) := box30343_11_gram30_run32Rows.map Grid.ofRows
private theorem box30343_11_gram30_run32_eq : (box30343_11_gram30_run0.bind (run row30343Orientation.signs 6 0x706470939062605260b1b091)) = box30343_11_gram30_run32 := by decide +kernel

private theorem box30343_11_gram30_run : box30343_11_gram29_left.bind (run row30343Orientation.signs 38 0x706470939062605260b1b09150419231903140312130321074ba64a961a993b843b8b6a876a865a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b481b4ba74b174a174) = box30343_11_gram30_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0x706470939062605260b1b09150419231903140312130321074ba64a961a993b843b8b6a876a865a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b481b4ba74b174a174 box30343_11_gram30_run0_eq (box30343_11_gram30_run32_eq)

def box30343_11_gram30 : Tree 12 := .close 38 0x706470939062605260b1b09150419231903140312130321074ba64a961a993b843b8b6a876a865a861a831b7b3a731972197b387a38792a6a296a9b4a8b497b487b4a5b481b4ba74b174a174
private theorem box30343_11_gram30_checked : box30343_11_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram30_run (by decide +kernel)

private def box30343_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram29_right.bind (run row30343Orientation.signs 32 0x10939062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174))).map Grid.toRows)
private def box30343_11_gram31_run0 : Option (Grid 12) := box30343_11_gram31_run0Rows.map Grid.ofRows
private theorem box30343_11_gram31_run0_eq : (box30343_11_gram29_right.bind (run row30343Orientation.signs 32 0x10939062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174)) = box30343_11_gram31_run0 := by decide +kernel

private def box30343_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram31_run0.bind (run row30343Orientation.signs 1 0x1093))).map Grid.toRows)
private def box30343_11_gram31_run32 : Option (Grid 12) := box30343_11_gram31_run32Rows.map Grid.ofRows
private theorem box30343_11_gram31_run32_eq : (box30343_11_gram31_run0.bind (run row30343Orientation.signs 1 0x1093)) = box30343_11_gram31_run32 := by decide +kernel

private theorem box30343_11_gram31_run : box30343_11_gram29_right.bind (run row30343Orientation.signs 33 0x10939062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174) = box30343_11_gram31_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x10939062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174 box30343_11_gram31_run0_eq (box30343_11_gram31_run32_eq)

def box30343_11_gram31 : Tree 12 := .close 33 0x10939062605260b1b09150419231903140312130321061a993b843b8b6a865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b174a1746174
private theorem box30343_11_gram31_checked : box30343_11_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram31_run (by decide +kernel)

def box30343_11_gram29 : Tree 12 := .split 18 0xb694a394b043403174ba64a964a83197a894918454b1a9b481b4ba74b174725190414031 4 7 (-86881512829669) box30343_11_gram30 box30343_11_gram31
private theorem box30343_11_gram29_checked : box30343_11_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram29_run box30343_11_gram29_left_eq box30343_11_gram29_right_eq box30343_11_gram30_checked box30343_11_gram31_checked

private def box30343_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram28_right.bind (run row30343Orientation.signs 32 0x109790a6709390626052a0b160b1b09150419231903140312130321093b843b8b6a865a861a831b731972197b38792a697b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031))).map Grid.toRows)
private def box30343_11_gram32_run0 : Option (Grid 12) := box30343_11_gram32_run0Rows.map Grid.ofRows
private theorem box30343_11_gram32_run0_eq : (box30343_11_gram28_right.bind (run row30343Orientation.signs 32 0x109790a6709390626052a0b160b1b09150419231903140312130321093b843b8b6a865a861a831b731972197b38792a697b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031)) = box30343_11_gram32_run0 := by decide +kernel

private def box30343_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram32_run0.bind (run row30343Orientation.signs 8 0x109790a6709390626052a0b160b1b091))).map Grid.toRows)
private def box30343_11_gram32_run32 : Option (Grid 12) := box30343_11_gram32_run32Rows.map Grid.ofRows
private theorem box30343_11_gram32_run32_eq : (box30343_11_gram32_run0.bind (run row30343Orientation.signs 8 0x109790a6709390626052a0b160b1b091)) = box30343_11_gram32_run32 := by decide +kernel

private theorem box30343_11_gram32_run : box30343_11_gram28_right.bind (run row30343Orientation.signs 40 0x109790a6709390626052a0b160b1b09150419231903140312130321093b843b8b6a865a861a831b731972197b38792a697b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031) = box30343_11_gram32_run32 :=
  run_from_eq row30343Orientation.signs 32 8 0x109790a6709390626052a0b160b1b09150419231903140312130321093b843b8b6a865a861a831b731972197b38792a697b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031 box30343_11_gram32_run0_eq (box30343_11_gram32_run32_eq)

def box30343_11_gram32 : Tree 12 := .close 40 0x109790a6709390626052a0b160b1b09150419231903140312130321093b843b8b6a865a861a831b731972197b38792a697b487b4a5b491b481b4a8949184ba74b174a174b07474b154b1725190414031
private theorem box30343_11_gram32_checked : box30343_11_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram32_run (by decide +kernel)

def box30343_11_gram28 : Tree 12 := .split 31 0x74ba3197a9b497b481b49184ba74b1747691b041a041403174ba61a8319797b4ba748791a97174ba43b8439775b481b471b481a461a4ba74b374b174a174 1 7 (-60048243212019) box30343_11_gram29 box30343_11_gram32
private theorem box30343_11_gram28_checked : box30343_11_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram28_run box30343_11_gram28_left_eq box30343_11_gram28_right_eq box30343_11_gram29_checked box30343_11_gram32_checked

private def box30343_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram27_right.bind (run row30343Orientation.signs 3 0x54b1b397b174))).map Grid.toRows)
private def box30343_11_gram33_run0 : Option (Grid 12) := box30343_11_gram33_run0Rows.map Grid.ofRows
private theorem box30343_11_gram33_run0_eq : (box30343_11_gram27_right.bind (run row30343Orientation.signs 3 0x54b1b397b174)) = box30343_11_gram33_run0 := by decide +kernel

private theorem box30343_11_gram33_run : box30343_11_gram27_right.bind (run row30343Orientation.signs 3 0x54b1b397b174) = box30343_11_gram33_run0 :=
  box30343_11_gram33_run0_eq

private def box30343_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram33_run0 0 0 1 7 (-57325996541467) false).map Grid.toRows)
private def box30343_11_gram33_left : Option (Grid 12) := box30343_11_gram33_leftRows.map Grid.ofRows
private theorem box30343_11_gram33_left_eq : splitChild? row30343Orientation.signs box30343_11_gram33_run0 0 0 1 7 (-57325996541467) false = box30343_11_gram33_left := by decide +kernel

private def box30343_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram33_run0 0 0 1 7 (-57325996541467) true).map Grid.toRows)
private def box30343_11_gram33_right : Option (Grid 12) := box30343_11_gram33_rightRows.map Grid.ofRows
private theorem box30343_11_gram33_right_eq : splitChild? row30343Orientation.signs box30343_11_gram33_run0 0 0 1 7 (-57325996541467) true = box30343_11_gram33_right := by decide +kernel

private def box30343_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram33_left.bind (run row30343Orientation.signs 16 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b775b4))).map Grid.toRows)
private def box30343_11_gram34_run0 : Option (Grid 12) := box30343_11_gram34_run0Rows.map Grid.ofRows
private theorem box30343_11_gram34_run0_eq : (box30343_11_gram33_left.bind (run row30343Orientation.signs 16 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b775b4)) = box30343_11_gram34_run0 := by decide +kernel

private theorem box30343_11_gram34_run : box30343_11_gram33_left.bind (run row30343Orientation.signs 16 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b775b4) = box30343_11_gram34_run0 :=
  box30343_11_gram34_run0_eq

private def box30343_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram34_run0 0 0 4 7 (-48951697687886) false).map Grid.toRows)
private def box30343_11_gram34_left : Option (Grid 12) := box30343_11_gram34_leftRows.map Grid.ofRows
private theorem box30343_11_gram34_left_eq : splitChild? row30343Orientation.signs box30343_11_gram34_run0 0 0 4 7 (-48951697687886) false = box30343_11_gram34_left := by decide +kernel

private def box30343_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram34_run0 0 0 4 7 (-48951697687886) true).map Grid.toRows)
private def box30343_11_gram34_right : Option (Grid 12) := box30343_11_gram34_rightRows.map Grid.ofRows
private theorem box30343_11_gram34_right_eq : splitChild? row30343Orientation.signs box30343_11_gram34_run0 0 0 4 7 (-48951697687886) true = box30343_11_gram34_right := by decide +kernel

private def box30343_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram34_left.bind (run row30343Orientation.signs 29 0x931090a6a9b4a0b4b0436052b051b041a041904150414031a9b893b843b865a83197b387a8b497b487b4a5b485b48794ba74b174a17491745471))).map Grid.toRows)
private def box30343_11_gram35_run0 : Option (Grid 12) := box30343_11_gram35_run0Rows.map Grid.ofRows
private theorem box30343_11_gram35_run0_eq : (box30343_11_gram34_left.bind (run row30343Orientation.signs 29 0x931090a6a9b4a0b4b0436052b051b041a041904150414031a9b893b843b865a83197b387a8b497b487b4a5b485b48794ba74b174a17491745471)) = box30343_11_gram35_run0 := by decide +kernel

private theorem box30343_11_gram35_run : box30343_11_gram34_left.bind (run row30343Orientation.signs 29 0x931090a6a9b4a0b4b0436052b051b041a041904150414031a9b893b843b865a83197b387a8b497b487b4a5b485b48794ba74b174a17491745471) = box30343_11_gram35_run0 :=
  box30343_11_gram35_run0_eq

def box30343_11_gram35 : Tree 12 := .close 29 0x931090a6a9b4a0b4b0436052b051b041a041904150414031a9b893b843b865a83197b387a8b497b487b4a5b485b48794ba74b174a17491745471
private theorem box30343_11_gram35_checked : box30343_11_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram35_run (by decide +kernel)

private def box30343_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram34_right.bind (run row30343Orientation.signs 22 0x87535310319785b475b4917450435471403193b843b8b39753973197b38797b487b495b475b4879491745471))).map Grid.toRows)
private def box30343_11_gram36_run0 : Option (Grid 12) := box30343_11_gram36_run0Rows.map Grid.ofRows
private theorem box30343_11_gram36_run0_eq : (box30343_11_gram34_right.bind (run row30343Orientation.signs 22 0x87535310319785b475b4917450435471403193b843b8b39753973197b38797b487b495b475b4879491745471)) = box30343_11_gram36_run0 := by decide +kernel

private theorem box30343_11_gram36_run : box30343_11_gram34_right.bind (run row30343Orientation.signs 22 0x87535310319785b475b4917450435471403193b843b8b39753973197b38797b487b495b475b4879491745471) = box30343_11_gram36_run0 :=
  box30343_11_gram36_run0_eq

def box30343_11_gram36 : Tree 12 := .close 22 0x87535310319785b475b4917450435471403193b843b8b39753973197b38797b487b495b475b4879491745471
private theorem box30343_11_gram36_checked : box30343_11_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram36_run (by decide +kernel)

def box30343_11_gram34 : Tree 12 := .split 16 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b775b4 4 7 (-48951697687886) box30343_11_gram35 box30343_11_gram36
private theorem box30343_11_gram34_checked : box30343_11_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram34_run box30343_11_gram34_left_eq box30343_11_gram34_right_eq box30343_11_gram35_checked box30343_11_gram36_checked

private def box30343_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram33_right.bind (run row30343Orientation.signs 2 0x54b1b174))).map Grid.toRows)
private def box30343_11_gram37_run0 : Option (Grid 12) := box30343_11_gram37_run0Rows.map Grid.ofRows
private theorem box30343_11_gram37_run0_eq : (box30343_11_gram33_right.bind (run row30343Orientation.signs 2 0x54b1b174)) = box30343_11_gram37_run0 := by decide +kernel

private theorem box30343_11_gram37_run : box30343_11_gram33_right.bind (run row30343Orientation.signs 2 0x54b1b174) = box30343_11_gram37_run0 :=
  box30343_11_gram37_run0_eq

private def box30343_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram37_run0 0 0 4 7 (-48951697687886) false).map Grid.toRows)
private def box30343_11_gram37_left : Option (Grid 12) := box30343_11_gram37_leftRows.map Grid.ofRows
private theorem box30343_11_gram37_left_eq : splitChild? row30343Orientation.signs box30343_11_gram37_run0 0 0 4 7 (-48951697687886) false = box30343_11_gram37_left := by decide +kernel

private def box30343_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram37_run0 0 0 4 7 (-48951697687886) true).map Grid.toRows)
private def box30343_11_gram37_right : Option (Grid 12) := box30343_11_gram37_rightRows.map Grid.ofRows
private theorem box30343_11_gram37_right_eq : splitChild? row30343Orientation.signs box30343_11_gram37_run0 0 0 4 7 (-48951697687886) true = box30343_11_gram37_right := by decide +kernel

private def box30343_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram37_left.bind (run row30343Orientation.signs 32 0x935253429532543295714271725172305310321053b742a6a29675b421937091425150419231903140312130321064a93197219792a6a9b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a48794ba74b174a174))).map Grid.toRows)
private def box30343_11_gram38_run0 : Option (Grid 12) := box30343_11_gram38_run0Rows.map Grid.ofRows
private theorem box30343_11_gram38_run0_eq : (box30343_11_gram37_left.bind (run row30343Orientation.signs 32 0x935253429532543295714271725172305310321053b742a6a29675b421937091425150419231903140312130321064a93197219792a6a9b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a48794ba74b174a174)) = box30343_11_gram38_run0 := by decide +kernel

private def box30343_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram38_run0.bind (run row30343Orientation.signs 17 0x935253429532543295714271725172305310321053b742a6a29675b4219370914251))).map Grid.toRows)
private def box30343_11_gram38_run32 : Option (Grid 12) := box30343_11_gram38_run32Rows.map Grid.ofRows
private theorem box30343_11_gram38_run32_eq : (box30343_11_gram38_run0.bind (run row30343Orientation.signs 17 0x935253429532543295714271725172305310321053b742a6a29675b4219370914251)) = box30343_11_gram38_run32 := by decide +kernel

private theorem box30343_11_gram38_run : box30343_11_gram37_left.bind (run row30343Orientation.signs 49 0x935253429532543295714271725172305310321053b742a6a29675b421937091425150419231903140312130321064a93197219792a6a9b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a48794ba74b174a174) = box30343_11_gram38_run32 :=
  run_from_eq row30343Orientation.signs 32 17 0x935253429532543295714271725172305310321053b742a6a29675b421937091425150419231903140312130321064a93197219792a6a9b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a48794ba74b174a174 box30343_11_gram38_run0_eq (box30343_11_gram38_run32_eq)

def box30343_11_gram38 : Tree 12 := .close 49 0x935253429532543295714271725172305310321053b742a6a29675b421937091425150419231903140312130321064a93197219792a6a9b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a48794ba74b174a174
private theorem box30343_11_gram38_checked : box30343_11_gram38.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram38_run (by decide +kernel)

private def box30343_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram37_right.bind (run row30343Orientation.signs 32 0x4085407585b475b450747093758390738073906250626052547192715071725170512130531065a860a83295a085a5b495b485b475b453b4a0b4758380735043a0b1547170515310539795b485b475b450b4b043704395715471b051504140315310319775b4917470835471b041a0419041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a1749174))).map Grid.toRows)
private def box30343_11_gram39_run0 : Option (Grid 12) := box30343_11_gram39_run0Rows.map Grid.ofRows
private theorem box30343_11_gram39_run0_eq : (box30343_11_gram37_right.bind (run row30343Orientation.signs 32 0x4085407585b475b450747093758390738073906250626052547192715071725170512130531065a860a83295a085a5b495b485b475b453b4a0b4758380735043a0b1547170515310539795b485b475b450b4b043704395715471b051504140315310319775b4917470835471b041a0419041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a1749174)) = box30343_11_gram39_run0 := by decide +kernel

private def box30343_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram39_run0.bind (run row30343Orientation.signs 32 0x4085407585b475b450747093758390738073906250626052547192715071725170512130531065a860a83295a085a5b495b485b475b453b4a0b4758380735043a0b1547170515310539795b485b475b4))).map Grid.toRows)
private def box30343_11_gram39_run32 : Option (Grid 12) := box30343_11_gram39_run32Rows.map Grid.ofRows
private theorem box30343_11_gram39_run32_eq : (box30343_11_gram39_run0.bind (run row30343Orientation.signs 32 0x4085407585b475b450747093758390738073906250626052547192715071725170512130531065a860a83295a085a5b495b485b475b453b4a0b4758380735043a0b1547170515310539795b485b475b4)) = box30343_11_gram39_run32 := by decide +kernel

private def box30343_11_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram39_run32.bind (run row30343Orientation.signs 8 0x4085407585b475b45074709375839073))).map Grid.toRows)
private def box30343_11_gram39_run64 : Option (Grid 12) := box30343_11_gram39_run64Rows.map Grid.ofRows
private theorem box30343_11_gram39_run64_eq : (box30343_11_gram39_run32.bind (run row30343Orientation.signs 8 0x4085407585b475b45074709375839073)) = box30343_11_gram39_run64 := by decide +kernel

private theorem box30343_11_gram39_run : box30343_11_gram37_right.bind (run row30343Orientation.signs 72 0x4085407585b475b450747093758390738073906250626052547192715071725170512130531065a860a83295a085a5b495b485b475b453b4a0b4758380735043a0b1547170515310539795b485b475b450b4b043704395715471b051504140315310319775b4917470835471b041a0419041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a1749174) = box30343_11_gram39_run64 :=
  run_from_eq row30343Orientation.signs 32 40 0x4085407585b475b450747093758390738073906250626052547192715071725170512130531065a860a83295a085a5b495b485b475b453b4a0b4758380735043a0b1547170515310539795b485b475b450b4b043704395715471b051504140315310319775b4917470835471b041a0419041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a1749174 box30343_11_gram39_run0_eq (run_from_eq row30343Orientation.signs 32 8 0x4085407585b475b450747093758390738073906250626052547192715071725170512130531065a860a83295a085a5b495b485b475b453b4a0b4758380735043a0b1547170515310539795b485b475b4 box30343_11_gram39_run32_eq (box30343_11_gram39_run64_eq))

def box30343_11_gram39 : Tree 12 := .close 72 0x4085407585b475b450747093758390738073906250626052547192715071725170512130531065a860a83295a085a5b495b485b475b453b4a0b4758380735043a0b1547170515310539795b485b475b450b4b043704395715471b051504140315310319775b4917470835471b041a0419041403193b843b8b3973197b387a8b497b487b475b48794ba74b174a1749174
private theorem box30343_11_gram39_checked : box30343_11_gram39.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram39_run (by decide +kernel)

def box30343_11_gram37 : Tree 12 := .split 2 0x54b1b174 4 7 (-48951697687886) box30343_11_gram38 box30343_11_gram39
private theorem box30343_11_gram37_checked : box30343_11_gram37.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram37_run box30343_11_gram37_left_eq box30343_11_gram37_right_eq box30343_11_gram38_checked box30343_11_gram39_checked

def box30343_11_gram33 : Tree 12 := .split 3 0x54b1b397b174 1 7 (-57325996541467) box30343_11_gram34 box30343_11_gram37
private theorem box30343_11_gram33_checked : box30343_11_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram33_run box30343_11_gram33_left_eq box30343_11_gram33_right_eq box30343_11_gram34_checked box30343_11_gram37_checked

def box30343_11_gram27 : Tree 12 := .split 0 0x0 4 7 (-72407424970673) box30343_11_gram28 box30343_11_gram33
private theorem box30343_11_gram27_checked : box30343_11_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram27_run box30343_11_gram27_left_eq box30343_11_gram27_right_eq box30343_11_gram28_checked box30343_11_gram33_checked

private def box30343_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram26_right.bind (run row30343Orientation.signs 15 0x918481b4b17474b154b1b17474b121308197319787b491b461a4b174a174))).map Grid.toRows)
private def box30343_11_gram40_run0 : Option (Grid 12) := box30343_11_gram40_run0Rows.map Grid.ofRows
private theorem box30343_11_gram40_run0_eq : (box30343_11_gram26_right.bind (run row30343Orientation.signs 15 0x918481b4b17474b154b1b17474b121308197319787b491b461a4b174a174)) = box30343_11_gram40_run0 := by decide +kernel

private theorem box30343_11_gram40_run : box30343_11_gram26_right.bind (run row30343Orientation.signs 15 0x918481b4b17474b154b1b17474b121308197319787b491b461a4b174a174) = box30343_11_gram40_run0 :=
  box30343_11_gram40_run0_eq

private def box30343_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram40_run0 0 0 1 7 (-4437777845767) false).map Grid.toRows)
private def box30343_11_gram40_left : Option (Grid 12) := box30343_11_gram40_leftRows.map Grid.ofRows
private theorem box30343_11_gram40_left_eq : splitChild? row30343Orientation.signs box30343_11_gram40_run0 0 0 1 7 (-4437777845767) false = box30343_11_gram40_left := by decide +kernel

private def box30343_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram40_run0 0 0 1 7 (-4437777845767) true).map Grid.toRows)
private def box30343_11_gram40_right : Option (Grid 12) := box30343_11_gram40_rightRows.map Grid.ofRows
private theorem box30343_11_gram40_right_eq : splitChild? row30343Orientation.signs box30343_11_gram40_run0 0 0 1 7 (-4437777845767) true = box30343_11_gram40_right := by decide +kernel

private def box30343_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram40_left.bind (run row30343Orientation.signs 2 0x547175b4))).map Grid.toRows)
private def box30343_11_gram41_run0 : Option (Grid 12) := box30343_11_gram41_run0Rows.map Grid.ofRows
private theorem box30343_11_gram41_run0_eq : (box30343_11_gram40_left.bind (run row30343Orientation.signs 2 0x547175b4)) = box30343_11_gram41_run0 := by decide +kernel

private theorem box30343_11_gram41_run : box30343_11_gram40_left.bind (run row30343Orientation.signs 2 0x547175b4) = box30343_11_gram41_run0 :=
  box30343_11_gram41_run0_eq

private def box30343_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram41_run0 0 0 4 7 (-49763730333275) false).map Grid.toRows)
private def box30343_11_gram41_left : Option (Grid 12) := box30343_11_gram41_leftRows.map Grid.ofRows
private theorem box30343_11_gram41_left_eq : splitChild? row30343Orientation.signs box30343_11_gram41_run0 0 0 4 7 (-49763730333275) false = box30343_11_gram41_left := by decide +kernel

private def box30343_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram41_run0 0 0 4 7 (-49763730333275) true).map Grid.toRows)
private def box30343_11_gram41_right : Option (Grid 12) := box30343_11_gram41_rightRows.map Grid.ofRows
private theorem box30343_11_gram41_right_eq : splitChild? row30343Orientation.signs box30343_11_gram41_run0 0 0 4 7 (-49763730333275) true = box30343_11_gram41_right := by decide +kernel

private def box30343_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram41_left.bind (run row30343Orientation.signs 27 0x932121303120321021a9319792a6a296a9b497b49184ba7474b1a971927172512130321093b83197b38797b487b481b4b174a1748741))).map Grid.toRows)
private def box30343_11_gram42_run0 : Option (Grid 12) := box30343_11_gram42_run0Rows.map Grid.ofRows
private theorem box30343_11_gram42_run0_eq : (box30343_11_gram41_left.bind (run row30343Orientation.signs 27 0x932121303120321021a9319792a6a296a9b497b49184ba7474b1a971927172512130321093b83197b38797b487b481b4b174a1748741)) = box30343_11_gram42_run0 := by decide +kernel

private theorem box30343_11_gram42_run : box30343_11_gram41_left.bind (run row30343Orientation.signs 27 0x932121303120321021a9319792a6a296a9b497b49184ba7474b1a971927172512130321093b83197b38797b487b481b4b174a1748741) = box30343_11_gram42_run0 :=
  box30343_11_gram42_run0_eq

def box30343_11_gram42 : Tree 12 := .close 27 0x932121303120321021a9319792a6a296a9b497b49184ba7474b1a971927172512130321093b83197b38797b487b481b4b174a1748741
private theorem box30343_11_gram42_checked : box30343_11_gram42.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram42_run (by decide +kernel)

private def box30343_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram41_right.bind (run row30343Orientation.signs 29 0x704340717043403121303210319772a675b49184708354b14251b041a0419041403193b843b876a8b397b387a8b497b487b481b48794ba74b174))).map Grid.toRows)
private def box30343_11_gram43_run0 : Option (Grid 12) := box30343_11_gram43_run0Rows.map Grid.ofRows
private theorem box30343_11_gram43_run0_eq : (box30343_11_gram41_right.bind (run row30343Orientation.signs 29 0x704340717043403121303210319772a675b49184708354b14251b041a0419041403193b843b876a8b397b387a8b497b487b481b48794ba74b174)) = box30343_11_gram43_run0 := by decide +kernel

private theorem box30343_11_gram43_run : box30343_11_gram41_right.bind (run row30343Orientation.signs 29 0x704340717043403121303210319772a675b49184708354b14251b041a0419041403193b843b876a8b397b387a8b497b487b481b48794ba74b174) = box30343_11_gram43_run0 :=
  box30343_11_gram43_run0_eq

private def box30343_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram43_run0 0 0 1 7 (-17659832519692) false).map Grid.toRows)
private def box30343_11_gram43_left : Option (Grid 12) := box30343_11_gram43_leftRows.map Grid.ofRows
private theorem box30343_11_gram43_left_eq : splitChild? row30343Orientation.signs box30343_11_gram43_run0 0 0 1 7 (-17659832519692) false = box30343_11_gram43_left := by decide +kernel

private def box30343_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_11_gram43_run0 0 0 1 7 (-17659832519692) true).map Grid.toRows)
private def box30343_11_gram43_right : Option (Grid 12) := box30343_11_gram43_rightRows.map Grid.ofRows
private theorem box30343_11_gram43_right_eq : splitChild? row30343Orientation.signs box30343_11_gram43_run0 0 0 1 7 (-17659832519692) true = box30343_11_gram43_right := by decide +kernel

private def box30343_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram43_left.bind (run row30343Orientation.signs 32 0x9062605292719071507172a0652060a8a2967093807390626052a0b192715071b051705160a875b450b4a8949184a0b154717251b05180313197a9b475b481b4b174a1745074b043a9715471))).map Grid.toRows)
private def box30343_11_gram44_run0 : Option (Grid 12) := box30343_11_gram44_run0Rows.map Grid.ofRows
private theorem box30343_11_gram44_run0_eq : (box30343_11_gram43_left.bind (run row30343Orientation.signs 32 0x9062605292719071507172a0652060a8a2967093807390626052a0b192715071b051705160a875b450b4a8949184a0b154717251b05180313197a9b475b481b4b174a1745074b043a9715471)) = box30343_11_gram44_run0 := by decide +kernel

private def box30343_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram44_run0.bind (run row30343Orientation.signs 6 0x9062605292719071507172a0))).map Grid.toRows)
private def box30343_11_gram44_run32 : Option (Grid 12) := box30343_11_gram44_run32Rows.map Grid.ofRows
private theorem box30343_11_gram44_run32_eq : (box30343_11_gram44_run0.bind (run row30343Orientation.signs 6 0x9062605292719071507172a0)) = box30343_11_gram44_run32 := by decide +kernel

private theorem box30343_11_gram44_run : box30343_11_gram43_left.bind (run row30343Orientation.signs 38 0x9062605292719071507172a0652060a8a2967093807390626052a0b192715071b051705160a875b450b4a8949184a0b154717251b05180313197a9b475b481b4b174a1745074b043a9715471) = box30343_11_gram44_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0x9062605292719071507172a0652060a8a2967093807390626052a0b192715071b051705160a875b450b4a8949184a0b154717251b05180313197a9b475b481b4b174a1745074b043a9715471 box30343_11_gram44_run0_eq (box30343_11_gram44_run32_eq)

def box30343_11_gram44 : Tree 12 := .close 38 0x9062605292719071507172a0652060a8a2967093807390626052a0b192715071b051705160a875b450b4a8949184a0b154717251b05180313197a9b475b481b4b174a1745074b043a9715471
private theorem box30343_11_gram44_checked : box30343_11_gram44.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box30343_11_gram44_run (by decide +kernel)

private def box30343_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram43_right.bind (run row30343Orientation.signs 32 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a83197a29672b5a9b475b4a0b49184b0745074b25470936592905297b154b1a0b1a97195715471927142717251b0515041803121303210319772b595b475b481b4b174a174b254b04375b154714271907140717251))).map Grid.toRows)
private def box30343_11_gram45_run0 : Option (Grid 12) := box30343_11_gram45_run0Rows.map Grid.ofRows
private theorem box30343_11_gram45_run0_eq : (box30343_11_gram43_right.bind (run row30343Orientation.signs 32 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a83197a29672b5a9b475b4a0b49184b0745074b25470936592905297b154b1a0b1a97195715471927142717251b0515041803121303210319772b595b475b481b4b174a174b254b04375b154714271907140717251)) = box30343_11_gram45_run0 := by decide +kernel

private def box30343_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram45_run0.bind (run row30343Orientation.signs 26 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a83197a29672b5a9b475b4a0b49184b0745074b254))).map Grid.toRows)
private def box30343_11_gram45_run32 : Option (Grid 12) := box30343_11_gram45_run32Rows.map Grid.ofRows
private theorem box30343_11_gram45_run32_eq : (box30343_11_gram45_run0.bind (run row30343Orientation.signs 26 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a83197a29672b5a9b475b4a0b49184b0745074b254)) = box30343_11_gram45_run32 := by decide +kernel

private theorem box30343_11_gram45_run : box30343_11_gram43_right.bind (run row30343Orientation.signs 58 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a83197a29672b5a9b475b4a0b49184b0745074b25470936592905297b154b1a0b1a97195715471927142717251b0515041803121303210319772b595b475b481b4b174a174b254b04375b154714271907140717251) = box30343_11_gram45_run32 :=
  run_from_eq row30343Orientation.signs 32 26 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a83197a29672b5a9b475b4a0b49184b0745074b25470936592905297b154b1a0b1a97195715471927142717251b0515041803121303210319772b595b475b481b4b174a174b254b04375b154714271907140717251 box30343_11_gram45_run0_eq (box30343_11_gram45_run32_eq)

def box30343_11_gram45 : Tree 12 := .close 58 0x9062605260b1b0919271b0719071507172a021306120321021a9b6a861a860a83197a29672b5a9b475b4a0b49184b0745074b25470936592905297b154b1a0b1a97195715471927142717251b0515041803121303210319772b595b475b481b4b174a174b254b04375b154714271907140717251
private theorem box30343_11_gram45_checked : box30343_11_gram45.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram45_run (by decide +kernel)

def box30343_11_gram43 : Tree 12 := .split 29 0x704340717043403121303210319772a675b49184708354b14251b041a0419041403193b843b876a8b397b387a8b497b487b481b48794ba74b174 1 7 (-17659832519692) box30343_11_gram44 box30343_11_gram45
private theorem box30343_11_gram43_checked : box30343_11_gram43.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram43_run box30343_11_gram43_left_eq box30343_11_gram43_right_eq box30343_11_gram44_checked box30343_11_gram45_checked

def box30343_11_gram41 : Tree 12 := .split 2 0x547175b4 4 7 (-49763730333275) box30343_11_gram42 box30343_11_gram43
private theorem box30343_11_gram41_checked : box30343_11_gram41.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box30343_11_gram41_run box30343_11_gram41_left_eq box30343_11_gram41_right_eq box30343_11_gram42_checked box30343_11_gram43_checked

private def box30343_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram40_right.bind (run row30343Orientation.signs 32 0x97313190931093b8b3973197906297b160b192717251b05190312130321021a9b6a861a8b387a29672b5a9b4a8b497b487b475b4a1b491849084ba74b04375b174b1b0814081ba7154719271b2517251a94180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a17474b1ba715471))).map Grid.toRows)
private def box30343_11_gram46_run0 : Option (Grid 12) := box30343_11_gram46_run0Rows.map Grid.ofRows
private theorem box30343_11_gram46_run0_eq : (box30343_11_gram40_right.bind (run row30343Orientation.signs 32 0x97313190931093b8b3973197906297b160b192717251b05190312130321021a9b6a861a8b387a29672b5a9b4a8b497b487b475b4a1b491849084ba74b04375b174b1b0814081ba7154719271b2517251a94180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a17474b1ba715471)) = box30343_11_gram46_run0 := by decide +kernel

private def box30343_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_11_gram46_run0.bind (run row30343Orientation.signs 28 0x97313190931093b8b3973197906297b160b192717251b05190312130321021a9b6a861a8b387a29672b5a9b4a8b497b487b475b4a1b49184))).map Grid.toRows)
private def box30343_11_gram46_run32 : Option (Grid 12) := box30343_11_gram46_run32Rows.map Grid.ofRows
private theorem box30343_11_gram46_run32_eq : (box30343_11_gram46_run0.bind (run row30343Orientation.signs 28 0x97313190931093b8b3973197906297b160b192717251b05190312130321021a9b6a861a8b387a29672b5a9b4a8b497b487b475b4a1b49184)) = box30343_11_gram46_run32 := by decide +kernel

private theorem box30343_11_gram46_run : box30343_11_gram40_right.bind (run row30343Orientation.signs 60 0x97313190931093b8b3973197906297b160b192717251b05190312130321021a9b6a861a8b387a29672b5a9b4a8b497b487b475b4a1b491849084ba74b04375b174b1b0814081ba7154719271b2517251a94180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a17474b1ba715471) = box30343_11_gram46_run32 :=
  run_from_eq row30343Orientation.signs 32 28 0x97313190931093b8b3973197906297b160b192717251b05190312130321021a9b6a861a8b387a29672b5a9b4a8b497b487b475b4a1b491849084ba74b04375b174b1b0814081ba7154719271b2517251a94180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a17474b1ba715471 box30343_11_gram46_run0_eq (box30343_11_gram46_run32_eq)

def box30343_11_gram46 : Tree 12 := .close 60 0x97313190931093b8b3973197906297b160b192717251b05190312130321021a9b6a861a8b387a29672b5a9b4a8b497b487b475b4a1b491849084ba74b04375b174b1b0814081ba7154719271b2517251a94180312130321093b843b8b3973197b38797b487b475b4a1b481b48794b174a17474b1ba715471
private theorem box30343_11_gram46_checked : box30343_11_gram46.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box30343_11_gram46_run (by decide +kernel)

def box30343_11_gram40 : Tree 12 := .split 15 0x918481b4b17474b154b1b17474b121308197319787b491b461a4b174a174 1 7 (-4437777845767) box30343_11_gram41 box30343_11_gram46
private theorem box30343_11_gram40_checked : box30343_11_gram40.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram40_run box30343_11_gram40_left_eq box30343_11_gram40_right_eq box30343_11_gram41_checked box30343_11_gram46_checked

def box30343_11_gram26 : Tree 12 := .split 0 0x0 1 7 (-30881887193617) box30343_11_gram27 box30343_11_gram40
theorem box30343_11_gram26_checked : box30343_11_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_11_gram26_run box30343_11_gram26_left_eq box30343_11_gram26_right_eq box30343_11_gram27_checked box30343_11_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
