module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box09.Bounds

/-! # Gram checks for row 30343 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_9_gram24_run : box30343_9_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_9_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_9_gram0_right

private def box30343_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram0_right 0 0 1 7 (-24794677837948) false).map Grid.toRows)
private def box30343_9_gram24_left : Option (Grid 12) := box30343_9_gram24_leftRows.map Grid.ofRows
private theorem box30343_9_gram24_left_eq : splitChild? row30343Orientation.signs box30343_9_gram0_right 0 0 1 7 (-24794677837948) false = box30343_9_gram24_left := by decide +kernel

private def box30343_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram0_right 0 0 1 7 (-24794677837948) true).map Grid.toRows)
private def box30343_9_gram24_right : Option (Grid 12) := box30343_9_gram24_rightRows.map Grid.ofRows
private theorem box30343_9_gram24_right_eq : splitChild? row30343Orientation.signs box30343_9_gram0_right 0 0 1 7 (-24794677837948) true = box30343_9_gram24_right := by decide +kernel

private theorem box30343_9_gram25_run : box30343_9_gram24_left.bind (run row30343Orientation.signs 0 0x0) = box30343_9_gram24_left :=
  run_from_zero row30343Orientation.signs 0 box30343_9_gram24_left

private def box30343_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram24_left 0 0 4 7 (-71862173013333) false).map Grid.toRows)
private def box30343_9_gram25_left : Option (Grid 12) := box30343_9_gram25_leftRows.map Grid.ofRows
private theorem box30343_9_gram25_left_eq : splitChild? row30343Orientation.signs box30343_9_gram24_left 0 0 4 7 (-71862173013333) false = box30343_9_gram25_left := by decide +kernel

private def box30343_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram24_left 0 0 4 7 (-71862173013333) true).map Grid.toRows)
private def box30343_9_gram25_right : Option (Grid 12) := box30343_9_gram25_rightRows.map Grid.ofRows
private theorem box30343_9_gram25_right_eq : splitChild? row30343Orientation.signs box30343_9_gram24_left 0 0 4 7 (-71862173013333) true = box30343_9_gram25_right := by decide +kernel

private def box30343_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram25_left.bind (run row30343Orientation.signs 29 0x74ba64a9a9b481b4ba74b17474baba74b041403174ba319797b49184ba748791a97174ba43b8439775b481b471b481a461a4ba74b374b174a174))).map Grid.toRows)
private def box30343_9_gram26_run0 : Option (Grid 12) := box30343_9_gram26_run0Rows.map Grid.ofRows
private theorem box30343_9_gram26_run0_eq : (box30343_9_gram25_left.bind (run row30343Orientation.signs 29 0x74ba64a9a9b481b4ba74b17474baba74b041403174ba319797b49184ba748791a97174ba43b8439775b481b471b481a461a4ba74b374b174a174)) = box30343_9_gram26_run0 := by decide +kernel

private theorem box30343_9_gram26_run : box30343_9_gram25_left.bind (run row30343Orientation.signs 29 0x74ba64a9a9b481b4ba74b17474baba74b041403174ba319797b49184ba748791a97174ba43b8439775b481b471b481a461a4ba74b374b174a174) = box30343_9_gram26_run0 :=
  box30343_9_gram26_run0_eq

private def box30343_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram26_run0 0 0 1 7 (-54385727924801) false).map Grid.toRows)
private def box30343_9_gram26_left : Option (Grid 12) := box30343_9_gram26_leftRows.map Grid.ofRows
private theorem box30343_9_gram26_left_eq : splitChild? row30343Orientation.signs box30343_9_gram26_run0 0 0 1 7 (-54385727924801) false = box30343_9_gram26_left := by decide +kernel

private def box30343_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram26_run0 0 0 1 7 (-54385727924801) true).map Grid.toRows)
private def box30343_9_gram26_right : Option (Grid 12) := box30343_9_gram26_rightRows.map Grid.ofRows
private theorem box30343_9_gram26_right_eq : splitChild? row30343Orientation.signs box30343_9_gram26_run0 0 0 1 7 (-54385727924801) true = box30343_9_gram26_right := by decide +kernel

private def box30343_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram26_left.bind (run row30343Orientation.signs 32 0x506260b4b051506260b4b051506260b4b051506260b4b051b0435062403165a83197a5b460b4b694b04354b1ba74b0749041403174ba64a993b843b864a831b73197b38792a6a9b497b487b4a8949184ba74b174))).map Grid.toRows)
private def box30343_9_gram27_run0 : Option (Grid 12) := box30343_9_gram27_run0Rows.map Grid.ofRows
private theorem box30343_9_gram27_run0_eq : (box30343_9_gram26_left.bind (run row30343Orientation.signs 32 0x506260b4b051506260b4b051506260b4b051506260b4b051b0435062403165a83197a5b460b4b694b04354b1ba74b0749041403174ba64a993b843b864a831b73197b38792a6a9b497b487b4a8949184ba74b174)) = box30343_9_gram27_run0 := by decide +kernel

private def box30343_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram27_run0.bind (run row30343Orientation.signs 10 0x506260b4b051506260b4b051506260b4b0515062))).map Grid.toRows)
private def box30343_9_gram27_run32 : Option (Grid 12) := box30343_9_gram27_run32Rows.map Grid.ofRows
private theorem box30343_9_gram27_run32_eq : (box30343_9_gram27_run0.bind (run row30343Orientation.signs 10 0x506260b4b051506260b4b051506260b4b0515062)) = box30343_9_gram27_run32 := by decide +kernel

private theorem box30343_9_gram27_run : box30343_9_gram26_left.bind (run row30343Orientation.signs 42 0x506260b4b051506260b4b051506260b4b051506260b4b051b0435062403165a83197a5b460b4b694b04354b1ba74b0749041403174ba64a993b843b864a831b73197b38792a6a9b497b487b4a8949184ba74b174) = box30343_9_gram27_run32 :=
  run_from_eq row30343Orientation.signs 32 10 0x506260b4b051506260b4b051506260b4b051506260b4b051b0435062403165a83197a5b460b4b694b04354b1ba74b0749041403174ba64a993b843b864a831b73197b38792a6a9b497b487b4a8949184ba74b174 box30343_9_gram27_run0_eq (box30343_9_gram27_run32_eq)

private def box30343_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram27_run32 0 0 4 7 (-87218312125363) false).map Grid.toRows)
private def box30343_9_gram27_left : Option (Grid 12) := box30343_9_gram27_leftRows.map Grid.ofRows
private theorem box30343_9_gram27_left_eq : splitChild? row30343Orientation.signs box30343_9_gram27_run32 0 0 4 7 (-87218312125363) false = box30343_9_gram27_left := by decide +kernel

private def box30343_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram27_run32 0 0 4 7 (-87218312125363) true).map Grid.toRows)
private def box30343_9_gram27_right : Option (Grid 12) := box30343_9_gram27_rightRows.map Grid.ofRows
private theorem box30343_9_gram27_right_eq : splitChild? row30343Orientation.signs box30343_9_gram27_run32 0 0 4 7 (-87218312125363) true = box30343_9_gram27_right := by decide +kernel

private def box30343_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram27_left.bind (run row30343Orientation.signs 31 0x9062605260b1b091b05150419231903140312130321061a993b843b8b6a865a8619731972197b38792a6a296a9b4a8b497b487b4a5b4ba74b174a1747251))).map Grid.toRows)
private def box30343_9_gram28_run0 : Option (Grid 12) := box30343_9_gram28_run0Rows.map Grid.ofRows
private theorem box30343_9_gram28_run0_eq : (box30343_9_gram27_left.bind (run row30343Orientation.signs 31 0x9062605260b1b091b05150419231903140312130321061a993b843b8b6a865a8619731972197b38792a6a296a9b4a8b497b487b4a5b4ba74b174a1747251)) = box30343_9_gram28_run0 := by decide +kernel

private theorem box30343_9_gram28_run : box30343_9_gram27_left.bind (run row30343Orientation.signs 31 0x9062605260b1b091b05150419231903140312130321061a993b843b8b6a865a8619731972197b38792a6a296a9b4a8b497b487b4a5b4ba74b174a1747251) = box30343_9_gram28_run0 :=
  box30343_9_gram28_run0_eq

def box30343_9_gram28 : Tree 12 := .close 31 0x9062605260b1b091b05150419231903140312130321061a993b843b8b6a865a8619731972197b38792a6a296a9b4a8b497b487b4a5b4ba74b174a1747251
private theorem box30343_9_gram28_checked : box30343_9_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram28_run (by decide +kernel)

private def box30343_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram27_right.bind (run row30343Orientation.signs 28 0x9062605250419231903140312130321093b843b865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b1747251b051))).map Grid.toRows)
private def box30343_9_gram29_run0 : Option (Grid 12) := box30343_9_gram29_run0Rows.map Grid.ofRows
private theorem box30343_9_gram29_run0_eq : (box30343_9_gram27_right.bind (run row30343Orientation.signs 28 0x9062605250419231903140312130321093b843b865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b1747251b051)) = box30343_9_gram29_run0 := by decide +kernel

private theorem box30343_9_gram29_run : box30343_9_gram27_right.bind (run row30343Orientation.signs 28 0x9062605250419231903140312130321093b843b865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b1747251b051) = box30343_9_gram29_run0 :=
  box30343_9_gram29_run0_eq

def box30343_9_gram29 : Tree 12 := .close 28 0x9062605250419231903140312130321093b843b865a831b731972197b387938792a6a296a9b4a8b497b487b4a5b460b4ba74b1747251b051
private theorem box30343_9_gram29_checked : box30343_9_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram29_run (by decide +kernel)

def box30343_9_gram27 : Tree 12 := .split 42 0x506260b4b051506260b4b051506260b4b051506260b4b051b0435062403165a83197a5b460b4b694b04354b1ba74b0749041403174ba64a993b843b864a831b73197b38792a6a9b497b487b4a8949184ba74b174 4 7 (-87218312125363) box30343_9_gram28 box30343_9_gram29
private theorem box30343_9_gram27_checked : box30343_9_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram27_run box30343_9_gram27_left_eq box30343_9_gram27_right_eq box30343_9_gram28_checked box30343_9_gram29_checked

private def box30343_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram26_right.bind (run row30343Orientation.signs 32 0xa296a2b4b2544293425354b154714251534192312130321093b843b853b731b731972197b38792a642a6a296a9b497b487b475b49184ba74b17474b154b1547172512130))).map Grid.toRows)
private def box30343_9_gram30_run0 : Option (Grid 12) := box30343_9_gram30_run0Rows.map Grid.ofRows
private theorem box30343_9_gram30_run0_eq : (box30343_9_gram26_right.bind (run row30343Orientation.signs 32 0xa296a2b4b2544293425354b154714251534192312130321093b843b853b731b731972197b38792a642a6a296a9b497b487b475b49184ba74b17474b154b1547172512130)) = box30343_9_gram30_run0 := by decide +kernel

private def box30343_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram30_run0.bind (run row30343Orientation.signs 2 0xa296a2b4))).map Grid.toRows)
private def box30343_9_gram30_run32 : Option (Grid 12) := box30343_9_gram30_run32Rows.map Grid.ofRows
private theorem box30343_9_gram30_run32_eq : (box30343_9_gram30_run0.bind (run row30343Orientation.signs 2 0xa296a2b4)) = box30343_9_gram30_run32 := by decide +kernel

private theorem box30343_9_gram30_run : box30343_9_gram26_right.bind (run row30343Orientation.signs 34 0xa296a2b4b2544293425354b154714251534192312130321093b843b853b731b731972197b38792a642a6a296a9b497b487b475b49184ba74b17474b154b1547172512130) = box30343_9_gram30_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0xa296a2b4b2544293425354b154714251534192312130321093b843b853b731b731972197b38792a642a6a296a9b497b487b475b49184ba74b17474b154b1547172512130 box30343_9_gram30_run0_eq (box30343_9_gram30_run32_eq)

def box30343_9_gram30 : Tree 12 := .close 34 0xa296a2b4b2544293425354b154714251534192312130321093b843b853b731b731972197b38792a642a6a296a9b497b487b475b49184ba74b17474b154b1547172512130
private theorem box30343_9_gram30_checked : box30343_9_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram30_run (by decide +kernel)

def box30343_9_gram26 : Tree 12 := .split 29 0x74ba64a9a9b481b4ba74b17474baba74b041403174ba319797b49184ba748791a97174ba43b8439775b481b471b481a461a4ba74b374b174a174 1 7 (-54385727924801) box30343_9_gram27 box30343_9_gram30
private theorem box30343_9_gram26_checked : box30343_9_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram26_run box30343_9_gram26_left_eq box30343_9_gram26_right_eq box30343_9_gram27_checked box30343_9_gram30_checked

private def box30343_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram25_right.bind (run row30343Orientation.signs 4 0x54b197b48794b174))).map Grid.toRows)
private def box30343_9_gram31_run0 : Option (Grid 12) := box30343_9_gram31_run0Rows.map Grid.ofRows
private theorem box30343_9_gram31_run0_eq : (box30343_9_gram25_right.bind (run row30343Orientation.signs 4 0x54b197b48794b174)) = box30343_9_gram31_run0 := by decide +kernel

private theorem box30343_9_gram31_run : box30343_9_gram25_right.bind (run row30343Orientation.signs 4 0x54b197b48794b174) = box30343_9_gram31_run0 :=
  box30343_9_gram31_run0_eq

private def box30343_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram31_run0 0 0 1 7 (-52606146802533) false).map Grid.toRows)
private def box30343_9_gram31_left : Option (Grid 12) := box30343_9_gram31_leftRows.map Grid.ofRows
private theorem box30343_9_gram31_left_eq : splitChild? row30343Orientation.signs box30343_9_gram31_run0 0 0 1 7 (-52606146802533) false = box30343_9_gram31_left := by decide +kernel

private def box30343_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram31_run0 0 0 1 7 (-52606146802533) true).map Grid.toRows)
private def box30343_9_gram31_right : Option (Grid 12) := box30343_9_gram31_rightRows.map Grid.ofRows
private theorem box30343_9_gram31_right_eq : splitChild? row30343Orientation.signs box30343_9_gram31_run0 0 0 1 7 (-52606146802533) true = box30343_9_gram31_right := by decide +kernel

private def box30343_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram31_left.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4))).map Grid.toRows)
private def box30343_9_gram32_run0 : Option (Grid 12) := box30343_9_gram32_run0Rows.map Grid.ofRows
private theorem box30343_9_gram32_run0_eq : (box30343_9_gram31_left.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4)) = box30343_9_gram32_run0 := by decide +kernel

private theorem box30343_9_gram32_run : box30343_9_gram31_left.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4) = box30343_9_gram32_run0 :=
  box30343_9_gram32_run0_eq

private def box30343_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram32_run0 0 0 4 7 (-47589789937624) false).map Grid.toRows)
private def box30343_9_gram32_left : Option (Grid 12) := box30343_9_gram32_leftRows.map Grid.ofRows
private theorem box30343_9_gram32_left_eq : splitChild? row30343Orientation.signs box30343_9_gram32_run0 0 0 4 7 (-47589789937624) false = box30343_9_gram32_left := by decide +kernel

private def box30343_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram32_run0 0 0 4 7 (-47589789937624) true).map Grid.toRows)
private def box30343_9_gram32_right : Option (Grid 12) := box30343_9_gram32_rightRows.map Grid.ofRows
private theorem box30343_9_gram32_right_eq : splitChild? row30343Orientation.signs box30343_9_gram32_run0 0 0 4 7 (-47589789937624) true = box30343_9_gram32_right := by decide +kernel

private def box30343_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram32_left.bind (run row30343Orientation.signs 32 0x908790a680a670a6a096a9b4a0b49084709390838073b04390626052b051a0517051b04170415041403176baa9b893b843b865a83197b387a8b497b487b4a5b4ba74b174a1749174))).map Grid.toRows)
private def box30343_9_gram33_run0 : Option (Grid 12) := box30343_9_gram33_run0Rows.map Grid.ofRows
private theorem box30343_9_gram33_run0_eq : (box30343_9_gram32_left.bind (run row30343Orientation.signs 32 0x908790a680a670a6a096a9b4a0b49084709390838073b04390626052b051a0517051b04170415041403176baa9b893b843b865a83197b387a8b497b487b4a5b4ba74b174a1749174)) = box30343_9_gram33_run0 := by decide +kernel

private def box30343_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram33_run0.bind (run row30343Orientation.signs 4 0x908790a680a670a6))).map Grid.toRows)
private def box30343_9_gram33_run32 : Option (Grid 12) := box30343_9_gram33_run32Rows.map Grid.ofRows
private theorem box30343_9_gram33_run32_eq : (box30343_9_gram33_run0.bind (run row30343Orientation.signs 4 0x908790a680a670a6)) = box30343_9_gram33_run32 := by decide +kernel

private theorem box30343_9_gram33_run : box30343_9_gram32_left.bind (run row30343Orientation.signs 36 0x908790a680a670a6a096a9b4a0b49084709390838073b04390626052b051a0517051b04170415041403176baa9b893b843b865a83197b387a8b497b487b4a5b4ba74b174a1749174) = box30343_9_gram33_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x908790a680a670a6a096a9b4a0b49084709390838073b04390626052b051a0517051b04170415041403176baa9b893b843b865a83197b387a8b497b487b4a5b4ba74b174a1749174 box30343_9_gram33_run0_eq (box30343_9_gram33_run32_eq)

def box30343_9_gram33 : Tree 12 := .close 36 0x908790a680a670a6a096a9b4a0b49084709390838073b04390626052b051a0517051b04170415041403176baa9b893b843b865a83197b387a8b497b487b4a5b4ba74b174a1749174
private theorem box30343_9_gram33_checked : box30343_9_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram33_run (by decide +kernel)

private def box30343_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram32_right.bind (run row30343Orientation.signs 31 0xa086a085a0b4b08480544083a0738073b043605240717051b04170415041403143b865a8a3b7b3973197b387a8b497b487b4a5b485b475b4ba7491745471))).map Grid.toRows)
private def box30343_9_gram34_run0 : Option (Grid 12) := box30343_9_gram34_run0Rows.map Grid.ofRows
private theorem box30343_9_gram34_run0_eq : (box30343_9_gram32_right.bind (run row30343Orientation.signs 31 0xa086a085a0b4b08480544083a0738073b043605240717051b04170415041403143b865a8a3b7b3973197b387a8b497b487b4a5b485b475b4ba7491745471)) = box30343_9_gram34_run0 := by decide +kernel

private theorem box30343_9_gram34_run : box30343_9_gram32_right.bind (run row30343Orientation.signs 31 0xa086a085a0b4b08480544083a0738073b043605240717051b04170415041403143b865a8a3b7b3973197b387a8b497b487b4a5b485b475b4ba7491745471) = box30343_9_gram34_run0 :=
  box30343_9_gram34_run0_eq

def box30343_9_gram34 : Tree 12 := .close 31 0xa086a085a0b4b08480544083a0738073b043605240717051b04170415041403143b865a8a3b7b3973197b387a8b497b487b4a5b485b475b4ba7491745471
private theorem box30343_9_gram34_checked : box30343_9_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram34_run (by decide +kernel)

def box30343_9_gram32 : Tree 12 := .split 17 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4 4 7 (-47589789937624) box30343_9_gram33 box30343_9_gram34
private theorem box30343_9_gram32_checked : box30343_9_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram32_run box30343_9_gram32_left_eq box30343_9_gram32_right_eq box30343_9_gram33_checked box30343_9_gram34_checked

private theorem box30343_9_gram35_run : box30343_9_gram31_right.bind (run row30343Orientation.signs 0 0x0) = box30343_9_gram31_right :=
  run_from_zero row30343Orientation.signs 0 box30343_9_gram31_right

private def box30343_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram31_right 0 0 4 7 (-47589789937624) false).map Grid.toRows)
private def box30343_9_gram35_left : Option (Grid 12) := box30343_9_gram35_leftRows.map Grid.ofRows
private theorem box30343_9_gram35_left_eq : splitChild? row30343Orientation.signs box30343_9_gram31_right 0 0 4 7 (-47589789937624) false = box30343_9_gram35_left := by decide +kernel

private def box30343_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram31_right 0 0 4 7 (-47589789937624) true).map Grid.toRows)
private def box30343_9_gram35_right : Option (Grid 12) := box30343_9_gram35_rightRows.map Grid.ofRows
private theorem box30343_9_gram35_right_eq : splitChild? row30343Orientation.signs box30343_9_gram31_right 0 0 4 7 (-47589789937624) true = box30343_9_gram35_right := by decide +kernel

private def box30343_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram35_left.bind (run row30343Orientation.signs 32 0x72917251729072303210219370939052709195715041923190314031213032103197219792a6a9b495b475b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_9_gram36_run0 : Option (Grid 12) := box30343_9_gram36_run0Rows.map Grid.ofRows
private theorem box30343_9_gram36_run0_eq : (box30343_9_gram35_left.bind (run row30343Orientation.signs 32 0x72917251729072303210219370939052709195715041923190314031213032103197219792a6a9b495b475b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174)) = box30343_9_gram36_run0 := by decide +kernel

private def box30343_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram36_run0.bind (run row30343Orientation.signs 10 0x7291725172907230321021937093905270919571))).map Grid.toRows)
private def box30343_9_gram36_run32 : Option (Grid 12) := box30343_9_gram36_run32Rows.map Grid.ofRows
private theorem box30343_9_gram36_run32_eq : (box30343_9_gram36_run0.bind (run row30343Orientation.signs 10 0x7291725172907230321021937093905270919571)) = box30343_9_gram36_run32 := by decide +kernel

private theorem box30343_9_gram36_run : box30343_9_gram35_left.bind (run row30343Orientation.signs 42 0x72917251729072303210219370939052709195715041923190314031213032103197219792a6a9b495b475b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174) = box30343_9_gram36_run32 :=
  run_from_eq row30343Orientation.signs 32 10 0x72917251729072303210219370939052709195715041923190314031213032103197219792a6a9b495b475b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174 box30343_9_gram36_run0_eq (box30343_9_gram36_run32_eq)

def box30343_9_gram36 : Tree 12 := .close 42 0x72917251729072303210219370939052709195715041923190314031213032103197219792a6a9b495b475b4918454b17251904140312130a9b893b843b83197b38797b487b475b491b481b481a4ba74b174a174
private theorem box30343_9_gram36_checked : box30343_9_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram36_run (by decide +kernel)

private def box30343_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram35_right.bind (run row30343Orientation.signs 32 0x80a6a086a085a5b485b480736052a0b15471705165a8a5b485b475b450b4b0435471b05150414031319775b454b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a1749174))).map Grid.toRows)
private def box30343_9_gram37_run0 : Option (Grid 12) := box30343_9_gram37_run0Rows.map Grid.ofRows
private theorem box30343_9_gram37_run0_eq : (box30343_9_gram35_right.bind (run row30343Orientation.signs 32 0x80a6a086a085a5b485b480736052a0b15471705165a8a5b485b475b450b4b0435471b05150414031319775b454b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a1749174)) = box30343_9_gram37_run0 := by decide +kernel

private def box30343_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram37_run0.bind (run row30343Orientation.signs 6 0x80a6a086a085a5b485b48073))).map Grid.toRows)
private def box30343_9_gram37_run32 : Option (Grid 12) := box30343_9_gram37_run32Rows.map Grid.ofRows
private theorem box30343_9_gram37_run32_eq : (box30343_9_gram37_run0.bind (run row30343Orientation.signs 6 0x80a6a086a085a5b485b48073)) = box30343_9_gram37_run32 := by decide +kernel

private theorem box30343_9_gram37_run : box30343_9_gram35_right.bind (run row30343Orientation.signs 38 0x80a6a086a085a5b485b480736052a0b15471705165a8a5b485b475b450b4b0435471b05150414031319775b454b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a1749174) = box30343_9_gram37_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0x80a6a086a085a5b485b480736052a0b15471705165a8a5b485b475b450b4b0435471b05150414031319775b454b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a1749174 box30343_9_gram37_run0_eq (box30343_9_gram37_run32_eq)

def box30343_9_gram37 : Tree 12 := .close 38 0x80a6a086a085a5b485b480736052a0b15471705165a8a5b485b475b450b4b0435471b05150414031319775b454b1b041a041403193b843b8b3973197b387a8b497b487b4ba74b174a1749174
private theorem box30343_9_gram37_checked : box30343_9_gram37.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram37_run (by decide +kernel)

def box30343_9_gram35 : Tree 12 := .split 0 0x0 4 7 (-47589789937624) box30343_9_gram36 box30343_9_gram37
private theorem box30343_9_gram35_checked : box30343_9_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram35_run box30343_9_gram35_left_eq box30343_9_gram35_right_eq box30343_9_gram36_checked box30343_9_gram37_checked

def box30343_9_gram31 : Tree 12 := .split 4 0x54b197b48794b174 1 7 (-52606146802533) box30343_9_gram32 box30343_9_gram35
private theorem box30343_9_gram31_checked : box30343_9_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram31_run box30343_9_gram31_left_eq box30343_9_gram31_right_eq box30343_9_gram32_checked box30343_9_gram35_checked

def box30343_9_gram25 : Tree 12 := .split 0 0x0 4 7 (-71862173013333) box30343_9_gram26 box30343_9_gram31
private theorem box30343_9_gram25_checked : box30343_9_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram25_run box30343_9_gram25_left_eq box30343_9_gram25_right_eq box30343_9_gram26_checked box30343_9_gram31_checked

private def box30343_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram24_right.bind (run row30343Orientation.signs 15 0x90844081803121303210319797b475b4918481b4b17474b181b9b17474b1))).map Grid.toRows)
private def box30343_9_gram38_run0 : Option (Grid 12) := box30343_9_gram38_run0Rows.map Grid.ofRows
private theorem box30343_9_gram38_run0_eq : (box30343_9_gram24_right.bind (run row30343Orientation.signs 15 0x90844081803121303210319797b475b4918481b4b17474b181b9b17474b1)) = box30343_9_gram38_run0 := by decide +kernel

private theorem box30343_9_gram38_run : box30343_9_gram24_right.bind (run row30343Orientation.signs 15 0x90844081803121303210319797b475b4918481b4b17474b181b9b17474b1) = box30343_9_gram38_run0 :=
  box30343_9_gram38_run0_eq

private def box30343_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram38_run0 0 0 1 7 (3016791126637) false).map Grid.toRows)
private def box30343_9_gram38_left : Option (Grid 12) := box30343_9_gram38_leftRows.map Grid.ofRows
private theorem box30343_9_gram38_left_eq : splitChild? row30343Orientation.signs box30343_9_gram38_run0 0 0 1 7 (3016791126637) false = box30343_9_gram38_left := by decide +kernel

private def box30343_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram38_run0 0 0 1 7 (3016791126637) true).map Grid.toRows)
private def box30343_9_gram38_right : Option (Grid 12) := box30343_9_gram38_rightRows.map Grid.ofRows
private theorem box30343_9_gram38_right_eq : splitChild? row30343Orientation.signs box30343_9_gram38_run0 0 0 1 7 (3016791126637) true = box30343_9_gram38_right := by decide +kernel

private def box30343_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram38_left.bind (run row30343Orientation.signs 3 0x547175b45471))).map Grid.toRows)
private def box30343_9_gram39_run0 : Option (Grid 12) := box30343_9_gram39_run0Rows.map Grid.ofRows
private theorem box30343_9_gram39_run0_eq : (box30343_9_gram38_left.bind (run row30343Orientation.signs 3 0x547175b45471)) = box30343_9_gram39_run0 := by decide +kernel

private theorem box30343_9_gram39_run : box30343_9_gram38_left.bind (run row30343Orientation.signs 3 0x547175b45471) = box30343_9_gram39_run0 :=
  box30343_9_gram39_run0_eq

private def box30343_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram39_run0 0 0 4 7 (-49072645109576) false).map Grid.toRows)
private def box30343_9_gram39_left : Option (Grid 12) := box30343_9_gram39_leftRows.map Grid.ofRows
private theorem box30343_9_gram39_left_eq : splitChild? row30343Orientation.signs box30343_9_gram39_run0 0 0 4 7 (-49072645109576) false = box30343_9_gram39_left := by decide +kernel

private def box30343_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram39_run0 0 0 4 7 (-49072645109576) true).map Grid.toRows)
private def box30343_9_gram39_right : Option (Grid 12) := box30343_9_gram39_rightRows.map Grid.ofRows
private theorem box30343_9_gram39_right_eq : splitChild? row30343Orientation.signs box30343_9_gram39_run0 0 0 4 7 (-49072645109576) true = box30343_9_gram39_right := by decide +kernel

private def box30343_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram39_left.bind (run row30343Orientation.signs 18 0x932121303120321021ba319792a6a296a9b4b174a1749271725121303210a9b897b4ba74))).map Grid.toRows)
private def box30343_9_gram40_run0 : Option (Grid 12) := box30343_9_gram40_run0Rows.map Grid.ofRows
private theorem box30343_9_gram40_run0_eq : (box30343_9_gram39_left.bind (run row30343Orientation.signs 18 0x932121303120321021ba319792a6a296a9b4b174a1749271725121303210a9b897b4ba74)) = box30343_9_gram40_run0 := by decide +kernel

private theorem box30343_9_gram40_run : box30343_9_gram39_left.bind (run row30343Orientation.signs 18 0x932121303120321021ba319792a6a296a9b4b174a1749271725121303210a9b897b4ba74) = box30343_9_gram40_run0 :=
  box30343_9_gram40_run0_eq

def box30343_9_gram40 : Tree 12 := .close 18 0x932121303120321021ba319792a6a296a9b4b174a1749271725121303210a9b897b4ba74
private theorem box30343_9_gram40_checked : box30343_9_gram40.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram40_run (by decide +kernel)

private def box30343_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram39_right.bind (run row30343Orientation.signs 32 0x21303210507440712130321070434071319772a695b475b49184708354b14251b051b041a0412130321093b843b876a8b3973197b387a8b497b487b481b48794ba74b174a174))).map Grid.toRows)
private def box30343_9_gram41_run0 : Option (Grid 12) := box30343_9_gram41_run0Rows.map Grid.ofRows
private theorem box30343_9_gram41_run0_eq : (box30343_9_gram39_right.bind (run row30343Orientation.signs 32 0x21303210507440712130321070434071319772a695b475b49184708354b14251b051b041a0412130321093b843b876a8b3973197b387a8b497b487b481b48794ba74b174a174)) = box30343_9_gram41_run0 := by decide +kernel

private def box30343_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram41_run0.bind (run row30343Orientation.signs 3 0x213032105074))).map Grid.toRows)
private def box30343_9_gram41_run32 : Option (Grid 12) := box30343_9_gram41_run32Rows.map Grid.ofRows
private theorem box30343_9_gram41_run32_eq : (box30343_9_gram41_run0.bind (run row30343Orientation.signs 3 0x213032105074)) = box30343_9_gram41_run32 := by decide +kernel

private theorem box30343_9_gram41_run : box30343_9_gram39_right.bind (run row30343Orientation.signs 35 0x21303210507440712130321070434071319772a695b475b49184708354b14251b051b041a0412130321093b843b876a8b3973197b387a8b497b487b481b48794ba74b174a174) = box30343_9_gram41_run32 :=
  run_from_eq row30343Orientation.signs 32 3 0x21303210507440712130321070434071319772a695b475b49184708354b14251b051b041a0412130321093b843b876a8b3973197b387a8b497b487b481b48794ba74b174a174 box30343_9_gram41_run0_eq (box30343_9_gram41_run32_eq)

private def box30343_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram41_run32 0 0 1 7 (-10888943355656) false).map Grid.toRows)
private def box30343_9_gram41_left : Option (Grid 12) := box30343_9_gram41_leftRows.map Grid.ofRows
private theorem box30343_9_gram41_left_eq : splitChild? row30343Orientation.signs box30343_9_gram41_run32 0 0 1 7 (-10888943355656) false = box30343_9_gram41_left := by decide +kernel

private def box30343_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_9_gram41_run32 0 0 1 7 (-10888943355656) true).map Grid.toRows)
private def box30343_9_gram41_right : Option (Grid 12) := box30343_9_gram41_rightRows.map Grid.ofRows
private theorem box30343_9_gram41_right_eq : splitChild? row30343Orientation.signs box30343_9_gram41_run32 0 0 1 7 (-10888943355656) true = box30343_9_gram41_right := by decide +kernel

private def box30343_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram41_left.bind (run row30343Orientation.signs 32 0x9062605292719071507172a0652060a8a29675b4a0b480b4a89491847093807390526052a0b15471927150717251b0517051a9b495b475b481b450b4b174a1747093b0439052a971957154719271907140717251))).map Grid.toRows)
private def box30343_9_gram42_run0 : Option (Grid 12) := box30343_9_gram42_run0Rows.map Grid.ofRows
private theorem box30343_9_gram42_run0_eq : (box30343_9_gram41_left.bind (run row30343Orientation.signs 32 0x9062605292719071507172a0652060a8a29675b4a0b480b4a89491847093807390526052a0b15471927150717251b0517051a9b495b475b481b450b4b174a1747093b0439052a971957154719271907140717251)) = box30343_9_gram42_run0 := by decide +kernel

private def box30343_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram42_run0.bind (run row30343Orientation.signs 10 0x9062605292719071507172a0652060a8a29675b4))).map Grid.toRows)
private def box30343_9_gram42_run32 : Option (Grid 12) := box30343_9_gram42_run32Rows.map Grid.ofRows
private theorem box30343_9_gram42_run32_eq : (box30343_9_gram42_run0.bind (run row30343Orientation.signs 10 0x9062605292719071507172a0652060a8a29675b4)) = box30343_9_gram42_run32 := by decide +kernel

private theorem box30343_9_gram42_run : box30343_9_gram41_left.bind (run row30343Orientation.signs 42 0x9062605292719071507172a0652060a8a29675b4a0b480b4a89491847093807390526052a0b15471927150717251b0517051a9b495b475b481b450b4b174a1747093b0439052a971957154719271907140717251) = box30343_9_gram42_run32 :=
  run_from_eq row30343Orientation.signs 32 10 0x9062605292719071507172a0652060a8a29675b4a0b480b4a89491847093807390526052a0b15471927150717251b0517051a9b495b475b481b450b4b174a1747093b0439052a971957154719271907140717251 box30343_9_gram42_run0_eq (box30343_9_gram42_run32_eq)

def box30343_9_gram42 : Tree 12 := .close 42 0x9062605292719071507172a0652060a8a29675b4a0b480b4a89491847093807390526052a0b15471927150717251b0517051a9b495b475b481b450b4b174a1747093b0439052a971957154719271907140717251
private theorem box30343_9_gram42_checked : box30343_9_gram42.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box30343_9_gram42_run (by decide +kernel)

private def box30343_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram41_right.bind (run row30343Orientation.signs 23 0x971091847093905297b19271725172b595b475b481b4b1745074b254709390529571547192714271907140717251))).map Grid.toRows)
private def box30343_9_gram43_run0 : Option (Grid 12) := box30343_9_gram43_run0Rows.map Grid.ofRows
private theorem box30343_9_gram43_run0_eq : (box30343_9_gram41_right.bind (run row30343Orientation.signs 23 0x971091847093905297b19271725172b595b475b481b4b1745074b254709390529571547192714271907140717251)) = box30343_9_gram43_run0 := by decide +kernel

private theorem box30343_9_gram43_run : box30343_9_gram41_right.bind (run row30343Orientation.signs 23 0x971091847093905297b19271725172b595b475b481b4b1745074b254709390529571547192714271907140717251) = box30343_9_gram43_run0 :=
  box30343_9_gram43_run0_eq

def box30343_9_gram43 : Tree 12 := .close 23 0x971091847093905297b19271725172b595b475b481b4b1745074b254709390529571547192714271907140717251
private theorem box30343_9_gram43_checked : box30343_9_gram43.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram43_run (by decide +kernel)

def box30343_9_gram41 : Tree 12 := .split 35 0x21303210507440712130321070434071319772a695b475b49184708354b14251b051b041a0412130321093b843b876a8b3973197b387a8b497b487b481b48794ba74b174a174 1 7 (-10888943355656) box30343_9_gram42 box30343_9_gram43
private theorem box30343_9_gram41_checked : box30343_9_gram41.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram41_run box30343_9_gram41_left_eq box30343_9_gram41_right_eq box30343_9_gram42_checked box30343_9_gram43_checked

def box30343_9_gram39 : Tree 12 := .split 3 0x547175b45471 4 7 (-49072645109576) box30343_9_gram40 box30343_9_gram41
private theorem box30343_9_gram39_checked : box30343_9_gram39.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box30343_9_gram39_run box30343_9_gram39_left_eq box30343_9_gram39_right_eq box30343_9_gram40_checked box30343_9_gram41_checked

private def box30343_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram38_right.bind (run row30343Orientation.signs 32 0x10977093906297b1927172512130321021a993b860a8b3973197b387a29672b5a9b4a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba7154719271b2517251b051a941a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471))).map Grid.toRows)
private def box30343_9_gram44_run0 : Option (Grid 12) := box30343_9_gram44_run0Rows.map Grid.ofRows
private theorem box30343_9_gram44_run0_eq : (box30343_9_gram38_right.bind (run row30343Orientation.signs 32 0x10977093906297b1927172512130321021a993b860a8b3973197b387a29672b5a9b4a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba7154719271b2517251b051a941a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471)) = box30343_9_gram44_run0 := by decide +kernel

private def box30343_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_9_gram44_run0.bind (run row30343Orientation.signs 31 0x10977093906297b1927172512130321021a993b860a8b3973197b387a29672b5a9b4a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b091))).map Grid.toRows)
private def box30343_9_gram44_run32 : Option (Grid 12) := box30343_9_gram44_run32Rows.map Grid.ofRows
private theorem box30343_9_gram44_run32_eq : (box30343_9_gram44_run0.bind (run row30343Orientation.signs 31 0x10977093906297b1927172512130321021a993b860a8b3973197b387a29672b5a9b4a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b091)) = box30343_9_gram44_run32 := by decide +kernel

private theorem box30343_9_gram44_run : box30343_9_gram38_right.bind (run row30343Orientation.signs 63 0x10977093906297b1927172512130321021a993b860a8b3973197b387a29672b5a9b4a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba7154719271b2517251b051a941a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471) = box30343_9_gram44_run32 :=
  run_from_eq row30343Orientation.signs 32 31 0x10977093906297b1927172512130321021a993b860a8b3973197b387a29672b5a9b4a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba7154719271b2517251b051a941a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471 box30343_9_gram44_run0_eq (box30343_9_gram44_run32_eq)

def box30343_9_gram44 : Tree 12 := .close 63 0x10977093906297b1927172512130321021a993b860a8b3973197b387a29672b5a9b4a8b497b487b475b4a0b49184ba747083b04397b175b174b1a0b1b0914081ba7154719271b2517251b051a941a041903180312130321093b843b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471
private theorem box30343_9_gram44_checked : box30343_9_gram44.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box30343_9_gram44_run (by decide +kernel)

def box30343_9_gram38 : Tree 12 := .split 15 0x90844081803121303210319797b475b4918481b4b17474b181b9b17474b1 1 7 (3016791126637) box30343_9_gram39 box30343_9_gram44
private theorem box30343_9_gram38_checked : box30343_9_gram38.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram38_run box30343_9_gram38_left_eq box30343_9_gram38_right_eq box30343_9_gram39_checked box30343_9_gram44_checked

def box30343_9_gram24 : Tree 12 := .split 0 0x0 1 7 (-24794677837948) box30343_9_gram25 box30343_9_gram38
theorem box30343_9_gram24_checked : box30343_9_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_9_gram24_run box30343_9_gram24_left_eq box30343_9_gram24_right_eq box30343_9_gram25_checked box30343_9_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
