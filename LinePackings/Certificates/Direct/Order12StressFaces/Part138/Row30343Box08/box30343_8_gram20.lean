module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box08.Bounds

/-! # Gram checks for row 30343 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_8_gram20_run : box30343_8_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_8_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_8_gram0_right

private def box30343_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram0_right 0 0 1 7 (-21820960719667) false).map Grid.toRows)
private def box30343_8_gram20_left : Option (Grid 12) := box30343_8_gram20_leftRows.map Grid.ofRows
private theorem box30343_8_gram20_left_eq : splitChild? row30343Orientation.signs box30343_8_gram0_right 0 0 1 7 (-21820960719667) false = box30343_8_gram20_left := by decide +kernel

private def box30343_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram0_right 0 0 1 7 (-21820960719667) true).map Grid.toRows)
private def box30343_8_gram20_right : Option (Grid 12) := box30343_8_gram20_rightRows.map Grid.ofRows
private theorem box30343_8_gram20_right_eq : splitChild? row30343Orientation.signs box30343_8_gram0_right 0 0 1 7 (-21820960719667) true = box30343_8_gram20_right := by decide +kernel

private theorem box30343_8_gram21_run : box30343_8_gram20_left.bind (run row30343Orientation.signs 0 0x0) = box30343_8_gram20_left :=
  run_from_zero row30343Orientation.signs 0 box30343_8_gram20_left

private def box30343_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram20_left 0 0 4 7 (-71574907458797) false).map Grid.toRows)
private def box30343_8_gram21_left : Option (Grid 12) := box30343_8_gram21_leftRows.map Grid.ofRows
private theorem box30343_8_gram21_left_eq : splitChild? row30343Orientation.signs box30343_8_gram20_left 0 0 4 7 (-71574907458797) false = box30343_8_gram21_left := by decide +kernel

private def box30343_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram20_left 0 0 4 7 (-71574907458797) true).map Grid.toRows)
private def box30343_8_gram21_right : Option (Grid 12) := box30343_8_gram21_rightRows.map Grid.ofRows
private theorem box30343_8_gram21_right_eq : splitChild? row30343Orientation.signs box30343_8_gram20_left 0 0 4 7 (-71574907458797) true = box30343_8_gram21_right := by decide +kernel

private def box30343_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram21_left.bind (run row30343Orientation.signs 32 0x74ba3197219792a6a9b497b481b4ba74b1747251b0414031213074ba9184ba7474ba43b8319797b481b49184ba74b174879174baba7474baa9b8439775b481b471b481a4ba74b374b174a174))).map Grid.toRows)
private def box30343_8_gram22_run0 : Option (Grid 12) := box30343_8_gram22_run0Rows.map Grid.ofRows
private theorem box30343_8_gram22_run0_eq : (box30343_8_gram21_left.bind (run row30343Orientation.signs 32 0x74ba3197219792a6a9b497b481b4ba74b1747251b0414031213074ba9184ba7474ba43b8319797b481b49184ba74b174879174baba7474baa9b8439775b481b471b481a4ba74b374b174a174)) = box30343_8_gram22_run0 := by decide +kernel

private def box30343_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram22_run0.bind (run row30343Orientation.signs 6 0x74ba3197219792a6a9b497b4))).map Grid.toRows)
private def box30343_8_gram22_run32 : Option (Grid 12) := box30343_8_gram22_run32Rows.map Grid.ofRows
private theorem box30343_8_gram22_run32_eq : (box30343_8_gram22_run0.bind (run row30343Orientation.signs 6 0x74ba3197219792a6a9b497b4)) = box30343_8_gram22_run32 := by decide +kernel

private theorem box30343_8_gram22_run : box30343_8_gram21_left.bind (run row30343Orientation.signs 38 0x74ba3197219792a6a9b497b481b4ba74b1747251b0414031213074ba9184ba7474ba43b8319797b481b49184ba74b174879174baba7474baa9b8439775b481b471b481a4ba74b374b174a174) = box30343_8_gram22_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0x74ba3197219792a6a9b497b481b4ba74b1747251b0414031213074ba9184ba7474ba43b8319797b481b49184ba74b174879174baba7474baa9b8439775b481b471b481a4ba74b374b174a174 box30343_8_gram22_run0_eq (box30343_8_gram22_run32_eq)

private def box30343_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram22_run32 0 0 1 7 (-51604061432688) false).map Grid.toRows)
private def box30343_8_gram22_left : Option (Grid 12) := box30343_8_gram22_leftRows.map Grid.ofRows
private theorem box30343_8_gram22_left_eq : splitChild? row30343Orientation.signs box30343_8_gram22_run32 0 0 1 7 (-51604061432688) false = box30343_8_gram22_left := by decide +kernel

private def box30343_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram22_run32 0 0 1 7 (-51604061432688) true).map Grid.toRows)
private def box30343_8_gram22_right : Option (Grid 12) := box30343_8_gram22_rightRows.map Grid.ofRows
private theorem box30343_8_gram22_right_eq : splitChild? row30343Orientation.signs box30343_8_gram22_run32 0 0 1 7 (-51604061432688) true = box30343_8_gram22_right := by decide +kernel

private def box30343_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram22_left.bind (run row30343Orientation.signs 32 0x21303297219772b592a4b274729375834253b243534242717251723053203210a29642962193709390629231321060b42193b05132103197219750626052709172514251213093b865a853b731972197b38792a6a9b497b487b4a5b460b4b694ba74b0437251904150414031213074ba64a993b843b864a831972197b38792a6a9b497b487b4a8949184ba74b07454b172512130))).map Grid.toRows)
private def box30343_8_gram23_run0 : Option (Grid 12) := box30343_8_gram23_run0Rows.map Grid.ofRows
private theorem box30343_8_gram23_run0_eq : (box30343_8_gram22_left.bind (run row30343Orientation.signs 32 0x21303297219772b592a4b274729375834253b243534242717251723053203210a29642962193709390629231321060b42193b05132103197219750626052709172514251213093b865a853b731972197b38792a6a9b497b487b4a5b460b4b694ba74b0437251904150414031213074ba64a993b843b864a831972197b38792a6a9b497b487b4a8949184ba74b07454b172512130)) = box30343_8_gram23_run0 := by decide +kernel

private def box30343_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram23_run0.bind (run row30343Orientation.signs 32 0x21303297219772b592a4b274729375834253b243534242717251723053203210a29642962193709390629231321060b42193b05132103197219750626052709172514251213093b865a853b731972197b38792a6))).map Grid.toRows)
private def box30343_8_gram23_run32 : Option (Grid 12) := box30343_8_gram23_run32Rows.map Grid.ofRows
private theorem box30343_8_gram23_run32_eq : (box30343_8_gram23_run0.bind (run row30343Orientation.signs 32 0x21303297219772b592a4b274729375834253b243534242717251723053203210a29642962193709390629231321060b42193b05132103197219750626052709172514251213093b865a853b731972197b38792a6)) = box30343_8_gram23_run32 := by decide +kernel

private def box30343_8_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram23_run32.bind (run row30343Orientation.signs 10 0x21303297219772b592a4b274729375834253b243))).map Grid.toRows)
private def box30343_8_gram23_run64 : Option (Grid 12) := box30343_8_gram23_run64Rows.map Grid.ofRows
private theorem box30343_8_gram23_run64_eq : (box30343_8_gram23_run32.bind (run row30343Orientation.signs 10 0x21303297219772b592a4b274729375834253b243)) = box30343_8_gram23_run64 := by decide +kernel

private theorem box30343_8_gram23_run : box30343_8_gram22_left.bind (run row30343Orientation.signs 74 0x21303297219772b592a4b274729375834253b243534242717251723053203210a29642962193709390629231321060b42193b05132103197219750626052709172514251213093b865a853b731972197b38792a6a9b497b487b4a5b460b4b694ba74b0437251904150414031213074ba64a993b843b864a831972197b38792a6a9b497b487b4a8949184ba74b07454b172512130) = box30343_8_gram23_run64 :=
  run_from_eq row30343Orientation.signs 32 42 0x21303297219772b592a4b274729375834253b243534242717251723053203210a29642962193709390629231321060b42193b05132103197219750626052709172514251213093b865a853b731972197b38792a6a9b497b487b4a5b460b4b694ba74b0437251904150414031213074ba64a993b843b864a831972197b38792a6a9b497b487b4a8949184ba74b07454b172512130 box30343_8_gram23_run0_eq (run_from_eq row30343Orientation.signs 32 10 0x21303297219772b592a4b274729375834253b243534242717251723053203210a29642962193709390629231321060b42193b05132103197219750626052709172514251213093b865a853b731972197b38792a6 box30343_8_gram23_run32_eq (box30343_8_gram23_run64_eq))

def box30343_8_gram23 : Tree 12 := .close 74 0x21303297219772b592a4b274729375834253b243534242717251723053203210a29642962193709390629231321060b42193b05132103197219750626052709172514251213093b865a853b731972197b38792a6a9b497b487b4a5b460b4b694ba74b0437251904150414031213074ba64a993b843b864a831972197b38792a6a9b497b487b4a8949184ba74b07454b172512130
private theorem box30343_8_gram23_checked : box30343_8_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram23_run (by decide +kernel)

private def box30343_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram22_right.bind (run row30343Orientation.signs 28 0x935295323291534192312130321093b853b731b7319721979587b38792a6a9b497b487b495b49184ba74b174917475b174b154b154717251))).map Grid.toRows)
private def box30343_8_gram24_run0 : Option (Grid 12) := box30343_8_gram24_run0Rows.map Grid.ofRows
private theorem box30343_8_gram24_run0_eq : (box30343_8_gram22_right.bind (run row30343Orientation.signs 28 0x935295323291534192312130321093b853b731b7319721979587b38792a6a9b497b487b495b49184ba74b174917475b174b154b154717251)) = box30343_8_gram24_run0 := by decide +kernel

private theorem box30343_8_gram24_run : box30343_8_gram22_right.bind (run row30343Orientation.signs 28 0x935295323291534192312130321093b853b731b7319721979587b38792a6a9b497b487b495b49184ba74b174917475b174b154b154717251) = box30343_8_gram24_run0 :=
  box30343_8_gram24_run0_eq

def box30343_8_gram24 : Tree 12 := .close 28 0x935295323291534192312130321093b853b731b7319721979587b38792a6a9b497b487b495b49184ba74b174917475b174b154b154717251
private theorem box30343_8_gram24_checked : box30343_8_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram24_run (by decide +kernel)

def box30343_8_gram22 : Tree 12 := .split 38 0x74ba3197219792a6a9b497b481b4ba74b1747251b0414031213074ba9184ba7474ba43b8319797b481b49184ba74b174879174baba7474baa9b8439775b481b471b481a4ba74b374b174a174 1 7 (-51604061432688) box30343_8_gram23 box30343_8_gram24
private theorem box30343_8_gram22_checked : box30343_8_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box30343_8_gram22_run box30343_8_gram22_left_eq box30343_8_gram22_right_eq box30343_8_gram23_checked box30343_8_gram24_checked

private def box30343_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram21_right.bind (run row30343Orientation.signs 3 0x54b18794b174))).map Grid.toRows)
private def box30343_8_gram25_run0 : Option (Grid 12) := box30343_8_gram25_run0Rows.map Grid.ofRows
private theorem box30343_8_gram25_run0_eq : (box30343_8_gram21_right.bind (run row30343Orientation.signs 3 0x54b18794b174)) = box30343_8_gram25_run0 := by decide +kernel

private theorem box30343_8_gram25_run : box30343_8_gram21_right.bind (run row30343Orientation.signs 3 0x54b18794b174) = box30343_8_gram25_run0 :=
  box30343_8_gram25_run0_eq

private def box30343_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram25_run0 0 0 1 7 (-50301342788925) false).map Grid.toRows)
private def box30343_8_gram25_left : Option (Grid 12) := box30343_8_gram25_leftRows.map Grid.ofRows
private theorem box30343_8_gram25_left_eq : splitChild? row30343Orientation.signs box30343_8_gram25_run0 0 0 1 7 (-50301342788925) false = box30343_8_gram25_left := by decide +kernel

private def box30343_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram25_run0 0 0 1 7 (-50301342788925) true).map Grid.toRows)
private def box30343_8_gram25_right : Option (Grid 12) := box30343_8_gram25_rightRows.map Grid.ofRows
private theorem box30343_8_gram25_right_eq : splitChild? row30343Orientation.signs box30343_8_gram25_run0 0 0 1 7 (-50301342788925) true = box30343_8_gram25_right := by decide +kernel

private def box30343_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram25_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4))).map Grid.toRows)
private def box30343_8_gram26_run0 : Option (Grid 12) := box30343_8_gram26_run0Rows.map Grid.ofRows
private theorem box30343_8_gram26_run0_eq : (box30343_8_gram25_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4)) = box30343_8_gram26_run0 := by decide +kernel

private theorem box30343_8_gram26_run : box30343_8_gram25_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4) = box30343_8_gram26_run0 :=
  box30343_8_gram26_run0_eq

private def box30343_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram26_run0 0 0 4 7 (-46902970928445) false).map Grid.toRows)
private def box30343_8_gram26_left : Option (Grid 12) := box30343_8_gram26_leftRows.map Grid.ofRows
private theorem box30343_8_gram26_left_eq : splitChild? row30343Orientation.signs box30343_8_gram26_run0 0 0 4 7 (-46902970928445) false = box30343_8_gram26_left := by decide +kernel

private def box30343_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram26_run0 0 0 4 7 (-46902970928445) true).map Grid.toRows)
private def box30343_8_gram26_right : Option (Grid 12) := box30343_8_gram26_rightRows.map Grid.ofRows
private theorem box30343_8_gram26_right_eq : splitChild? row30343Orientation.signs box30343_8_gram26_run0 0 0 4 7 (-46902970928445) true = box30343_8_gram26_right := by decide +kernel

private def box30343_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram26_left.bind (run row30343Orientation.signs 32 0x10a6a0966085a9b4a0b490846174507480547093908370838073b043906250626052b051a0517051b04150414031a9b893b843b876a865a864a861a8b39781973197b387a8b497b487b4a5b485b475b481b461a4ba74b174a17491745471))).map Grid.toRows)
private def box30343_8_gram27_run0 : Option (Grid 12) := box30343_8_gram27_run0Rows.map Grid.ofRows
private theorem box30343_8_gram27_run0_eq : (box30343_8_gram26_left.bind (run row30343Orientation.signs 32 0x10a6a0966085a9b4a0b490846174507480547093908370838073b043906250626052b051a0517051b04150414031a9b893b843b876a865a864a861a8b39781973197b387a8b497b487b4a5b485b475b481b461a4ba74b174a17491745471)) = box30343_8_gram27_run0 := by decide +kernel

private def box30343_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram27_run0.bind (run row30343Orientation.signs 15 0x10a6a0966085a9b4a0b490846174507480547093908370838073b0439062))).map Grid.toRows)
private def box30343_8_gram27_run32 : Option (Grid 12) := box30343_8_gram27_run32Rows.map Grid.ofRows
private theorem box30343_8_gram27_run32_eq : (box30343_8_gram27_run0.bind (run row30343Orientation.signs 15 0x10a6a0966085a9b4a0b490846174507480547093908370838073b0439062)) = box30343_8_gram27_run32 := by decide +kernel

private theorem box30343_8_gram27_run : box30343_8_gram26_left.bind (run row30343Orientation.signs 47 0x10a6a0966085a9b4a0b490846174507480547093908370838073b043906250626052b051a0517051b04150414031a9b893b843b876a865a864a861a8b39781973197b387a8b497b487b4a5b485b475b481b461a4ba74b174a17491745471) = box30343_8_gram27_run32 :=
  run_from_eq row30343Orientation.signs 32 15 0x10a6a0966085a9b4a0b490846174507480547093908370838073b043906250626052b051a0517051b04150414031a9b893b843b876a865a864a861a8b39781973197b387a8b497b487b4a5b485b475b481b461a4ba74b174a17491745471 box30343_8_gram27_run0_eq (box30343_8_gram27_run32_eq)

def box30343_8_gram27 : Tree 12 := .close 47 0x10a6a0966085a9b4a0b490846174507480547093908370838073b043906250626052b051a0517051b04150414031a9b893b843b876a865a864a861a8b39781973197b387a8b497b487b4a5b485b475b481b461a4ba74b174a17491745471
private theorem box30343_8_gram27_checked : box30343_8_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram27_run (by decide +kernel)

private def box30343_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram26_right.bind (run row30343Orientation.signs 17 0x408585b440838073547170515041403143b8b3974397319797b487b475b491745471))).map Grid.toRows)
private def box30343_8_gram28_run0 : Option (Grid 12) := box30343_8_gram28_run0Rows.map Grid.ofRows
private theorem box30343_8_gram28_run0_eq : (box30343_8_gram26_right.bind (run row30343Orientation.signs 17 0x408585b440838073547170515041403143b8b3974397319797b487b475b491745471)) = box30343_8_gram28_run0 := by decide +kernel

private theorem box30343_8_gram28_run : box30343_8_gram26_right.bind (run row30343Orientation.signs 17 0x408585b440838073547170515041403143b8b3974397319797b487b475b491745471) = box30343_8_gram28_run0 :=
  box30343_8_gram28_run0_eq

def box30343_8_gram28 : Tree 12 := .close 17 0x408585b440838073547170515041403143b8b3974397319797b487b475b491745471
private theorem box30343_8_gram28_checked : box30343_8_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram28_run (by decide +kernel)

def box30343_8_gram26 : Tree 12 := .split 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4 4 7 (-46902970928445) box30343_8_gram27 box30343_8_gram28
private theorem box30343_8_gram26_checked : box30343_8_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box30343_8_gram26_run box30343_8_gram26_left_eq box30343_8_gram26_right_eq box30343_8_gram27_checked box30343_8_gram28_checked

private theorem box30343_8_gram29_run : box30343_8_gram25_right.bind (run row30343Orientation.signs 0 0x0) = box30343_8_gram25_right :=
  run_from_zero row30343Orientation.signs 0 box30343_8_gram25_right

private def box30343_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram25_right 0 0 4 7 (-46902970928445) false).map Grid.toRows)
private def box30343_8_gram29_left : Option (Grid 12) := box30343_8_gram29_leftRows.map Grid.ofRows
private theorem box30343_8_gram29_left_eq : splitChild? row30343Orientation.signs box30343_8_gram25_right 0 0 4 7 (-46902970928445) false = box30343_8_gram29_left := by decide +kernel

private def box30343_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram25_right 0 0 4 7 (-46902970928445) true).map Grid.toRows)
private def box30343_8_gram29_right : Option (Grid 12) := box30343_8_gram29_rightRows.map Grid.ofRows
private theorem box30343_8_gram29_right_eq : splitChild? row30343Orientation.signs box30343_8_gram25_right 0 0 4 7 (-46902970928445) true = box30343_8_gram29_right := by decide +kernel

private def box30343_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram29_left.bind (run row30343Orientation.signs 32 0x93213190321021939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b8b3973197b38797b487b475b491b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_8_gram30_run0 : Option (Grid 12) := box30343_8_gram30_run0Rows.map Grid.ofRows
private theorem box30343_8_gram30_run0_eq : (box30343_8_gram29_left.bind (run row30343Orientation.signs 32 0x93213190321021939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b8b3973197b38797b487b475b491b481b481a4ba74b174a174)) = box30343_8_gram30_run0 := by decide +kernel

private def box30343_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram30_run0.bind (run row30343Orientation.signs 12 0x932131903210219390626052603250419231403121303210))).map Grid.toRows)
private def box30343_8_gram30_run32 : Option (Grid 12) := box30343_8_gram30_run32Rows.map Grid.ofRows
private theorem box30343_8_gram30_run32_eq : (box30343_8_gram30_run0.bind (run row30343Orientation.signs 12 0x932131903210219390626052603250419231403121303210)) = box30343_8_gram30_run32 := by decide +kernel

private theorem box30343_8_gram30_run : box30343_8_gram29_left.bind (run row30343Orientation.signs 44 0x93213190321021939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b8b3973197b38797b487b475b491b481b481a4ba74b174a174) = box30343_8_gram30_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0x93213190321021939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b8b3973197b38797b487b475b491b481b481a4ba74b174a174 box30343_8_gram30_run0_eq (box30343_8_gram30_run32_eq)

def box30343_8_gram30 : Tree 12 := .close 44 0x93213190321021939062605260325041923140312130321063b8b6a865a83197219792a6a9b4a5b4a89491849084a97454b17251803140312130a9b893b843b8b3973197b38797b487b475b491b481b481a4ba74b174a174
private theorem box30343_8_gram30_checked : box30343_8_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram30_run (by decide +kernel)

private def box30343_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram29_right.bind (run row30343Orientation.signs 32 0xa086a085a0b460b4b084b0544083807360525471b051705165a8a5b485b475b450b45074b0437043547175b47083807354b1b051b041a0415041403164b943b8b6a8b3973197b387a8b497b487b4ba74b174a174))).map Grid.toRows)
private def box30343_8_gram31_run0 : Option (Grid 12) := box30343_8_gram31_run0Rows.map Grid.ofRows
private theorem box30343_8_gram31_run0_eq : (box30343_8_gram29_right.bind (run row30343Orientation.signs 32 0xa086a085a0b460b4b084b0544083807360525471b051705165a8a5b485b475b450b45074b0437043547175b47083807354b1b051b041a0415041403164b943b8b6a8b3973197b387a8b497b487b4ba74b174a174)) = box30343_8_gram31_run0 := by decide +kernel

private def box30343_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram31_run0.bind (run row30343Orientation.signs 10 0xa086a085a0b460b4b084b0544083807360525471))).map Grid.toRows)
private def box30343_8_gram31_run32 : Option (Grid 12) := box30343_8_gram31_run32Rows.map Grid.ofRows
private theorem box30343_8_gram31_run32_eq : (box30343_8_gram31_run0.bind (run row30343Orientation.signs 10 0xa086a085a0b460b4b084b0544083807360525471)) = box30343_8_gram31_run32 := by decide +kernel

private theorem box30343_8_gram31_run : box30343_8_gram29_right.bind (run row30343Orientation.signs 42 0xa086a085a0b460b4b084b0544083807360525471b051705165a8a5b485b475b450b45074b0437043547175b47083807354b1b051b041a0415041403164b943b8b6a8b3973197b387a8b497b487b4ba74b174a174) = box30343_8_gram31_run32 :=
  run_from_eq row30343Orientation.signs 32 10 0xa086a085a0b460b4b084b0544083807360525471b051705165a8a5b485b475b450b45074b0437043547175b47083807354b1b051b041a0415041403164b943b8b6a8b3973197b387a8b497b487b4ba74b174a174 box30343_8_gram31_run0_eq (box30343_8_gram31_run32_eq)

def box30343_8_gram31 : Tree 12 := .close 42 0xa086a085a0b460b4b084b0544083807360525471b051705165a8a5b485b475b450b45074b0437043547175b47083807354b1b051b041a0415041403164b943b8b6a8b3973197b387a8b497b487b4ba74b174a174
private theorem box30343_8_gram31_checked : box30343_8_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram31_run (by decide +kernel)

def box30343_8_gram29 : Tree 12 := .split 0 0x0 4 7 (-46902970928445) box30343_8_gram30 box30343_8_gram31
private theorem box30343_8_gram29_checked : box30343_8_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram29_run box30343_8_gram29_left_eq box30343_8_gram29_right_eq box30343_8_gram30_checked box30343_8_gram31_checked

def box30343_8_gram25 : Tree 12 := .split 3 0x54b18794b174 1 7 (-50301342788925) box30343_8_gram26 box30343_8_gram29
private theorem box30343_8_gram25_checked : box30343_8_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram25_run box30343_8_gram25_left_eq box30343_8_gram25_right_eq box30343_8_gram26_checked box30343_8_gram29_checked

def box30343_8_gram21 : Tree 12 := .split 0 0x0 4 7 (-71574907458797) box30343_8_gram22 box30343_8_gram25
private theorem box30343_8_gram21_checked : box30343_8_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box30343_8_gram21_run box30343_8_gram21_left_eq box30343_8_gram21_right_eq box30343_8_gram22_checked box30343_8_gram25_checked

private def box30343_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram20_right.bind (run row30343Orientation.signs 14 0x9184908454b1408180312130319791b481b4b17474b181b9b17474b1))).map Grid.toRows)
private def box30343_8_gram32_run0 : Option (Grid 12) := box30343_8_gram32_run0Rows.map Grid.ofRows
private theorem box30343_8_gram32_run0_eq : (box30343_8_gram20_right.bind (run row30343Orientation.signs 14 0x9184908454b1408180312130319791b481b4b17474b181b9b17474b1)) = box30343_8_gram32_run0 := by decide +kernel

private theorem box30343_8_gram32_run : box30343_8_gram20_right.bind (run row30343Orientation.signs 14 0x9184908454b1408180312130319791b481b4b17474b181b9b17474b1) = box30343_8_gram32_run0 :=
  box30343_8_gram32_run0_eq

private def box30343_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram32_run0 0 0 1 7 (6659421349591) false).map Grid.toRows)
private def box30343_8_gram32_left : Option (Grid 12) := box30343_8_gram32_leftRows.map Grid.ofRows
private theorem box30343_8_gram32_left_eq : splitChild? row30343Orientation.signs box30343_8_gram32_run0 0 0 1 7 (6659421349591) false = box30343_8_gram32_left := by decide +kernel

private def box30343_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram32_run0 0 0 1 7 (6659421349591) true).map Grid.toRows)
private def box30343_8_gram32_right : Option (Grid 12) := box30343_8_gram32_rightRows.map Grid.ofRows
private theorem box30343_8_gram32_right_eq : splitChild? row30343Orientation.signs box30343_8_gram32_run0 0 0 1 7 (6659421349591) true = box30343_8_gram32_right := by decide +kernel

private def box30343_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram32_left.bind (run row30343Orientation.signs 2 0x547175b4))).map Grid.toRows)
private def box30343_8_gram33_run0 : Option (Grid 12) := box30343_8_gram33_run0Rows.map Grid.ofRows
private theorem box30343_8_gram33_run0_eq : (box30343_8_gram32_left.bind (run row30343Orientation.signs 2 0x547175b4)) = box30343_8_gram33_run0 := by decide +kernel

private theorem box30343_8_gram33_run : box30343_8_gram32_left.bind (run row30343Orientation.signs 2 0x547175b4) = box30343_8_gram33_run0 :=
  box30343_8_gram33_run0_eq

private def box30343_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram33_run0 0 0 4 7 (-48749900403174) false).map Grid.toRows)
private def box30343_8_gram33_left : Option (Grid 12) := box30343_8_gram33_leftRows.map Grid.ofRows
private theorem box30343_8_gram33_left_eq : splitChild? row30343Orientation.signs box30343_8_gram33_run0 0 0 4 7 (-48749900403174) false = box30343_8_gram33_left := by decide +kernel

private def box30343_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram33_run0 0 0 4 7 (-48749900403174) true).map Grid.toRows)
private def box30343_8_gram33_right : Option (Grid 12) := box30343_8_gram33_rightRows.map Grid.ofRows
private theorem box30343_8_gram33_right_eq : splitChild? row30343Orientation.signs box30343_8_gram33_run0 0 0 4 7 (-48749900403174) true = box30343_8_gram33_right := by decide +kernel

private def box30343_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram33_left.bind (run row30343Orientation.signs 21 0x932121303120321021ba319792a6a296a9b497b4ba74b174a17474b19271725121303210a9b83197ba74))).map Grid.toRows)
private def box30343_8_gram34_run0 : Option (Grid 12) := box30343_8_gram34_run0Rows.map Grid.ofRows
private theorem box30343_8_gram34_run0_eq : (box30343_8_gram33_left.bind (run row30343Orientation.signs 21 0x932121303120321021ba319792a6a296a9b497b4ba74b174a17474b19271725121303210a9b83197ba74)) = box30343_8_gram34_run0 := by decide +kernel

private theorem box30343_8_gram34_run : box30343_8_gram33_left.bind (run row30343Orientation.signs 21 0x932121303120321021ba319792a6a296a9b497b4ba74b174a17474b19271725121303210a9b83197ba74) = box30343_8_gram34_run0 :=
  box30343_8_gram34_run0_eq

def box30343_8_gram34 : Tree 12 := .close 21 0x932121303120321021ba319792a6a296a9b497b4ba74b174a17474b19271725121303210a9b83197ba74
private theorem box30343_8_gram34_checked : box30343_8_gram34.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram34_run (by decide +kernel)

private def box30343_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram33_right.bind (run row30343Orientation.signs 32 0x213032102130321050744071704340712130321072a695b475b49184708354b14251b041a0412130321093b843b876a8b3973197b38797b487b481b48794ba74b174))).map Grid.toRows)
private def box30343_8_gram35_run0 : Option (Grid 12) := box30343_8_gram35_run0Rows.map Grid.ofRows
private theorem box30343_8_gram35_run0_eq : (box30343_8_gram33_right.bind (run row30343Orientation.signs 32 0x213032102130321050744071704340712130321072a695b475b49184708354b14251b041a0412130321093b843b876a8b3973197b38797b487b481b48794ba74b174)) = box30343_8_gram35_run0 := by decide +kernel

private def box30343_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram35_run0.bind (run row30343Orientation.signs 1 0x2130))).map Grid.toRows)
private def box30343_8_gram35_run32 : Option (Grid 12) := box30343_8_gram35_run32Rows.map Grid.ofRows
private theorem box30343_8_gram35_run32_eq : (box30343_8_gram35_run0.bind (run row30343Orientation.signs 1 0x2130)) = box30343_8_gram35_run32 := by decide +kernel

private theorem box30343_8_gram35_run : box30343_8_gram33_right.bind (run row30343Orientation.signs 33 0x213032102130321050744071704340712130321072a695b475b49184708354b14251b041a0412130321093b843b876a8b3973197b38797b487b481b48794ba74b174) = box30343_8_gram35_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x213032102130321050744071704340712130321072a695b475b49184708354b14251b041a0412130321093b843b876a8b3973197b38797b487b481b48794ba74b174 box30343_8_gram35_run0_eq (box30343_8_gram35_run32_eq)

private def box30343_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram35_run32 0 0 1 7 (-7580769685038) false).map Grid.toRows)
private def box30343_8_gram35_left : Option (Grid 12) := box30343_8_gram35_leftRows.map Grid.ofRows
private theorem box30343_8_gram35_left_eq : splitChild? row30343Orientation.signs box30343_8_gram35_run32 0 0 1 7 (-7580769685038) false = box30343_8_gram35_left := by decide +kernel

private def box30343_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_8_gram35_run32 0 0 1 7 (-7580769685038) true).map Grid.toRows)
private def box30343_8_gram35_right : Option (Grid 12) := box30343_8_gram35_rightRows.map Grid.ofRows
private theorem box30343_8_gram35_right_eq : splitChild? row30343Orientation.signs box30343_8_gram35_run32 0 0 1 7 (-7580769685038) true = box30343_8_gram35_right := by decide +kernel

private def box30343_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram35_left.bind (run row30343Orientation.signs 29 0x9062605290715071652060a87093807390526052a0b19271907150717251b051705175b4a0b4b174a17450747093b04390529571547192717251))).map Grid.toRows)
private def box30343_8_gram36_run0 : Option (Grid 12) := box30343_8_gram36_run0Rows.map Grid.ofRows
private theorem box30343_8_gram36_run0_eq : (box30343_8_gram35_left.bind (run row30343Orientation.signs 29 0x9062605290715071652060a87093807390526052a0b19271907150717251b051705175b4a0b4b174a17450747093b04390529571547192717251)) = box30343_8_gram36_run0 := by decide +kernel

private theorem box30343_8_gram36_run : box30343_8_gram35_left.bind (run row30343Orientation.signs 29 0x9062605290715071652060a87093807390526052a0b19271907150717251b051705175b4a0b4b174a17450747093b04390529571547192717251) = box30343_8_gram36_run0 :=
  box30343_8_gram36_run0_eq

def box30343_8_gram36 : Tree 12 := .close 29 0x9062605290715071652060a87093807390526052a0b19271907150717251b051705175b4a0b4b174a17450747093b04390529571547192717251
private theorem box30343_8_gram36_checked : box30343_8_gram36.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box30343_8_gram36_run (by decide +kernel)

private def box30343_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram35_right.bind (run row30343Orientation.signs 31 0x741040b9b098b0948094908470938073905297b1709192714071725193b8b39772b595b475b4b1745074b2547093905297b1957154719271427190717251))).map Grid.toRows)
private def box30343_8_gram37_run0 : Option (Grid 12) := box30343_8_gram37_run0Rows.map Grid.ofRows
private theorem box30343_8_gram37_run0_eq : (box30343_8_gram35_right.bind (run row30343Orientation.signs 31 0x741040b9b098b0948094908470938073905297b1709192714071725193b8b39772b595b475b4b1745074b2547093905297b1957154719271427190717251)) = box30343_8_gram37_run0 := by decide +kernel

private theorem box30343_8_gram37_run : box30343_8_gram35_right.bind (run row30343Orientation.signs 31 0x741040b9b098b0948094908470938073905297b1709192714071725193b8b39772b595b475b4b1745074b2547093905297b1957154719271427190717251) = box30343_8_gram37_run0 :=
  box30343_8_gram37_run0_eq

def box30343_8_gram37 : Tree 12 := .close 31 0x741040b9b098b0948094908470938073905297b1709192714071725193b8b39772b595b475b4b1745074b2547093905297b1957154719271427190717251
private theorem box30343_8_gram37_checked : box30343_8_gram37.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram37_run (by decide +kernel)

def box30343_8_gram35 : Tree 12 := .split 33 0x213032102130321050744071704340712130321072a695b475b49184708354b14251b041a0412130321093b843b876a8b3973197b38797b487b481b48794ba74b174 1 7 (-7580769685038) box30343_8_gram36 box30343_8_gram37
private theorem box30343_8_gram35_checked : box30343_8_gram35.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram35_run box30343_8_gram35_left_eq box30343_8_gram35_right_eq box30343_8_gram36_checked box30343_8_gram37_checked

def box30343_8_gram33 : Tree 12 := .split 2 0x547175b4 4 7 (-48749900403174) box30343_8_gram34 box30343_8_gram35
private theorem box30343_8_gram33_checked : box30343_8_gram33.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box30343_8_gram33_run box30343_8_gram33_left_eq box30343_8_gram33_right_eq box30343_8_gram34_checked box30343_8_gram35_checked

private def box30343_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram32_right.bind (run row30343Orientation.signs 32 0x10977093906297b19271725190312130321093b860a8b397b38772b5a8b497b487b475b4a0b491847083b04397b175b174b1a0b1b0814081ba715471b251b051a04180312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471))).map Grid.toRows)
private def box30343_8_gram38_run0 : Option (Grid 12) := box30343_8_gram38_run0Rows.map Grid.ofRows
private theorem box30343_8_gram38_run0_eq : (box30343_8_gram32_right.bind (run row30343Orientation.signs 32 0x10977093906297b19271725190312130321093b860a8b397b38772b5a8b497b487b475b4a0b491847083b04397b175b174b1a0b1b0814081ba715471b251b051a04180312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471)) = box30343_8_gram38_run0 := by decide +kernel

private def box30343_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_8_gram38_run0.bind (run row30343Orientation.signs 22 0x10977093906297b19271725190312130321093b860a8b397b38772b5a8b497b487b475b4a0b491847083b043))).map Grid.toRows)
private def box30343_8_gram38_run32 : Option (Grid 12) := box30343_8_gram38_run32Rows.map Grid.ofRows
private theorem box30343_8_gram38_run32_eq : (box30343_8_gram38_run0.bind (run row30343Orientation.signs 22 0x10977093906297b19271725190312130321093b860a8b397b38772b5a8b497b487b475b4a0b491847083b043)) = box30343_8_gram38_run32 := by decide +kernel

private theorem box30343_8_gram38_run : box30343_8_gram32_right.bind (run row30343Orientation.signs 54 0x10977093906297b19271725190312130321093b860a8b397b38772b5a8b497b487b475b4a0b491847083b04397b175b174b1a0b1b0814081ba715471b251b051a04180312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471) = box30343_8_gram38_run32 :=
  run_from_eq row30343Orientation.signs 32 22 0x10977093906297b19271725190312130321093b860a8b397b38772b5a8b497b487b475b4a0b491847083b04397b175b174b1a0b1b0814081ba715471b251b051a04180312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471 box30343_8_gram38_run0_eq (box30343_8_gram38_run32_eq)

def box30343_8_gram38 : Tree 12 := .close 54 0x10977093906297b19271725190312130321093b860a8b397b38772b5a8b497b487b475b4a0b491847083b04397b175b174b1a0b1b0814081ba715471b251b051a04180312130321043b8b3973197b38797b487b475b4a1b481b48794ba74b174a174917497b174b1ba715471
private theorem box30343_8_gram38_checked : box30343_8_gram38.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box30343_8_gram38_run (by decide +kernel)

def box30343_8_gram32 : Tree 12 := .split 14 0x9184908454b1408180312130319791b481b4b17474b181b9b17474b1 1 7 (6659421349591) box30343_8_gram33 box30343_8_gram38
private theorem box30343_8_gram32_checked : box30343_8_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram32_run box30343_8_gram32_left_eq box30343_8_gram32_right_eq box30343_8_gram33_checked box30343_8_gram38_checked

def box30343_8_gram20 : Tree 12 := .split 0 0x0 1 7 (-21820960719667) box30343_8_gram21 box30343_8_gram32
theorem box30343_8_gram20_checked : box30343_8_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_8_gram20_run box30343_8_gram20_left_eq box30343_8_gram20_right_eq box30343_8_gram21_checked box30343_8_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
