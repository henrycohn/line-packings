module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box05.Bounds

/-! # Gram checks for row 30343 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_5_gram16_run : box30343_5_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_5_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_5_gram0_right

private def box30343_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram0_right 0 0 1 7 (-13169997664301) false).map Grid.toRows)
private def box30343_5_gram16_left : Option (Grid 12) := box30343_5_gram16_leftRows.map Grid.ofRows
private theorem box30343_5_gram16_left_eq : splitChild? row30343Orientation.signs box30343_5_gram0_right 0 0 1 7 (-13169997664301) false = box30343_5_gram16_left := by decide +kernel

private def box30343_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram0_right 0 0 1 7 (-13169997664301) true).map Grid.toRows)
private def box30343_5_gram16_right : Option (Grid 12) := box30343_5_gram16_rightRows.map Grid.ofRows
private theorem box30343_5_gram16_right_eq : splitChild? row30343Orientation.signs box30343_5_gram0_right 0 0 1 7 (-13169997664301) true = box30343_5_gram16_right := by decide +kernel

private theorem box30343_5_gram17_run : box30343_5_gram16_left.bind (run row30343Orientation.signs 0 0x0) = box30343_5_gram16_left :=
  run_from_zero row30343Orientation.signs 0 box30343_5_gram16_left

private def box30343_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram16_left 0 0 4 7 (-70656887134918) false).map Grid.toRows)
private def box30343_5_gram17_left : Option (Grid 12) := box30343_5_gram17_leftRows.map Grid.ofRows
private theorem box30343_5_gram17_left_eq : splitChild? row30343Orientation.signs box30343_5_gram16_left 0 0 4 7 (-70656887134918) false = box30343_5_gram17_left := by decide +kernel

private def box30343_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram16_left 0 0 4 7 (-70656887134918) true).map Grid.toRows)
private def box30343_5_gram17_right : Option (Grid 12) := box30343_5_gram17_rightRows.map Grid.ofRows
private theorem box30343_5_gram17_right_eq : splitChild? row30343Orientation.signs box30343_5_gram16_left 0 0 4 7 (-70656887134918) true = box30343_5_gram17_right := by decide +kernel

private def box30343_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram17_left.bind (run row30343Orientation.signs 32 0xb17474ba61a963b8b6a864a831972197b38792a6a296a9b497b487b481b4a89491846184ba74b174a1747251213074ba64a93197a9b497b481b4ba74879174ba9184ba74b174a97174ba75b481b481a461a4ba74b174a174))).map Grid.toRows)
private def box30343_5_gram18_run0 : Option (Grid 12) := box30343_5_gram18_run0Rows.map Grid.ofRows
private theorem box30343_5_gram18_run0_eq : (box30343_5_gram17_left.bind (run row30343Orientation.signs 32 0xb17474ba61a963b8b6a864a831972197b38792a6a296a9b497b487b481b4a89491846184ba74b174a1747251213074ba64a93197a9b497b481b4ba74879174ba9184ba74b174a97174ba75b481b481a461a4ba74b174a174)) = box30343_5_gram18_run0 := by decide +kernel

private def box30343_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram18_run0.bind (run row30343Orientation.signs 12 0xb17474ba61a963b8b6a864a831972197b38792a6a296a9b4))).map Grid.toRows)
private def box30343_5_gram18_run32 : Option (Grid 12) := box30343_5_gram18_run32Rows.map Grid.ofRows
private theorem box30343_5_gram18_run32_eq : (box30343_5_gram18_run0.bind (run row30343Orientation.signs 12 0xb17474ba61a963b8b6a864a831972197b38792a6a296a9b4)) = box30343_5_gram18_run32 := by decide +kernel

private theorem box30343_5_gram18_run : box30343_5_gram17_left.bind (run row30343Orientation.signs 44 0xb17474ba61a963b8b6a864a831972197b38792a6a296a9b497b487b481b4a89491846184ba74b174a1747251213074ba64a93197a9b497b481b4ba74879174ba9184ba74b174a97174ba75b481b481a461a4ba74b174a174) = box30343_5_gram18_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0xb17474ba61a963b8b6a864a831972197b38792a6a296a9b497b487b481b4a89491846184ba74b174a1747251213074ba64a93197a9b497b481b4ba74879174ba9184ba74b174a97174ba75b481b481a461a4ba74b174a174 box30343_5_gram18_run0_eq (box30343_5_gram18_run32_eq)

private def box30343_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram18_run32 0 0 1 7 (-43599585075978) false).map Grid.toRows)
private def box30343_5_gram18_left : Option (Grid 12) := box30343_5_gram18_leftRows.map Grid.ofRows
private theorem box30343_5_gram18_left_eq : splitChild? row30343Orientation.signs box30343_5_gram18_run32 0 0 1 7 (-43599585075978) false = box30343_5_gram18_left := by decide +kernel

private def box30343_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram18_run32 0 0 1 7 (-43599585075978) true).map Grid.toRows)
private def box30343_5_gram18_right : Option (Grid 12) := box30343_5_gram18_rightRows.map Grid.ofRows
private theorem box30343_5_gram18_right_eq : splitChild? row30343Orientation.signs box30343_5_gram18_run32 0 0 1 7 (-43599585075978) true = box30343_5_gram18_right := by decide +kernel

private def box30343_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram18_left.bind (run row30343Orientation.signs 32 0x109770939062605260326391504192314031213061203210319760b4b6942193b0436052b0419041504140312130321064a993b843b865a831972197b38792a6a9b497b487b4a5b4a8949184ba74b07454b172512130))).map Grid.toRows)
private def box30343_5_gram19_run0 : Option (Grid 12) := box30343_5_gram19_run0Rows.map Grid.ofRows
private theorem box30343_5_gram19_run0_eq : (box30343_5_gram18_left.bind (run row30343Orientation.signs 32 0x109770939062605260326391504192314031213061203210319760b4b6942193b0436052b0419041504140312130321064a993b843b865a831972197b38792a6a9b497b487b4a5b4a8949184ba74b07454b172512130)) = box30343_5_gram19_run0 := by decide +kernel

private def box30343_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram19_run0.bind (run row30343Orientation.signs 11 0x10977093906260526032639150419231403121306120))).map Grid.toRows)
private def box30343_5_gram19_run32 : Option (Grid 12) := box30343_5_gram19_run32Rows.map Grid.ofRows
private theorem box30343_5_gram19_run32_eq : (box30343_5_gram19_run0.bind (run row30343Orientation.signs 11 0x10977093906260526032639150419231403121306120)) = box30343_5_gram19_run32 := by decide +kernel

private theorem box30343_5_gram19_run : box30343_5_gram18_left.bind (run row30343Orientation.signs 43 0x109770939062605260326391504192314031213061203210319760b4b6942193b0436052b0419041504140312130321064a993b843b865a831972197b38792a6a9b497b487b4a5b4a8949184ba74b07454b172512130) = box30343_5_gram19_run32 :=
  run_from_eq row30343Orientation.signs 32 11 0x109770939062605260326391504192314031213061203210319760b4b6942193b0436052b0419041504140312130321064a993b843b865a831972197b38792a6a9b497b487b4a5b4a8949184ba74b07454b172512130 box30343_5_gram19_run0_eq (box30343_5_gram19_run32_eq)

def box30343_5_gram19 : Tree 12 := .close 43 0x109770939062605260326391504192314031213061203210319760b4b6942193b0436052b0419041504140312130321064a993b843b865a831972197b38792a6a9b497b487b4a5b4a8949184ba74b07454b172512130
private theorem box30343_5_gram19_checked : box30343_5_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram19_run (by decide +kernel)

private def box30343_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram18_right.bind (run row30343Orientation.signs 23 0x9352953232915341923121305320321093b843b831972197b38792a6a9b497b487b495b4ba7474b154b154717251))).map Grid.toRows)
private def box30343_5_gram20_run0 : Option (Grid 12) := box30343_5_gram20_run0Rows.map Grid.ofRows
private theorem box30343_5_gram20_run0_eq : (box30343_5_gram18_right.bind (run row30343Orientation.signs 23 0x9352953232915341923121305320321093b843b831972197b38792a6a9b497b487b495b4ba7474b154b154717251)) = box30343_5_gram20_run0 := by decide +kernel

private theorem box30343_5_gram20_run : box30343_5_gram18_right.bind (run row30343Orientation.signs 23 0x9352953232915341923121305320321093b843b831972197b38792a6a9b497b487b495b4ba7474b154b154717251) = box30343_5_gram20_run0 :=
  box30343_5_gram20_run0_eq

def box30343_5_gram20 : Tree 12 := .close 23 0x9352953232915341923121305320321093b843b831972197b38792a6a9b497b487b495b4ba7474b154b154717251
private theorem box30343_5_gram20_checked : box30343_5_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box30343_5_gram20_run (by decide +kernel)

def box30343_5_gram18 : Tree 12 := .split 44 0xb17474ba61a963b8b6a864a831972197b38792a6a296a9b497b487b481b4a89491846184ba74b174a1747251213074ba64a93197a9b497b481b4ba74879174ba9184ba74b174a97174ba75b481b481a461a4ba74b174a174 1 7 (-43599585075978) box30343_5_gram19 box30343_5_gram20
private theorem box30343_5_gram18_checked : box30343_5_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box30343_5_gram18_run box30343_5_gram18_left_eq box30343_5_gram18_right_eq box30343_5_gram19_checked box30343_5_gram20_checked

private def box30343_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram17_right.bind (run row30343Orientation.signs 1 0x8794))).map Grid.toRows)
private def box30343_5_gram21_run0 : Option (Grid 12) := box30343_5_gram21_run0Rows.map Grid.ofRows
private theorem box30343_5_gram21_run0_eq : (box30343_5_gram17_right.bind (run row30343Orientation.signs 1 0x8794)) = box30343_5_gram21_run0 := by decide +kernel

private theorem box30343_5_gram21_run : box30343_5_gram17_right.bind (run row30343Orientation.signs 1 0x8794) = box30343_5_gram21_run0 :=
  box30343_5_gram21_run0_eq

private def box30343_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram21_run0 0 0 1 7 (-43599585075978) false).map Grid.toRows)
private def box30343_5_gram21_left : Option (Grid 12) := box30343_5_gram21_leftRows.map Grid.ofRows
private theorem box30343_5_gram21_left_eq : splitChild? row30343Orientation.signs box30343_5_gram21_run0 0 0 1 7 (-43599585075978) false = box30343_5_gram21_left := by decide +kernel

private def box30343_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram21_run0 0 0 1 7 (-43599585075978) true).map Grid.toRows)
private def box30343_5_gram21_right : Option (Grid 12) := box30343_5_gram21_rightRows.map Grid.ofRows
private theorem box30343_5_gram21_right_eq : splitChild? row30343Orientation.signs box30343_5_gram21_run0 0 0 1 7 (-43599585075978) true = box30343_5_gram21_right := by decide +kernel

private def box30343_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram21_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4))).map Grid.toRows)
private def box30343_5_gram22_run0 : Option (Grid 12) := box30343_5_gram22_run0Rows.map Grid.ofRows
private theorem box30343_5_gram22_run0_eq : (box30343_5_gram21_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4)) = box30343_5_gram22_run0 := by decide +kernel

private theorem box30343_5_gram22_run : box30343_5_gram21_left.bind (run row30343Orientation.signs 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4) = box30343_5_gram22_run0 :=
  box30343_5_gram22_run0_eq

private def box30343_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram22_run0 0 0 4 7 (-44820220686302) false).map Grid.toRows)
private def box30343_5_gram22_left : Option (Grid 12) := box30343_5_gram22_leftRows.map Grid.ofRows
private theorem box30343_5_gram22_left_eq : splitChild? row30343Orientation.signs box30343_5_gram22_run0 0 0 4 7 (-44820220686302) false = box30343_5_gram22_left := by decide +kernel

private def box30343_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram22_run0 0 0 4 7 (-44820220686302) true).map Grid.toRows)
private def box30343_5_gram22_right : Option (Grid 12) := box30343_5_gram22_rightRows.map Grid.ofRows
private theorem box30343_5_gram22_right_eq : splitChild? row30343Orientation.signs box30343_5_gram22_run0 0 0 4 7 (-44820220686302) true = box30343_5_gram22_right := by decide +kernel

private def box30343_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram22_left.bind (run row30343Orientation.signs 27 0xb084b054805440838073b04350626052b0517051b0415041403143b865a8b3973197b387a8b497b487b4a5b485b4ba74b17491745471))).map Grid.toRows)
private def box30343_5_gram23_run0 : Option (Grid 12) := box30343_5_gram23_run0Rows.map Grid.ofRows
private theorem box30343_5_gram23_run0_eq : (box30343_5_gram22_left.bind (run row30343Orientation.signs 27 0xb084b054805440838073b04350626052b0517051b0415041403143b865a8b3973197b387a8b497b487b4a5b485b4ba74b17491745471)) = box30343_5_gram23_run0 := by decide +kernel

private theorem box30343_5_gram23_run : box30343_5_gram22_left.bind (run row30343Orientation.signs 27 0xb084b054805440838073b04350626052b0517051b0415041403143b865a8b3973197b387a8b497b487b4a5b485b4ba74b17491745471) = box30343_5_gram23_run0 :=
  box30343_5_gram23_run0_eq

def box30343_5_gram23 : Tree 12 := .close 27 0xb084b054805440838073b04350626052b0517051b0415041403143b865a8b3973197b387a8b497b487b4a5b485b4ba74b17491745471
private theorem box30343_5_gram23_checked : box30343_5_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram23_run (by decide +kernel)

private def box30343_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram22_right.bind (run row30343Orientation.signs 17 0x8054408380735471705170415041403143b8b3973197b38797b487b485b475b45471))).map Grid.toRows)
private def box30343_5_gram24_run0 : Option (Grid 12) := box30343_5_gram24_run0Rows.map Grid.ofRows
private theorem box30343_5_gram24_run0_eq : (box30343_5_gram22_right.bind (run row30343Orientation.signs 17 0x8054408380735471705170415041403143b8b3973197b38797b487b485b475b45471)) = box30343_5_gram24_run0 := by decide +kernel

private theorem box30343_5_gram24_run : box30343_5_gram22_right.bind (run row30343Orientation.signs 17 0x8054408380735471705170415041403143b8b3973197b38797b487b485b475b45471) = box30343_5_gram24_run0 :=
  box30343_5_gram24_run0_eq

def box30343_5_gram24 : Tree 12 := .close 17 0x8054408380735471705170415041403143b8b3973197b38797b487b485b475b45471
private theorem box30343_5_gram24_checked : box30343_5_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box30343_5_gram24_run (by decide +kernel)

def box30343_5_gram22 : Tree 12 := .split 15 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4 4 7 (-44820220686302) box30343_5_gram23 box30343_5_gram24
private theorem box30343_5_gram22_checked : box30343_5_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box30343_5_gram22_run box30343_5_gram22_left_eq box30343_5_gram22_right_eq box30343_5_gram23_checked box30343_5_gram24_checked

private def box30343_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram21_right.bind (run row30343Orientation.signs 3 0x75b454b1b174))).map Grid.toRows)
private def box30343_5_gram25_run0 : Option (Grid 12) := box30343_5_gram25_run0Rows.map Grid.ofRows
private theorem box30343_5_gram25_run0_eq : (box30343_5_gram21_right.bind (run row30343Orientation.signs 3 0x75b454b1b174)) = box30343_5_gram25_run0 := by decide +kernel

private theorem box30343_5_gram25_run : box30343_5_gram21_right.bind (run row30343Orientation.signs 3 0x75b454b1b174) = box30343_5_gram25_run0 :=
  box30343_5_gram25_run0_eq

private def box30343_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram25_run0 0 0 4 7 (-44820220686302) false).map Grid.toRows)
private def box30343_5_gram25_left : Option (Grid 12) := box30343_5_gram25_leftRows.map Grid.ofRows
private theorem box30343_5_gram25_left_eq : splitChild? row30343Orientation.signs box30343_5_gram25_run0 0 0 4 7 (-44820220686302) false = box30343_5_gram25_left := by decide +kernel

private def box30343_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram25_run0 0 0 4 7 (-44820220686302) true).map Grid.toRows)
private def box30343_5_gram25_right : Option (Grid 12) := box30343_5_gram25_rightRows.map Grid.ofRows
private theorem box30343_5_gram25_right_eq : splitChild? row30343Orientation.signs box30343_5_gram25_run0 0 0 4 7 (-44820220686302) true = box30343_5_gram25_right := by decide +kernel

private def box30343_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram25_left.bind (run row30343Orientation.signs 32 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b491b481b481a4ba74b174a174))).map Grid.toRows)
private def box30343_5_gram26_run0 : Option (Grid 12) := box30343_5_gram26_run0Rows.map Grid.ofRows
private theorem box30343_5_gram26_run0_eq : (box30343_5_gram25_left.bind (run row30343Orientation.signs 32 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b491b481b481a4ba74b174a174)) = box30343_5_gram26_run0 := by decide +kernel

private def box30343_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram26_run0.bind (run row30343Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30343_5_gram26_run32 : Option (Grid 12) := box30343_5_gram26_run32Rows.map Grid.ofRows
private theorem box30343_5_gram26_run32_eq : (box30343_5_gram26_run0.bind (run row30343Orientation.signs 1 0x7032)) = box30343_5_gram26_run32 := by decide +kernel

private theorem box30343_5_gram26_run : box30343_5_gram25_left.bind (run row30343Orientation.signs 33 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b491b481b481a4ba74b174a174) = box30343_5_gram26_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b491b481b481a4ba74b174a174 box30343_5_gram26_run0_eq (box30343_5_gram26_run32_eq)

def box30343_5_gram26 : Tree 12 := .close 33 0x703272a1a29172913291725192312130321021a9319792a6a296a9b491847083a971927172512130321093b83197b38797b487b475b491b481b481a4ba74b174a174
private theorem box30343_5_gram26_checked : box30343_5_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram26_run (by decide +kernel)

private def box30343_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram25_right.bind (run row30343Orientation.signs 32 0x10b5b17575b450b4b084b0547583408380737043547170515310319775b450b49174507470838073b04375b15471b051b0415041403193b843b853b7b3973197b38797b487b475b4b17491745471))).map Grid.toRows)
private def box30343_5_gram27_run0 : Option (Grid 12) := box30343_5_gram27_run0Rows.map Grid.ofRows
private theorem box30343_5_gram27_run0_eq : (box30343_5_gram25_right.bind (run row30343Orientation.signs 32 0x10b5b17575b450b4b084b0547583408380737043547170515310319775b450b49174507470838073b04375b15471b051b0415041403193b843b853b7b3973197b38797b487b475b4b17491745471)) = box30343_5_gram27_run0 := by decide +kernel

private def box30343_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram27_run0.bind (run row30343Orientation.signs 7 0x10b5b17575b450b4b084b0547583))).map Grid.toRows)
private def box30343_5_gram27_run32 : Option (Grid 12) := box30343_5_gram27_run32Rows.map Grid.ofRows
private theorem box30343_5_gram27_run32_eq : (box30343_5_gram27_run0.bind (run row30343Orientation.signs 7 0x10b5b17575b450b4b084b0547583)) = box30343_5_gram27_run32 := by decide +kernel

private theorem box30343_5_gram27_run : box30343_5_gram25_right.bind (run row30343Orientation.signs 39 0x10b5b17575b450b4b084b0547583408380737043547170515310319775b450b49174507470838073b04375b15471b051b0415041403193b843b853b7b3973197b38797b487b475b4b17491745471) = box30343_5_gram27_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0x10b5b17575b450b4b084b0547583408380737043547170515310319775b450b49174507470838073b04375b15471b051b0415041403193b843b853b7b3973197b38797b487b475b4b17491745471 box30343_5_gram27_run0_eq (box30343_5_gram27_run32_eq)

def box30343_5_gram27 : Tree 12 := .close 39 0x10b5b17575b450b4b084b0547583408380737043547170515310319775b450b49174507470838073b04375b15471b051b0415041403193b843b853b7b3973197b38797b487b475b4b17491745471
private theorem box30343_5_gram27_checked : box30343_5_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box30343_5_gram27_run (by decide +kernel)

def box30343_5_gram25 : Tree 12 := .split 3 0x75b454b1b174 4 7 (-44820220686302) box30343_5_gram26 box30343_5_gram27
private theorem box30343_5_gram25_checked : box30343_5_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box30343_5_gram25_run box30343_5_gram25_left_eq box30343_5_gram25_right_eq box30343_5_gram26_checked box30343_5_gram27_checked

def box30343_5_gram21 : Tree 12 := .split 1 0x8794 1 7 (-43599585075978) box30343_5_gram22 box30343_5_gram25
private theorem box30343_5_gram21_checked : box30343_5_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box30343_5_gram21_run box30343_5_gram21_left_eq box30343_5_gram21_right_eq box30343_5_gram22_checked box30343_5_gram25_checked

def box30343_5_gram17 : Tree 12 := .split 0 0x0 4 7 (-70656887134918) box30343_5_gram18 box30343_5_gram21
private theorem box30343_5_gram17_checked : box30343_5_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box30343_5_gram17_run box30343_5_gram17_left_eq box30343_5_gram17_right_eq box30343_5_gram18_checked box30343_5_gram21_checked

private def box30343_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram16_right.bind (run row30343Orientation.signs 26 0x21303210213032102130321050212130321031979184908474b154b1408180312130321081b4b17474b1213081b93197b17474b1))).map Grid.toRows)
private def box30343_5_gram28_run0 : Option (Grid 12) := box30343_5_gram28_run0Rows.map Grid.ofRows
private theorem box30343_5_gram28_run0_eq : (box30343_5_gram16_right.bind (run row30343Orientation.signs 26 0x21303210213032102130321050212130321031979184908474b154b1408180312130321081b4b17474b1213081b93197b17474b1)) = box30343_5_gram28_run0 := by decide +kernel

private theorem box30343_5_gram28_run : box30343_5_gram16_right.bind (run row30343Orientation.signs 26 0x21303210213032102130321050212130321031979184908474b154b1408180312130321081b4b17474b1213081b93197b17474b1) = box30343_5_gram28_run0 :=
  box30343_5_gram28_run0_eq

private def box30343_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram28_run0 0 0 4 7 (-47874124963824) false).map Grid.toRows)
private def box30343_5_gram28_left : Option (Grid 12) := box30343_5_gram28_leftRows.map Grid.ofRows
private theorem box30343_5_gram28_left_eq : splitChild? row30343Orientation.signs box30343_5_gram28_run0 0 0 4 7 (-47874124963824) false = box30343_5_gram28_left := by decide +kernel

private def box30343_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram28_run0 0 0 4 7 (-47874124963824) true).map Grid.toRows)
private def box30343_5_gram28_right : Option (Grid 12) := box30343_5_gram28_rightRows.map Grid.ofRows
private theorem box30343_5_gram28_right_eq : splitChild? row30343Orientation.signs box30343_5_gram28_run0 0 0 4 7 (-47874124963824) true = box30343_5_gram28_right := by decide +kernel

private def box30343_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram28_left.bind (run row30343Orientation.signs 32 0x90a6a086a9b4a0b460b4b0436052a0b140b1b091b051a04190318031a9b864b893b843b8b6a865a864a8b3973197b387a8b497b487b4a5b491b471b48794ba74b174a174))).map Grid.toRows)
private def box30343_5_gram29_run0 : Option (Grid 12) := box30343_5_gram29_run0Rows.map Grid.ofRows
private theorem box30343_5_gram29_run0_eq : (box30343_5_gram28_left.bind (run row30343Orientation.signs 32 0x90a6a086a9b4a0b460b4b0436052a0b140b1b091b051a04190318031a9b864b893b843b8b6a865a864a8b3973197b387a8b497b487b4a5b491b471b48794ba74b174a174)) = box30343_5_gram29_run0 := by decide +kernel

private def box30343_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram29_run0.bind (run row30343Orientation.signs 2 0x90a6a086))).map Grid.toRows)
private def box30343_5_gram29_run32 : Option (Grid 12) := box30343_5_gram29_run32Rows.map Grid.ofRows
private theorem box30343_5_gram29_run32_eq : (box30343_5_gram29_run0.bind (run row30343Orientation.signs 2 0x90a6a086)) = box30343_5_gram29_run32 := by decide +kernel

private theorem box30343_5_gram29_run : box30343_5_gram28_left.bind (run row30343Orientation.signs 34 0x90a6a086a9b4a0b460b4b0436052a0b140b1b091b051a04190318031a9b864b893b843b8b6a865a864a8b3973197b387a8b497b487b4a5b491b471b48794ba74b174a174) = box30343_5_gram29_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0x90a6a086a9b4a0b460b4b0436052a0b140b1b091b051a04190318031a9b864b893b843b8b6a865a864a8b3973197b387a8b497b487b4a5b491b471b48794ba74b174a174 box30343_5_gram29_run0_eq (box30343_5_gram29_run32_eq)

def box30343_5_gram29 : Tree 12 := .close 34 0x90a6a086a9b4a0b460b4b0436052a0b140b1b091b051a04190318031a9b864b893b843b8b6a865a864a8b3973197b387a8b497b487b4a5b491b471b48794ba74b174a174
private theorem box30343_5_gram29_checked : box30343_5_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram29_run (by decide +kernel)

private def box30343_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram28_right.bind (run row30343Orientation.signs 29 0x75b4547175b454717193704340314397319772a6708354b1b091b051a041903193b843b8b6a876a8b397b38797b487b475b4a1b48794ba74b174))).map Grid.toRows)
private def box30343_5_gram30_run0 : Option (Grid 12) := box30343_5_gram30_run0Rows.map Grid.ofRows
private theorem box30343_5_gram30_run0_eq : (box30343_5_gram28_right.bind (run row30343Orientation.signs 29 0x75b4547175b454717193704340314397319772a6708354b1b091b051a041903193b843b8b6a876a8b397b38797b487b475b4a1b48794ba74b174)) = box30343_5_gram30_run0 := by decide +kernel

private theorem box30343_5_gram30_run : box30343_5_gram28_right.bind (run row30343Orientation.signs 29 0x75b4547175b454717193704340314397319772a6708354b1b091b051a041903193b843b8b6a876a8b397b38797b487b475b4a1b48794ba74b174) = box30343_5_gram30_run0 :=
  box30343_5_gram30_run0_eq

private def box30343_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram30_run0 0 0 1 7 (11435391670730) false).map Grid.toRows)
private def box30343_5_gram30_left : Option (Grid 12) := box30343_5_gram30_leftRows.map Grid.ofRows
private theorem box30343_5_gram30_left_eq : splitChild? row30343Orientation.signs box30343_5_gram30_run0 0 0 1 7 (11435391670730) false = box30343_5_gram30_left := by decide +kernel

private def box30343_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_5_gram30_run0 0 0 1 7 (11435391670730) true).map Grid.toRows)
private def box30343_5_gram30_right : Option (Grid 12) := box30343_5_gram30_rightRows.map Grid.ofRows
private theorem box30343_5_gram30_right_eq : splitChild? row30343Orientation.signs box30343_5_gram30_run0 0 0 1 7 (11435391670730) true = box30343_5_gram30_right := by decide +kernel

private def box30343_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram30_left.bind (run row30343Orientation.signs 32 0x431040b990b4b094b074907470939062605250714071652060a8a0b460b470938073b04390526052709192715071407172517051319795b475b4918450747093905254b1a0b19571547192717251b05195b475b481b450b4b1745074b04354714071))).map Grid.toRows)
private def box30343_5_gram31_run0 : Option (Grid 12) := box30343_5_gram31_run0Rows.map Grid.ofRows
private theorem box30343_5_gram31_run0_eq : (box30343_5_gram30_left.bind (run row30343Orientation.signs 32 0x431040b990b4b094b074907470939062605250714071652060a8a0b460b470938073b04390526052709192715071407172517051319795b475b4918450747093905254b1a0b19571547192717251b05195b475b481b450b4b1745074b04354714071)) = box30343_5_gram31_run0 := by decide +kernel

private def box30343_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram31_run0.bind (run row30343Orientation.signs 17 0x431040b990b4b094b074907470939062605250714071652060a8a0b460b470938073))).map Grid.toRows)
private def box30343_5_gram31_run32 : Option (Grid 12) := box30343_5_gram31_run32Rows.map Grid.ofRows
private theorem box30343_5_gram31_run32_eq : (box30343_5_gram31_run0.bind (run row30343Orientation.signs 17 0x431040b990b4b094b074907470939062605250714071652060a8a0b460b470938073)) = box30343_5_gram31_run32 := by decide +kernel

private theorem box30343_5_gram31_run : box30343_5_gram30_left.bind (run row30343Orientation.signs 49 0x431040b990b4b094b074907470939062605250714071652060a8a0b460b470938073b04390526052709192715071407172517051319795b475b4918450747093905254b1a0b19571547192717251b05195b475b481b450b4b1745074b04354714071) = box30343_5_gram31_run32 :=
  run_from_eq row30343Orientation.signs 32 17 0x431040b990b4b094b074907470939062605250714071652060a8a0b460b470938073b04390526052709192715071407172517051319795b475b4918450747093905254b1a0b19571547192717251b05195b475b481b450b4b1745074b04354714071 box30343_5_gram31_run0_eq (box30343_5_gram31_run32_eq)

def box30343_5_gram31 : Tree 12 := .close 49 0x431040b990b4b094b074907470939062605250714071652060a8a0b460b470938073b04390526052709192715071407172517051319795b475b4918450747093905254b1a0b19571547192717251b05195b475b481b450b4b1745074b04354714071
private theorem box30343_5_gram31_checked : box30343_5_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box30343_5_gram31_run (by decide +kernel)

private def box30343_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram30_right.bind (run row30343Orientation.signs 32 0x9062605290715071704192312130321021a960a8319792a6a296a9b4a8b475b4a0b460b4918450747093905297b154b1a0b1ba7192717251b051a941803195b475b4a1b481b450b49574b174a17491745074b043ba7154714071))).map Grid.toRows)
private def box30343_5_gram32_run0 : Option (Grid 12) := box30343_5_gram32_run0Rows.map Grid.ofRows
private theorem box30343_5_gram32_run0_eq : (box30343_5_gram30_right.bind (run row30343Orientation.signs 32 0x9062605290715071704192312130321021a960a8319792a6a296a9b4a8b475b4a0b460b4918450747093905297b154b1a0b1ba7192717251b051a941803195b475b4a1b481b450b49574b174a17491745074b043ba7154714071)) = box30343_5_gram32_run0 := by decide +kernel

private def box30343_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_5_gram32_run0.bind (run row30343Orientation.signs 13 0x9062605290715071704192312130321021a960a8319792a6a296))).map Grid.toRows)
private def box30343_5_gram32_run32 : Option (Grid 12) := box30343_5_gram32_run32Rows.map Grid.ofRows
private theorem box30343_5_gram32_run32_eq : (box30343_5_gram32_run0.bind (run row30343Orientation.signs 13 0x9062605290715071704192312130321021a960a8319792a6a296)) = box30343_5_gram32_run32 := by decide +kernel

private theorem box30343_5_gram32_run : box30343_5_gram30_right.bind (run row30343Orientation.signs 45 0x9062605290715071704192312130321021a960a8319792a6a296a9b4a8b475b4a0b460b4918450747093905297b154b1a0b1ba7192717251b051a941803195b475b4a1b481b450b49574b174a17491745074b043ba7154714071) = box30343_5_gram32_run32 :=
  run_from_eq row30343Orientation.signs 32 13 0x9062605290715071704192312130321021a960a8319792a6a296a9b4a8b475b4a0b460b4918450747093905297b154b1a0b1ba7192717251b051a941803195b475b4a1b481b450b49574b174a17491745074b043ba7154714071 box30343_5_gram32_run0_eq (box30343_5_gram32_run32_eq)

def box30343_5_gram32 : Tree 12 := .close 45 0x9062605290715071704192312130321021a960a8319792a6a296a9b4a8b475b4a0b460b4918450747093905297b154b1a0b1ba7192717251b051a941803195b475b4a1b481b450b49574b174a17491745074b043ba7154714071
private theorem box30343_5_gram32_checked : box30343_5_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box30343_5_gram32_run (by decide +kernel)

def box30343_5_gram30 : Tree 12 := .split 29 0x75b4547175b454717193704340314397319772a6708354b1b091b051a041903193b843b8b6a876a8b397b38797b487b475b4a1b48794ba74b174 1 7 (11435391670730) box30343_5_gram31 box30343_5_gram32
private theorem box30343_5_gram30_checked : box30343_5_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box30343_5_gram30_run box30343_5_gram30_left_eq box30343_5_gram30_right_eq box30343_5_gram31_checked box30343_5_gram32_checked

def box30343_5_gram28 : Tree 12 := .split 26 0x21303210213032102130321050212130321031979184908474b154b1408180312130321081b4b17474b1213081b93197b17474b1 4 7 (-47874124963824) box30343_5_gram29 box30343_5_gram30
private theorem box30343_5_gram28_checked : box30343_5_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box30343_5_gram28_run box30343_5_gram28_left_eq box30343_5_gram28_right_eq box30343_5_gram29_checked box30343_5_gram30_checked

def box30343_5_gram16 : Tree 12 := .split 0 0x0 1 7 (-13169997664301) box30343_5_gram17 box30343_5_gram28
theorem box30343_5_gram16_checked : box30343_5_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_5_gram16_run box30343_5_gram16_left_eq box30343_5_gram16_right_eq box30343_5_gram17_checked box30343_5_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
