module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram522_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_3_gram523_run0 : Option (Grid 12) := box27686_3_gram523_run0Rows.map Grid.ofRows
private theorem box27686_3_gram523_run0_eq : (box27686_3_gram522_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_3_gram523_run0 := by decide +kernel

private theorem box27686_3_gram523_run : box27686_3_gram522_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_3_gram523_run0 :=
  box27686_3_gram523_run0_eq

private def box27686_3_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram523_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram523_left : Option (Grid 12) := box27686_3_gram523_leftRows.map Grid.ofRows
private theorem box27686_3_gram523_left_eq : splitChild? row27686Orientation.signs box27686_3_gram523_run0 0 0 3 7 (95474591658269) false = box27686_3_gram523_left := by decide +kernel

private def box27686_3_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram523_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram523_right : Option (Grid 12) := box27686_3_gram523_rightRows.map Grid.ofRows
private theorem box27686_3_gram523_right_eq : splitChild? row27686Orientation.signs box27686_3_gram523_run0 0 0 3 7 (95474591658269) true = box27686_3_gram523_right := by decide +kernel

private def box27686_3_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram523_left.bind (run row27686Orientation.signs 4 0x9783983080737031))).map Grid.toRows)
private def box27686_3_gram524_run0 : Option (Grid 12) := box27686_3_gram524_run0Rows.map Grid.ofRows
private theorem box27686_3_gram524_run0_eq : (box27686_3_gram523_left.bind (run row27686Orientation.signs 4 0x9783983080737031)) = box27686_3_gram524_run0 := by decide +kernel

private theorem box27686_3_gram524_run : box27686_3_gram523_left.bind (run row27686Orientation.signs 4 0x9783983080737031) = box27686_3_gram524_run0 :=
  box27686_3_gram524_run0_eq

private def box27686_3_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram524_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram524_left : Option (Grid 12) := box27686_3_gram524_leftRows.map Grid.ofRows
private theorem box27686_3_gram524_left_eq : splitChild? row27686Orientation.signs box27686_3_gram524_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram524_left := by decide +kernel

private def box27686_3_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram524_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram524_right : Option (Grid 12) := box27686_3_gram524_rightRows.map Grid.ofRows
private theorem box27686_3_gram524_right_eq : splitChild? row27686Orientation.signs box27686_3_gram524_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram524_right := by decide +kernel

private def box27686_3_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram524_left.bind (run row27686Orientation.signs 32 0x8174817387a184909840819391838173807387a14081987184719031849091809174819397838173807387a184a19871973184a08490917491738173a073a471a3717031))).map Grid.toRows)
private def box27686_3_gram525_run0 : Option (Grid 12) := box27686_3_gram525_run0Rows.map Grid.ofRows
private theorem box27686_3_gram525_run0_eq : (box27686_3_gram524_left.bind (run row27686Orientation.signs 32 0x8174817387a184909840819391838173807387a14081987184719031849091809174819397838173807387a184a19871973184a08490917491738173a073a471a3717031)) = box27686_3_gram525_run0 := by decide +kernel

private def box27686_3_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram525_run0.bind (run row27686Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box27686_3_gram525_run32 : Option (Grid 12) := box27686_3_gram525_run32Rows.map Grid.ofRows
private theorem box27686_3_gram525_run32_eq : (box27686_3_gram525_run0.bind (run row27686Orientation.signs 2 0x81748173)) = box27686_3_gram525_run32 := by decide +kernel

private theorem box27686_3_gram525_run : box27686_3_gram524_left.bind (run row27686Orientation.signs 34 0x8174817387a184909840819391838173807387a14081987184719031849091809174819397838173807387a184a19871973184a08490917491738173a073a471a3717031) = box27686_3_gram525_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8174817387a184909840819391838173807387a14081987184719031849091809174819397838173807387a184a19871973184a08490917491738173a073a471a3717031 box27686_3_gram525_run0_eq (box27686_3_gram525_run32_eq)

def box27686_3_gram525 : Tree 12 := .close 34 0x8174817387a184909840819391838173807387a14081987184719031849091809174819397838173807387a184a19871973184a08490917491738173a073a471a3717031
private theorem box27686_3_gram525_checked : box27686_3_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram524_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram525_run (by decide +kernel)

private def box27686_3_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram524_right.bind (run row27686Orientation.signs 7 0x2130537132702173607275a17031))).map Grid.toRows)
private def box27686_3_gram526_run0 : Option (Grid 12) := box27686_3_gram526_run0Rows.map Grid.ofRows
private theorem box27686_3_gram526_run0_eq : (box27686_3_gram524_right.bind (run row27686Orientation.signs 7 0x2130537132702173607275a17031)) = box27686_3_gram526_run0 := by decide +kernel

private theorem box27686_3_gram526_run : box27686_3_gram524_right.bind (run row27686Orientation.signs 7 0x2130537132702173607275a17031) = box27686_3_gram526_run0 :=
  box27686_3_gram526_run0_eq

private def box27686_3_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram526_run0 0 0 1 10 (74376222546300) false).map Grid.toRows)
private def box27686_3_gram526_left : Option (Grid 12) := box27686_3_gram526_leftRows.map Grid.ofRows
private theorem box27686_3_gram526_left_eq : splitChild? row27686Orientation.signs box27686_3_gram526_run0 0 0 1 10 (74376222546300) false = box27686_3_gram526_left := by decide +kernel

private def box27686_3_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram526_run0 0 0 1 10 (74376222546300) true).map Grid.toRows)
private def box27686_3_gram526_right : Option (Grid 12) := box27686_3_gram526_rightRows.map Grid.ofRows
private theorem box27686_3_gram526_right_eq : splitChild? row27686Orientation.signs box27686_3_gram526_run0 0 0 1 10 (74376222546300) true = box27686_3_gram526_right := by decide +kernel

private def box27686_3_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram526_left.bind (run row27686Orientation.signs 32 0x817661757653763263a886a5a68585738173a653635287a185718640632052738173607287a184a153716451849084a781738073765387a175a154a1a471a3716320))).map Grid.toRows)
private def box27686_3_gram527_run0 : Option (Grid 12) := box27686_3_gram527_run0Rows.map Grid.ofRows
private theorem box27686_3_gram527_run0_eq : (box27686_3_gram526_left.bind (run row27686Orientation.signs 32 0x817661757653763263a886a5a68585738173a653635287a185718640632052738173607287a184a153716451849084a781738073765387a175a154a1a471a3716320)) = box27686_3_gram527_run0 := by decide +kernel

private def box27686_3_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram527_run0.bind (run row27686Orientation.signs 1 0x8176))).map Grid.toRows)
private def box27686_3_gram527_run32 : Option (Grid 12) := box27686_3_gram527_run32Rows.map Grid.ofRows
private theorem box27686_3_gram527_run32_eq : (box27686_3_gram527_run0.bind (run row27686Orientation.signs 1 0x8176)) = box27686_3_gram527_run32 := by decide +kernel

private theorem box27686_3_gram527_run : box27686_3_gram526_left.bind (run row27686Orientation.signs 33 0x817661757653763263a886a5a68585738173a653635287a185718640632052738173607287a184a153716451849084a781738073765387a175a154a1a471a3716320) = box27686_3_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x817661757653763263a886a5a68585738173a653635287a185718640632052738173607287a184a153716451849084a781738073765387a175a154a1a471a3716320 box27686_3_gram527_run0_eq (box27686_3_gram527_run32_eq)

def box27686_3_gram527 : Tree 12 := .close 33 0x817661757653763263a886a5a68585738173a653635287a185718640632052738173607287a184a153716451849084a781738073765387a175a154a1a471a3716320
private theorem box27686_3_gram527_checked : box27686_3_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram527_run (by decide +kernel)

private def box27686_3_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram526_right.bind (run row27686Orientation.signs 23 0x70627681608161876175762161a581738073a6537653635287a163205273817360725371765387a175a1a3716320))).map Grid.toRows)
private def box27686_3_gram528_run0 : Option (Grid 12) := box27686_3_gram528_run0Rows.map Grid.ofRows
private theorem box27686_3_gram528_run0_eq : (box27686_3_gram526_right.bind (run row27686Orientation.signs 23 0x70627681608161876175762161a581738073a6537653635287a163205273817360725371765387a175a1a3716320)) = box27686_3_gram528_run0 := by decide +kernel

private theorem box27686_3_gram528_run : box27686_3_gram526_right.bind (run row27686Orientation.signs 23 0x70627681608161876175762161a581738073a6537653635287a163205273817360725371765387a175a1a3716320) = box27686_3_gram528_run0 :=
  box27686_3_gram528_run0_eq

def box27686_3_gram528 : Tree 12 := .close 23 0x70627681608161876175762161a581738073a6537653635287a163205273817360725371765387a175a1a3716320
private theorem box27686_3_gram528_checked : box27686_3_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram528_run (by decide +kernel)

def box27686_3_gram526 : Tree 12 := .split 7 0x2130537132702173607275a17031 1 10 (74376222546300) box27686_3_gram527 box27686_3_gram528
private theorem box27686_3_gram526_checked : box27686_3_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram524_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram526_run box27686_3_gram526_left_eq box27686_3_gram526_right_eq box27686_3_gram527_checked box27686_3_gram528_checked

def box27686_3_gram524 : Tree 12 := .split 4 0x9783983080737031 1 7 (-27048756216819) box27686_3_gram525 box27686_3_gram526
private theorem box27686_3_gram524_checked : box27686_3_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram523_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram524_run box27686_3_gram524_left_eq box27686_3_gram524_right_eq box27686_3_gram525_checked box27686_3_gram526_checked

private def box27686_3_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram523_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_3_gram529_run0 : Option (Grid 12) := box27686_3_gram529_run0Rows.map Grid.ofRows
private theorem box27686_3_gram529_run0_eq : (box27686_3_gram523_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_3_gram529_run0 := by decide +kernel

private theorem box27686_3_gram529_run : box27686_3_gram523_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_3_gram529_run0 :=
  box27686_3_gram529_run0_eq

private def box27686_3_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram529_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram529_left : Option (Grid 12) := box27686_3_gram529_leftRows.map Grid.ofRows
private theorem box27686_3_gram529_left_eq : splitChild? row27686Orientation.signs box27686_3_gram529_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram529_left := by decide +kernel

private def box27686_3_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram529_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram529_right : Option (Grid 12) := box27686_3_gram529_rightRows.map Grid.ofRows
private theorem box27686_3_gram529_right_eq : splitChild? row27686Orientation.signs box27686_3_gram529_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram529_right := by decide +kernel

private def box27686_3_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram529_left.bind (run row27686Orientation.signs 31 0x87a18741849081938173807387a1408184719031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031))).map Grid.toRows)
private def box27686_3_gram530_run0 : Option (Grid 12) := box27686_3_gram530_run0Rows.map Grid.ofRows
private theorem box27686_3_gram530_run0_eq : (box27686_3_gram529_left.bind (run row27686Orientation.signs 31 0x87a18741849081938173807387a1408184719031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031)) = box27686_3_gram530_run0 := by decide +kernel

private theorem box27686_3_gram530_run : box27686_3_gram529_left.bind (run row27686Orientation.signs 31 0x87a18741849081938173807387a1408184719031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031) = box27686_3_gram530_run0 :=
  box27686_3_gram530_run0_eq

def box27686_3_gram530 : Tree 12 := .close 31 0x87a18741849081938173807387a1408184719031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031
private theorem box27686_3_gram530_checked : box27686_3_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram529_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram530_run (by decide +kernel)

private def box27686_3_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram529_right.bind (run row27686Orientation.signs 4 0x8173327043717031))).map Grid.toRows)
private def box27686_3_gram531_run0 : Option (Grid 12) := box27686_3_gram531_run0Rows.map Grid.ofRows
private theorem box27686_3_gram531_run0_eq : (box27686_3_gram529_right.bind (run row27686Orientation.signs 4 0x8173327043717031)) = box27686_3_gram531_run0 := by decide +kernel

private theorem box27686_3_gram531_run : box27686_3_gram529_right.bind (run row27686Orientation.signs 4 0x8173327043717031) = box27686_3_gram531_run0 :=
  box27686_3_gram531_run0_eq

private def box27686_3_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram531_run0 0 0 1 10 (74376222546300) false).map Grid.toRows)
private def box27686_3_gram531_left : Option (Grid 12) := box27686_3_gram531_leftRows.map Grid.ofRows
private theorem box27686_3_gram531_left_eq : splitChild? row27686Orientation.signs box27686_3_gram531_run0 0 0 1 10 (74376222546300) false = box27686_3_gram531_left := by decide +kernel

private def box27686_3_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram531_run0 0 0 1 10 (74376222546300) true).map Grid.toRows)
private def box27686_3_gram531_right : Option (Grid 12) := box27686_3_gram531_rightRows.map Grid.ofRows
private theorem box27686_3_gram531_right_eq : splitChild? row27686Orientation.signs box27686_3_gram531_run0 0 0 1 10 (74376222546300) true = box27686_3_gram531_right := by decide +kernel

private def box27686_3_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram531_left.bind (run row27686Orientation.signs 15 0x85716451849098408073765391436320607284a1547184a787a175a1a471))).map Grid.toRows)
private def box27686_3_gram532_run0 : Option (Grid 12) := box27686_3_gram532_run0Rows.map Grid.ofRows
private theorem box27686_3_gram532_run0_eq : (box27686_3_gram531_left.bind (run row27686Orientation.signs 15 0x85716451849098408073765391436320607284a1547184a787a175a1a471)) = box27686_3_gram532_run0 := by decide +kernel

private theorem box27686_3_gram532_run : box27686_3_gram531_left.bind (run row27686Orientation.signs 15 0x85716451849098408073765391436320607284a1547184a787a175a1a471) = box27686_3_gram532_run0 :=
  box27686_3_gram532_run0_eq

private def box27686_3_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram532_run0 0 0 3 7 (101533045174608) false).map Grid.toRows)
private def box27686_3_gram532_left : Option (Grid 12) := box27686_3_gram532_leftRows.map Grid.ofRows
private theorem box27686_3_gram532_left_eq : splitChild? row27686Orientation.signs box27686_3_gram532_run0 0 0 3 7 (101533045174608) false = box27686_3_gram532_left := by decide +kernel

private def box27686_3_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram532_run0 0 0 3 7 (101533045174608) true).map Grid.toRows)
private def box27686_3_gram532_right : Option (Grid 12) := box27686_3_gram532_rightRows.map Grid.ofRows
private theorem box27686_3_gram532_right_eq : splitChild? row27686Orientation.signs box27686_3_gram532_run0 0 0 3 7 (101533045174608) true = box27686_3_gram532_right := by decide +kernel

private def box27686_3_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram532_left.bind (run row27686Orientation.signs 27 0x82658673857382737563526376536352763287a163a886a5a685857352738173a653635232708640632052736072a371537170313270))).map Grid.toRows)
private def box27686_3_gram533_run0 : Option (Grid 12) := box27686_3_gram533_run0Rows.map Grid.ofRows
private theorem box27686_3_gram533_run0_eq : (box27686_3_gram532_left.bind (run row27686Orientation.signs 27 0x82658673857382737563526376536352763287a163a886a5a685857352738173a653635232708640632052736072a371537170313270)) = box27686_3_gram533_run0 := by decide +kernel

private theorem box27686_3_gram533_run : box27686_3_gram532_left.bind (run row27686Orientation.signs 27 0x82658673857382737563526376536352763287a163a886a5a685857352738173a653635232708640632052736072a371537170313270) = box27686_3_gram533_run0 :=
  box27686_3_gram533_run0_eq

def box27686_3_gram533 : Tree 12 := .close 27 0x82658673857382737563526376536352763287a163a886a5a685857352738173a653635232708640632052736072a371537170313270
private theorem box27686_3_gram533_checked : box27686_3_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram532_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram533_run (by decide +kernel)

private def box27686_3_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram532_right.bind (run row27686Orientation.signs 32 0x8265526385628671762186b996b863a861a58265a653765396726352857192a0984086406320a97497838273527380739753607287a184a1a081a271645140519541983190315031327061a5a685a9839183857381732173a073807350737653a371537170318640))).map Grid.toRows)
private def box27686_3_gram534_run0 : Option (Grid 12) := box27686_3_gram534_run0Rows.map Grid.ofRows
private theorem box27686_3_gram534_run0_eq : (box27686_3_gram532_right.bind (run row27686Orientation.signs 32 0x8265526385628671762186b996b863a861a58265a653765396726352857192a0984086406320a97497838273527380739753607287a184a1a081a271645140519541983190315031327061a5a685a9839183857381732173a073807350737653a371537170318640)) = box27686_3_gram534_run0 := by decide +kernel

private def box27686_3_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram534_run0.bind (run row27686Orientation.signs 20 0x8265526385628671762186b996b863a861a58265a653765396726352857192a0984086406320a974))).map Grid.toRows)
private def box27686_3_gram534_run32 : Option (Grid 12) := box27686_3_gram534_run32Rows.map Grid.ofRows
private theorem box27686_3_gram534_run32_eq : (box27686_3_gram534_run0.bind (run row27686Orientation.signs 20 0x8265526385628671762186b996b863a861a58265a653765396726352857192a0984086406320a974)) = box27686_3_gram534_run32 := by decide +kernel

private theorem box27686_3_gram534_run : box27686_3_gram532_right.bind (run row27686Orientation.signs 52 0x8265526385628671762186b996b863a861a58265a653765396726352857192a0984086406320a97497838273527380739753607287a184a1a081a271645140519541983190315031327061a5a685a9839183857381732173a073807350737653a371537170318640) = box27686_3_gram534_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x8265526385628671762186b996b863a861a58265a653765396726352857192a0984086406320a97497838273527380739753607287a184a1a081a271645140519541983190315031327061a5a685a9839183857381732173a073807350737653a371537170318640 box27686_3_gram534_run0_eq (box27686_3_gram534_run32_eq)

def box27686_3_gram534 : Tree 12 := .close 52 0x8265526385628671762186b996b863a861a58265a653765396726352857192a0984086406320a97497838273527380739753607287a184a1a081a271645140519541983190315031327061a5a685a9839183857381732173a073807350737653a371537170318640
private theorem box27686_3_gram534_checked : box27686_3_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram532_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram534_run (by decide +kernel)

def box27686_3_gram532 : Tree 12 := .split 15 0x85716451849098408073765391436320607284a1547184a787a175a1a471 3 7 (101533045174608) box27686_3_gram533 box27686_3_gram534
private theorem box27686_3_gram532_checked : box27686_3_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram531_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram532_run box27686_3_gram532_left_eq box27686_3_gram532_right_eq box27686_3_gram533_checked box27686_3_gram534_checked

private def box27686_3_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram531_right.bind (run row27686Orientation.signs 17 0x6072765384a1645163206072547153714051849084a78073507387a175a154a1a471))).map Grid.toRows)
private def box27686_3_gram535_run0 : Option (Grid 12) := box27686_3_gram535_run0Rows.map Grid.ofRows
private theorem box27686_3_gram535_run0_eq : (box27686_3_gram531_right.bind (run row27686Orientation.signs 17 0x6072765384a1645163206072547153714051849084a78073507387a175a154a1a471)) = box27686_3_gram535_run0 := by decide +kernel

private theorem box27686_3_gram535_run : box27686_3_gram531_right.bind (run row27686Orientation.signs 17 0x6072765384a1645163206072547153714051849084a78073507387a175a154a1a471) = box27686_3_gram535_run0 :=
  box27686_3_gram535_run0_eq

private def box27686_3_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram535_run0 0 0 3 7 (101533045174608) false).map Grid.toRows)
private def box27686_3_gram535_left : Option (Grid 12) := box27686_3_gram535_leftRows.map Grid.ofRows
private theorem box27686_3_gram535_left_eq : splitChild? row27686Orientation.signs box27686_3_gram535_run0 0 0 3 7 (101533045174608) false = box27686_3_gram535_left := by decide +kernel

private def box27686_3_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram535_run0 0 0 3 7 (101533045174608) true).map Grid.toRows)
private def box27686_3_gram535_right : Option (Grid 12) := box27686_3_gram535_rightRows.map Grid.ofRows
private theorem box27686_3_gram535_right_eq : splitChild? row27686Orientation.signs box27686_3_gram535_run0 0 0 3 7 (101533045174608) true = box27686_3_gram535_right := by decide +kernel

private def box27686_3_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram535_left.bind (run row27686Orientation.signs 32 0x2186817661a5a685867561758265857382735263763287a186718571762163a886a561a5a685857381732173a6537653635287a185713270864063205273817380736072a371537170313270))).map Grid.toRows)
private def box27686_3_gram536_run0 : Option (Grid 12) := box27686_3_gram536_run0Rows.map Grid.ofRows
private theorem box27686_3_gram536_run0_eq : (box27686_3_gram535_left.bind (run row27686Orientation.signs 32 0x2186817661a5a685867561758265857382735263763287a186718571762163a886a561a5a685857381732173a6537653635287a185713270864063205273817380736072a371537170313270)) = box27686_3_gram536_run0 := by decide +kernel

private def box27686_3_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram536_run0.bind (run row27686Orientation.signs 6 0x2186817661a5a68586756175))).map Grid.toRows)
private def box27686_3_gram536_run32 : Option (Grid 12) := box27686_3_gram536_run32Rows.map Grid.ofRows
private theorem box27686_3_gram536_run32_eq : (box27686_3_gram536_run0.bind (run row27686Orientation.signs 6 0x2186817661a5a68586756175)) = box27686_3_gram536_run32 := by decide +kernel

private theorem box27686_3_gram536_run : box27686_3_gram535_left.bind (run row27686Orientation.signs 38 0x2186817661a5a685867561758265857382735263763287a186718571762163a886a561a5a685857381732173a6537653635287a185713270864063205273817380736072a371537170313270) = box27686_3_gram536_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x2186817661a5a685867561758265857382735263763287a186718571762163a886a561a5a685857381732173a6537653635287a185713270864063205273817380736072a371537170313270 box27686_3_gram536_run0_eq (box27686_3_gram536_run32_eq)

def box27686_3_gram536 : Tree 12 := .close 38 0x2186817661a5a685867561758265857382735263763287a186718571762163a886a561a5a685857381732173a6537653635287a185713270864063205273817380736072a371537170313270
private theorem box27686_3_gram536_checked : box27686_3_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram535_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram536_run (by decide +kernel)

private def box27686_3_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram535_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838073975384a1405195417621984096b886a561a5918385738173a6537653635287a184a150a18571984063205273817321738073a0726072327076539143a371537170316320))).map Grid.toRows)
private def box27686_3_gram537_run0 : Option (Grid 12) := box27686_3_gram537_run0Rows.map Grid.ofRows
private theorem box27686_3_gram537_run0_eq : (box27686_3_gram535_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838073975384a1405195417621984096b886a561a5918385738173a6537653635287a184a150a18571984063205273817321738073a0726072327076539143a371537170316320)) = box27686_3_gram537_run0 := by decide +kernel

private def box27686_3_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram537_run0.bind (run row27686Orientation.signs 8 0x409898b69675867597838073975384a1))).map Grid.toRows)
private def box27686_3_gram537_run32 : Option (Grid 12) := box27686_3_gram537_run32Rows.map Grid.ofRows
private theorem box27686_3_gram537_run32_eq : (box27686_3_gram537_run0.bind (run row27686Orientation.signs 8 0x409898b69675867597838073975384a1)) = box27686_3_gram537_run32 := by decide +kernel

private theorem box27686_3_gram537_run : box27686_3_gram535_right.bind (run row27686Orientation.signs 40 0x409898b69675867597838073975384a1405195417621984096b886a561a5918385738173a6537653635287a184a150a18571984063205273817321738073a0726072327076539143a371537170316320) = box27686_3_gram537_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b69675867597838073975384a1405195417621984096b886a561a5918385738173a6537653635287a184a150a18571984063205273817321738073a0726072327076539143a371537170316320 box27686_3_gram537_run0_eq (box27686_3_gram537_run32_eq)

def box27686_3_gram537 : Tree 12 := .close 40 0x409898b69675867597838073975384a1405195417621984096b886a561a5918385738173a6537653635287a184a150a18571984063205273817321738073a0726072327076539143a371537170316320
private theorem box27686_3_gram537_checked : box27686_3_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram535_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram537_run (by decide +kernel)

def box27686_3_gram535 : Tree 12 := .split 17 0x6072765384a1645163206072547153714051849084a78073507387a175a154a1a471 3 7 (101533045174608) box27686_3_gram536 box27686_3_gram537
private theorem box27686_3_gram535_checked : box27686_3_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram531_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram535_run box27686_3_gram535_left_eq box27686_3_gram535_right_eq box27686_3_gram536_checked box27686_3_gram537_checked

def box27686_3_gram531 : Tree 12 := .split 4 0x8173327043717031 1 10 (74376222546300) box27686_3_gram532 box27686_3_gram535
private theorem box27686_3_gram531_checked : box27686_3_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram529_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram531_run box27686_3_gram531_left_eq box27686_3_gram531_right_eq box27686_3_gram532_checked box27686_3_gram535_checked

def box27686_3_gram529 : Tree 12 := .split 1 0x9230 1 7 (-27048756216819) box27686_3_gram530 box27686_3_gram531
private theorem box27686_3_gram529_checked : box27686_3_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram523_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram529_run box27686_3_gram529_left_eq box27686_3_gram529_right_eq box27686_3_gram530_checked box27686_3_gram531_checked

def box27686_3_gram523 : Tree 12 := .split 1 0x87a1 3 7 (95474591658269) box27686_3_gram524 box27686_3_gram529
theorem box27686_3_gram523_checked : box27686_3_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram522_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram523_run box27686_3_gram523_left_eq box27686_3_gram523_right_eq box27686_3_gram524_checked box27686_3_gram529_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
