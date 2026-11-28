module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram525_left.bind (run row30328Orientation.signs 2 0x6120ba75))).map Grid.toRows)
private def box30328_29_gram526_run0 : Option (Grid 12) := box30328_29_gram526_run0Rows.map Grid.ofRows
private theorem box30328_29_gram526_run0_eq : (box30328_29_gram525_left.bind (run row30328Orientation.signs 2 0x6120ba75)) = box30328_29_gram526_run0 := by decide +kernel

private theorem box30328_29_gram526_run : box30328_29_gram525_left.bind (run row30328Orientation.signs 2 0x6120ba75) = box30328_29_gram526_run0 :=
  box30328_29_gram526_run0_eq

private def box30328_29_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram526_run0 0 0 0 5 (198079278175089) false).map Grid.toRows)
private def box30328_29_gram526_left : Option (Grid 12) := box30328_29_gram526_leftRows.map Grid.ofRows
private theorem box30328_29_gram526_left_eq : splitChild? row30328Orientation.signs box30328_29_gram526_run0 0 0 0 5 (198079278175089) false = box30328_29_gram526_left := by decide +kernel

private def box30328_29_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram526_run0 0 0 0 5 (198079278175089) true).map Grid.toRows)
private def box30328_29_gram526_right : Option (Grid 12) := box30328_29_gram526_rightRows.map Grid.ofRows
private theorem box30328_29_gram526_right_eq : splitChild? row30328Orientation.signs box30328_29_gram526_run0 0 0 0 5 (198079278175089) true = box30328_29_gram526_right := by decide +kernel

private def box30328_29_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram526_left.bind (run row30328Orientation.signs 32 0xa072b052a051a1b0b2a072a0b052a051a1b0b2a0a072b052b071a0517120721072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150))).map Grid.toRows)
private def box30328_29_gram527_run0 : Option (Grid 12) := box30328_29_gram527_run0Rows.map Grid.ofRows
private theorem box30328_29_gram527_run0_eq : (box30328_29_gram526_left.bind (run row30328Orientation.signs 32 0xa072b052a051a1b0b2a072a0b052a051a1b0b2a0a072b052b071a0517120721072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150)) = box30328_29_gram527_run0 := by decide +kernel

private def box30328_29_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram527_run0.bind (run row30328Orientation.signs 13 0xa072b052a051a1b0b2a072a0b052a051a1b0b2a0a072b052b071))).map Grid.toRows)
private def box30328_29_gram527_run32 : Option (Grid 12) := box30328_29_gram527_run32Rows.map Grid.ofRows
private theorem box30328_29_gram527_run32_eq : (box30328_29_gram527_run0.bind (run row30328Orientation.signs 13 0xa072b052a051a1b0b2a072a0b052a051a1b0b2a0a072b052b071)) = box30328_29_gram527_run32 := by decide +kernel

private theorem box30328_29_gram527_run : box30328_29_gram526_left.bind (run row30328Orientation.signs 45 0xa072b052a051a1b0b2a072a0b052a051a1b0b2a0a072b052b071a0517120721072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150) = box30328_29_gram527_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0xa072b052a051a1b0b2a072a0b052a051a1b0b2a0a072b052b071a0517120721072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150 box30328_29_gram527_run0_eq (box30328_29_gram527_run32_eq)

private def box30328_29_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram527_run32 0 0 0 7 (63077555366089) false).map Grid.toRows)
private def box30328_29_gram527_left : Option (Grid 12) := box30328_29_gram527_leftRows.map Grid.ofRows
private theorem box30328_29_gram527_left_eq : splitChild? row30328Orientation.signs box30328_29_gram527_run32 0 0 0 7 (63077555366089) false = box30328_29_gram527_left := by decide +kernel

private def box30328_29_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram527_run32 0 0 0 7 (63077555366089) true).map Grid.toRows)
private def box30328_29_gram527_right : Option (Grid 12) := box30328_29_gram527_rightRows.map Grid.ofRows
private theorem box30328_29_gram527_right_eq : splitChild? row30328Orientation.signs box30328_29_gram527_run32 0 0 0 7 (63077555366089) true = box30328_29_gram527_right := by decide +kernel

private def box30328_29_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram527_left.bind (run row30328Orientation.signs 32 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a587656572a172a072b052b271b071a0514051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a097a692a6a2b5b1a58273a672a172a072b052b271b071a05187b0a1b071b072a0a2b5b1a56372a172a072b052b271b071a051a1b071b072a032707210))).map Grid.toRows)
private def box30328_29_gram528_run0 : Option (Grid 12) := box30328_29_gram528_run0Rows.map Grid.ofRows
private theorem box30328_29_gram528_run0_eq : (box30328_29_gram527_left.bind (run row30328Orientation.signs 32 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a587656572a172a072b052b271b071a0514051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a097a692a6a2b5b1a58273a672a172a072b052b271b071a05187b0a1b071b072a0a2b5b1a56372a172a072b052b271b071a051a1b071b072a032707210)) = box30328_29_gram528_run0 := by decide +kernel

private def box30328_29_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram528_run0.bind (run row30328Orientation.signs 32 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a587656572a172a072b052b271b071a0514051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b0))).map Grid.toRows)
private def box30328_29_gram528_run32 : Option (Grid 12) := box30328_29_gram528_run32Rows.map Grid.ofRows
private theorem box30328_29_gram528_run32_eq : (box30328_29_gram528_run0.bind (run row30328Orientation.signs 32 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a587656572a172a072b052b271b071a0514051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b0)) = box30328_29_gram528_run32 := by decide +kernel

private def box30328_29_gram528_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram528_run32.bind (run row30328Orientation.signs 32 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a5))).map Grid.toRows)
private def box30328_29_gram528_run64 : Option (Grid 12) := box30328_29_gram528_run64Rows.map Grid.ofRows
private theorem box30328_29_gram528_run64_eq : (box30328_29_gram528_run32.bind (run row30328Orientation.signs 32 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a5)) = box30328_29_gram528_run64 := by decide +kernel

private def box30328_29_gram528_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram528_run64.bind (run row30328Orientation.signs 32 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a0))).map Grid.toRows)
private def box30328_29_gram528_run96 : Option (Grid 12) := box30328_29_gram528_run96Rows.map Grid.ofRows
private theorem box30328_29_gram528_run96_eq : (box30328_29_gram528_run64.bind (run row30328Orientation.signs 32 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a0)) = box30328_29_gram528_run96 := by decide +kernel

private def box30328_29_gram528_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram528_run96.bind (run row30328Orientation.signs 3 0x64a961a96073))).map Grid.toRows)
private def box30328_29_gram528_run128 : Option (Grid 12) := box30328_29_gram528_run128Rows.map Grid.ofRows
private theorem box30328_29_gram528_run128_eq : (box30328_29_gram528_run96.bind (run row30328Orientation.signs 3 0x64a961a96073)) = box30328_29_gram528_run128 := by decide +kernel

private theorem box30328_29_gram528_run : box30328_29_gram527_left.bind (run row30328Orientation.signs 131 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a587656572a172a072b052b271b071a0514051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a097a692a6a2b5b1a58273a672a172a072b052b271b071a05187b0a1b071b072a0a2b5b1a56372a172a072b052b271b071a051a1b071b072a032707210) = box30328_29_gram528_run128 :=
  run_from_eq row30328Orientation.signs 32 99 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a587656572a172a072b052b271b071a0514051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a097a692a6a2b5b1a58273a672a172a072b052b271b071a05187b0a1b071b072a0a2b5b1a56372a172a072b052b271b071a051a1b071b072a032707210 box30328_29_gram528_run0_eq (run_from_eq row30328Orientation.signs 32 67 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a587656572a172a072b052b271b071a0514051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b0 box30328_29_gram528_run32_eq (run_from_eq row30328Orientation.signs 32 35 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a5 box30328_29_gram528_run64_eq (run_from_eq row30328Orientation.signs 32 3 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a0 box30328_29_gram528_run96_eq (box30328_29_gram528_run128_eq))))

private def box30328_29_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram528_run128 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram528_left : Option (Grid 12) := box30328_29_gram528_leftRows.map Grid.ofRows
private theorem box30328_29_gram528_left_eq : splitChild? row30328Orientation.signs box30328_29_gram528_run128 0 0 5 7 (-159402334219390) false = box30328_29_gram528_left := by decide +kernel

private def box30328_29_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram528_run128 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram528_right : Option (Grid 12) := box30328_29_gram528_rightRows.map Grid.ofRows
private theorem box30328_29_gram528_right_eq : splitChild? row30328Orientation.signs box30328_29_gram528_run128 0 0 5 7 (-159402334219390) true = box30328_29_gram528_right := by decide +kernel

private def box30328_29_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram528_left.bind (run row30328Orientation.signs 6 0x634164316370317031606130))).map Grid.toRows)
private def box30328_29_gram529_run0 : Option (Grid 12) := box30328_29_gram529_run0Rows.map Grid.ofRows
private theorem box30328_29_gram529_run0_eq : (box30328_29_gram528_left.bind (run row30328Orientation.signs 6 0x634164316370317031606130)) = box30328_29_gram529_run0 := by decide +kernel

private theorem box30328_29_gram529_run : box30328_29_gram528_left.bind (run row30328Orientation.signs 6 0x634164316370317031606130) = box30328_29_gram529_run0 :=
  box30328_29_gram529_run0_eq

def box30328_29_gram529 : Tree 12 := .close 6 0x634164316370317031606130
private theorem box30328_29_gram529_checked : box30328_29_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram528_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram529_run (by decide +kernel)

private def box30328_29_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram528_right.bind (run row30328Orientation.signs 6 0x634164316370317031606130))).map Grid.toRows)
private def box30328_29_gram530_run0 : Option (Grid 12) := box30328_29_gram530_run0Rows.map Grid.ofRows
private theorem box30328_29_gram530_run0_eq : (box30328_29_gram528_right.bind (run row30328Orientation.signs 6 0x634164316370317031606130)) = box30328_29_gram530_run0 := by decide +kernel

private theorem box30328_29_gram530_run : box30328_29_gram528_right.bind (run row30328Orientation.signs 6 0x634164316370317031606130) = box30328_29_gram530_run0 :=
  box30328_29_gram530_run0_eq

def box30328_29_gram530 : Tree 12 := .close 6 0x634164316370317031606130
private theorem box30328_29_gram530_checked : box30328_29_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram528_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram530_run (by decide +kernel)

def box30328_29_gram528 : Tree 12 := .split 131 0x64a961a960737063a4826072a8324231a670763063b843b882b68673a85387538253b3105310321063b8317031b7b1a58673a172917271b0b310b052b271b07171b082a072a03120b1a58073a172a072b052b271b071a051a1b071b072a0a370637032704296a2b5b1a5a172a0726072b052b271b071a051a1b071b072a04210a8b7a2b5b1a587656572a172a072b052b271b071a0514051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a0a2b5b1a5a172a072b052b271b071a051a1b071b072a097a692a6a2b5b1a58273a672a172a072b052b271b071a05187b0a1b071b072a0a2b5b1a56372a172a072b052b271b071a051a1b071b072a032707210 5 7 (-159402334219390) box30328_29_gram529 box30328_29_gram530
private theorem box30328_29_gram528_checked : box30328_29_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram527_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram528_run box30328_29_gram528_left_eq box30328_29_gram528_right_eq box30328_29_gram529_checked box30328_29_gram530_checked

private def box30328_29_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram527_right.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_29_gram531_run0 : Option (Grid 12) := box30328_29_gram531_run0Rows.map Grid.ofRows
private theorem box30328_29_gram531_run0_eq : (box30328_29_gram527_right.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_29_gram531_run0 := by decide +kernel

private theorem box30328_29_gram531_run : box30328_29_gram527_right.bind (run row30328Orientation.signs 2 0x63723270) = box30328_29_gram531_run0 :=
  box30328_29_gram531_run0_eq

private def box30328_29_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram531_run0 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram531_left : Option (Grid 12) := box30328_29_gram531_leftRows.map Grid.ofRows
private theorem box30328_29_gram531_left_eq : splitChild? row30328Orientation.signs box30328_29_gram531_run0 0 0 5 7 (-159402334219390) false = box30328_29_gram531_left := by decide +kernel

private def box30328_29_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram531_run0 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram531_right : Option (Grid 12) := box30328_29_gram531_rightRows.map Grid.ofRows
private theorem box30328_29_gram531_right_eq : splitChild? row30328Orientation.signs box30328_29_gram531_run0 0 0 5 7 (-159402334219390) true = box30328_29_gram531_right := by decide +kernel

private def box30328_29_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram531_left.bind (run row30328Orientation.signs 32 0xb1a5b0a582b692a6a2b586738253a051a6b0a1b0b2a06370327063b8b3a7a2b5a0b5b0a58673a672a3726072b0527251a051a1b0b2a063b8b3a7a2b5a0b5b1a5b0a586737152b052a051a1b0b2a0a37063703270a2b5b1a5b0a57251a051a1b0b2a082a0a8b7a2b572b5a0b5b3a5b1a571a5b0a5ba75a1758273807387536072b052b271537072507150))).map Grid.toRows)
private def box30328_29_gram532_run0 : Option (Grid 12) := box30328_29_gram532_run0Rows.map Grid.ofRows
private theorem box30328_29_gram532_run0_eq : (box30328_29_gram531_left.bind (run row30328Orientation.signs 32 0xb1a5b0a582b692a6a2b586738253a051a6b0a1b0b2a06370327063b8b3a7a2b5a0b5b0a58673a672a3726072b0527251a051a1b0b2a063b8b3a7a2b5a0b5b1a5b0a586737152b052a051a1b0b2a0a37063703270a2b5b1a5b0a57251a051a1b0b2a082a0a8b7a2b572b5a0b5b3a5b1a571a5b0a5ba75a1758273807387536072b052b271537072507150)) = box30328_29_gram532_run0 := by decide +kernel

private def box30328_29_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram532_run0.bind (run row30328Orientation.signs 32 0xb1a5b0a582b692a6a2b586738253a051a6b0a1b0b2a06370327063b8b3a7a2b5a0b5b0a58673a672a3726072b0527251a051a1b0b2a063b8b3a7a2b5a0b5b1a5b0a586737152b052a051))).map Grid.toRows)
private def box30328_29_gram532_run32 : Option (Grid 12) := box30328_29_gram532_run32Rows.map Grid.ofRows
private theorem box30328_29_gram532_run32_eq : (box30328_29_gram532_run0.bind (run row30328Orientation.signs 32 0xb1a5b0a582b692a6a2b586738253a051a6b0a1b0b2a06370327063b8b3a7a2b5a0b5b0a58673a672a3726072b0527251a051a1b0b2a063b8b3a7a2b5a0b5b1a5b0a586737152b052a051)) = box30328_29_gram532_run32 := by decide +kernel

private def box30328_29_gram532_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram532_run32.bind (run row30328Orientation.signs 5 0xb1a5b0a582b692a6a2b5))).map Grid.toRows)
private def box30328_29_gram532_run64 : Option (Grid 12) := box30328_29_gram532_run64Rows.map Grid.ofRows
private theorem box30328_29_gram532_run64_eq : (box30328_29_gram532_run32.bind (run row30328Orientation.signs 5 0xb1a5b0a582b692a6a2b5)) = box30328_29_gram532_run64 := by decide +kernel

private theorem box30328_29_gram532_run : box30328_29_gram531_left.bind (run row30328Orientation.signs 69 0xb1a5b0a582b692a6a2b586738253a051a6b0a1b0b2a06370327063b8b3a7a2b5a0b5b0a58673a672a3726072b0527251a051a1b0b2a063b8b3a7a2b5a0b5b1a5b0a586737152b052a051a1b0b2a0a37063703270a2b5b1a5b0a57251a051a1b0b2a082a0a8b7a2b572b5a0b5b3a5b1a571a5b0a5ba75a1758273807387536072b052b271537072507150) = box30328_29_gram532_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0xb1a5b0a582b692a6a2b586738253a051a6b0a1b0b2a06370327063b8b3a7a2b5a0b5b0a58673a672a3726072b0527251a051a1b0b2a063b8b3a7a2b5a0b5b1a5b0a586737152b052a051a1b0b2a0a37063703270a2b5b1a5b0a57251a051a1b0b2a082a0a8b7a2b572b5a0b5b3a5b1a571a5b0a5ba75a1758273807387536072b052b271537072507150 box30328_29_gram532_run0_eq (run_from_eq row30328Orientation.signs 32 5 0xb1a5b0a582b692a6a2b586738253a051a6b0a1b0b2a06370327063b8b3a7a2b5a0b5b0a58673a672a3726072b0527251a051a1b0b2a063b8b3a7a2b5a0b5b1a5b0a586737152b052a051 box30328_29_gram532_run32_eq (box30328_29_gram532_run64_eq))

private def box30328_29_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram532_run64 0 0 0 5 (192454206391380) false).map Grid.toRows)
private def box30328_29_gram532_left : Option (Grid 12) := box30328_29_gram532_leftRows.map Grid.ofRows
private theorem box30328_29_gram532_left_eq : splitChild? row30328Orientation.signs box30328_29_gram532_run64 0 0 0 5 (192454206391380) false = box30328_29_gram532_left := by decide +kernel

private def box30328_29_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram532_run64 0 0 0 5 (192454206391380) true).map Grid.toRows)
private def box30328_29_gram532_right : Option (Grid 12) := box30328_29_gram532_rightRows.map Grid.ofRows
private theorem box30328_29_gram532_right_eq : splitChild? row30328Orientation.signs box30328_29_gram532_run64 0 0 0 5 (192454206391380) true = box30328_29_gram532_right := by decide +kernel

private def box30328_29_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram532_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261727152725187b0a6b0a1b0873081b782b692a6a0b5b1a5b0a5867380738753825397a2a672a17260727152b0528052b2717251a051a6b0a1b053703270725071502150))).map Grid.toRows)
private def box30328_29_gram533_run0 : Option (Grid 12) := box30328_29_gram533_run0Rows.map Grid.ofRows
private theorem box30328_29_gram533_run0_eq : (box30328_29_gram532_left.bind (run row30328Orientation.signs 32 0x61a9918498729172817261727152725187b0a6b0a1b0873081b782b692a6a0b5b1a5b0a5867380738753825397a2a672a17260727152b0528052b2717251a051a6b0a1b053703270725071502150)) = box30328_29_gram533_run0 := by decide +kernel

private def box30328_29_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram533_run0.bind (run row30328Orientation.signs 7 0x61a9918498729172817261727152))).map Grid.toRows)
private def box30328_29_gram533_run32 : Option (Grid 12) := box30328_29_gram533_run32Rows.map Grid.ofRows
private theorem box30328_29_gram533_run32_eq : (box30328_29_gram533_run0.bind (run row30328Orientation.signs 7 0x61a9918498729172817261727152)) = box30328_29_gram533_run32 := by decide +kernel

private theorem box30328_29_gram533_run : box30328_29_gram532_left.bind (run row30328Orientation.signs 39 0x61a9918498729172817261727152725187b0a6b0a1b0873081b782b692a6a0b5b1a5b0a5867380738753825397a2a672a17260727152b0528052b2717251a051a6b0a1b053703270725071502150) = box30328_29_gram533_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x61a9918498729172817261727152725187b0a6b0a1b0873081b782b692a6a0b5b1a5b0a5867380738753825397a2a672a17260727152b0528052b2717251a051a6b0a1b053703270725071502150 box30328_29_gram533_run0_eq (box30328_29_gram533_run32_eq)

def box30328_29_gram533 : Tree 12 := .close 39 0x61a9918498729172817261727152725187b0a6b0a1b0873081b782b692a6a0b5b1a5b0a5867380738753825397a2a672a17260727152b0528052b2717251a051a6b0a1b053703270725071502150
private theorem box30328_29_gram533_checked : box30328_29_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram532_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram533_run (by decide +kernel)

private def box30328_29_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram532_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram534_run0 : Option (Grid 12) := box30328_29_gram534_run0Rows.map Grid.ofRows
private theorem box30328_29_gram534_run0_eq : (box30328_29_gram532_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram534_run0 := by decide +kernel

private theorem box30328_29_gram534_run : box30328_29_gram532_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram534_run0 :=
  box30328_29_gram534_run0_eq

def box30328_29_gram534 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram534_checked : box30328_29_gram534.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram532_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram534_run (by decide +kernel)

def box30328_29_gram532 : Tree 12 := .split 69 0xb1a5b0a582b692a6a2b586738253a051a6b0a1b0b2a06370327063b8b3a7a2b5a0b5b0a58673a672a3726072b0527251a051a1b0b2a063b8b3a7a2b5a0b5b1a5b0a586737152b052a051a1b0b2a0a37063703270a2b5b1a5b0a57251a051a1b0b2a082a0a8b7a2b572b5a0b5b3a5b1a571a5b0a5ba75a1758273807387536072b052b271537072507150 0 5 (192454206391380) box30328_29_gram533 box30328_29_gram534
private theorem box30328_29_gram532_checked : box30328_29_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram531_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram532_run box30328_29_gram532_left_eq box30328_29_gram532_right_eq box30328_29_gram533_checked box30328_29_gram534_checked

private def box30328_29_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram531_right.bind (run row30328Orientation.signs 32 0x876586738763657287326532637087307630321063b882b680b6b3a586738753b3703170b310531063b886736072b05271b0b2a072a063703170b3103172a0726072b052b071a05187b0a1b071b0b2a072a03270a2b5b1a5b052b071a051a1b0b2a072a0a2b5b1a5b275a072b052b271b071a051a1b071207210a2b572b5a0b5b1a571a5b0a5ba75))).map Grid.toRows)
private def box30328_29_gram535_run0 : Option (Grid 12) := box30328_29_gram535_run0Rows.map Grid.ofRows
private theorem box30328_29_gram535_run0_eq : (box30328_29_gram531_right.bind (run row30328Orientation.signs 32 0x876586738763657287326532637087307630321063b882b680b6b3a586738753b3703170b310531063b886736072b05271b0b2a072a063703170b3103172a0726072b052b071a05187b0a1b071b0b2a072a03270a2b5b1a5b052b071a051a1b0b2a072a0a2b5b1a5b275a072b052b271b071a051a1b071207210a2b572b5a0b5b1a571a5b0a5ba75)) = box30328_29_gram535_run0 := by decide +kernel

private def box30328_29_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram535_run0.bind (run row30328Orientation.signs 32 0x876586738763657287326532637087307630321063b882b680b6b3a586738753b3703170b310531063b886736072b05271b0b2a072a063703170b3103172a0726072b052b071a051))).map Grid.toRows)
private def box30328_29_gram535_run32 : Option (Grid 12) := box30328_29_gram535_run32Rows.map Grid.ofRows
private theorem box30328_29_gram535_run32_eq : (box30328_29_gram535_run0.bind (run row30328Orientation.signs 32 0x876586738763657287326532637087307630321063b882b680b6b3a586738753b3703170b310531063b886736072b05271b0b2a072a063703170b3103172a0726072b052b071a051)) = box30328_29_gram535_run32 := by decide +kernel

private def box30328_29_gram535_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram535_run32.bind (run row30328Orientation.signs 4 0x8765867387636572))).map Grid.toRows)
private def box30328_29_gram535_run64 : Option (Grid 12) := box30328_29_gram535_run64Rows.map Grid.ofRows
private theorem box30328_29_gram535_run64_eq : (box30328_29_gram535_run32.bind (run row30328Orientation.signs 4 0x8765867387636572)) = box30328_29_gram535_run64 := by decide +kernel

private theorem box30328_29_gram535_run : box30328_29_gram531_right.bind (run row30328Orientation.signs 68 0x876586738763657287326532637087307630321063b882b680b6b3a586738753b3703170b310531063b886736072b05271b0b2a072a063703170b3103172a0726072b052b071a05187b0a1b071b0b2a072a03270a2b5b1a5b052b071a051a1b0b2a072a0a2b5b1a5b275a072b052b271b071a051a1b071207210a2b572b5a0b5b1a571a5b0a5ba75) = box30328_29_gram535_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x876586738763657287326532637087307630321063b882b680b6b3a586738753b3703170b310531063b886736072b05271b0b2a072a063703170b3103172a0726072b052b071a05187b0a1b071b0b2a072a03270a2b5b1a5b052b071a051a1b0b2a072a0a2b5b1a5b275a072b052b271b071a051a1b071207210a2b572b5a0b5b1a571a5b0a5ba75 box30328_29_gram535_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x876586738763657287326532637087307630321063b882b680b6b3a586738753b3703170b310531063b886736072b05271b0b2a072a063703170b3103172a0726072b052b071a051 box30328_29_gram535_run32_eq (box30328_29_gram535_run64_eq))

def box30328_29_gram535 : Tree 12 := .close 68 0x876586738763657287326532637087307630321063b882b680b6b3a586738753b3703170b310531063b886736072b05271b0b2a072a063703170b3103172a0726072b052b071a05187b0a1b071b0b2a072a03270a2b5b1a5b052b071a051a1b0b2a072a0a2b5b1a5b275a072b052b271b071a051a1b071207210a2b572b5a0b5b1a571a5b0a5ba75
private theorem box30328_29_gram535_checked : box30328_29_gram535.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram531_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram535_run (by decide +kernel)

def box30328_29_gram531 : Tree 12 := .split 2 0x63723270 5 7 (-159402334219390) box30328_29_gram532 box30328_29_gram535
private theorem box30328_29_gram531_checked : box30328_29_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram527_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram531_run box30328_29_gram531_left_eq box30328_29_gram531_right_eq box30328_29_gram532_checked box30328_29_gram535_checked

def box30328_29_gram527 : Tree 12 := .split 45 0xa072b052a051a1b0b2a072a0b052a051a1b0b2a0a072b052b071a0517120721072b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5a051a0b5a152b052b2512150 0 7 (63077555366089) box30328_29_gram528 box30328_29_gram531
private theorem box30328_29_gram527_checked : box30328_29_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram526_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram527_run box30328_29_gram527_left_eq box30328_29_gram527_right_eq box30328_29_gram528_checked box30328_29_gram531_checked

private def box30328_29_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram526_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0a0b5b0a56072b052a051a1b0b2a0b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b271a051a1b0a0b571a5b0a5a172b052b271a05172b571a5a152b251725071502150))).map Grid.toRows)
private def box30328_29_gram536_run0 : Option (Grid 12) := box30328_29_gram536_run0Rows.map Grid.ofRows
private theorem box30328_29_gram536_run0_eq : (box30328_29_gram526_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0a0b5b0a56072b052a051a1b0b2a0b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b271a051a1b0a0b571a5b0a5a172b052b271a05172b571a5a152b251725071502150)) = box30328_29_gram536_run0 := by decide +kernel

private def box30328_29_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram536_run0.bind (run row30328Orientation.signs 10 0x72b571a5a1b0b2a0a0b5b0a56072b052a051a1b0))).map Grid.toRows)
private def box30328_29_gram536_run32 : Option (Grid 12) := box30328_29_gram536_run32Rows.map Grid.ofRows
private theorem box30328_29_gram536_run32_eq : (box30328_29_gram536_run0.bind (run row30328Orientation.signs 10 0x72b571a5a1b0b2a0a0b5b0a56072b052a051a1b0)) = box30328_29_gram536_run32 := by decide +kernel

private theorem box30328_29_gram536_run : box30328_29_gram526_right.bind (run row30328Orientation.signs 42 0x72b571a5a1b0b2a0a0b5b0a56072b052a051a1b0b2a0b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b271a051a1b0a0b571a5b0a5a172b052b271a05172b571a5a152b251725071502150) = box30328_29_gram536_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x72b571a5a1b0b2a0a0b5b0a56072b052a051a1b0b2a0b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b271a051a1b0a0b571a5b0a5a172b052b271a05172b571a5a152b251725071502150 box30328_29_gram536_run0_eq (box30328_29_gram536_run32_eq)

private def box30328_29_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram536_run32 0 0 0 7 (63077555366089) false).map Grid.toRows)
private def box30328_29_gram536_left : Option (Grid 12) := box30328_29_gram536_leftRows.map Grid.ofRows
private theorem box30328_29_gram536_left_eq : splitChild? row30328Orientation.signs box30328_29_gram536_run32 0 0 0 7 (63077555366089) false = box30328_29_gram536_left := by decide +kernel

private def box30328_29_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram536_run32 0 0 0 7 (63077555366089) true).map Grid.toRows)
private def box30328_29_gram536_right : Option (Grid 12) := box30328_29_gram536_rightRows.map Grid.ofRows
private theorem box30328_29_gram536_right_eq : splitChild? row30328Orientation.signs box30328_29_gram536_run32 0 0 0 7 (63077555366089) true = box30328_29_gram536_right := by decide +kernel

private def box30328_29_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram536_left.bind (run row30328Orientation.signs 1 0xb052))).map Grid.toRows)
private def box30328_29_gram537_run0 : Option (Grid 12) := box30328_29_gram537_run0Rows.map Grid.ofRows
private theorem box30328_29_gram537_run0_eq : (box30328_29_gram536_left.bind (run row30328Orientation.signs 1 0xb052)) = box30328_29_gram537_run0 := by decide +kernel

private theorem box30328_29_gram537_run : box30328_29_gram536_left.bind (run row30328Orientation.signs 1 0xb052) = box30328_29_gram537_run0 :=
  box30328_29_gram537_run0_eq

private def box30328_29_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram537_run0 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram537_left : Option (Grid 12) := box30328_29_gram537_leftRows.map Grid.ofRows
private theorem box30328_29_gram537_left_eq : splitChild? row30328Orientation.signs box30328_29_gram537_run0 0 0 5 7 (-159402334219390) false = box30328_29_gram537_left := by decide +kernel

private def box30328_29_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram537_run0 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram537_right : Option (Grid 12) := box30328_29_gram537_rightRows.map Grid.ofRows
private theorem box30328_29_gram537_right_eq : splitChild? row30328Orientation.signs box30328_29_gram537_run0 0 0 5 7 (-159402334219390) true = box30328_29_gram537_right := by decide +kernel

private def box30328_29_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram537_left.bind (run row30328Orientation.signs 32 0x61a991849872a1729172817261728732a6b0321081b782b621758673825397a2b0a2a05163703170312063b892a6a2b572b5a0b5b3a571a5ba75b275a175b075867382738753a67263726072b352b2715370327072507150))).map Grid.toRows)
private def box30328_29_gram538_run0 : Option (Grid 12) := box30328_29_gram538_run0Rows.map Grid.ofRows
private theorem box30328_29_gram538_run0_eq : (box30328_29_gram537_left.bind (run row30328Orientation.signs 32 0x61a991849872a1729172817261728732a6b0321081b782b621758673825397a2b0a2a05163703170312063b892a6a2b572b5a0b5b3a571a5ba75b275a175b075867382738753a67263726072b352b2715370327072507150)) = box30328_29_gram538_run0 := by decide +kernel

private def box30328_29_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram538_run0.bind (run row30328Orientation.signs 12 0x61a991849872a1729172817261728732a6b0321081b782b6))).map Grid.toRows)
private def box30328_29_gram538_run32 : Option (Grid 12) := box30328_29_gram538_run32Rows.map Grid.ofRows
private theorem box30328_29_gram538_run32_eq : (box30328_29_gram538_run0.bind (run row30328Orientation.signs 12 0x61a991849872a1729172817261728732a6b0321081b782b6)) = box30328_29_gram538_run32 := by decide +kernel

private theorem box30328_29_gram538_run : box30328_29_gram537_left.bind (run row30328Orientation.signs 44 0x61a991849872a1729172817261728732a6b0321081b782b621758673825397a2b0a2a05163703170312063b892a6a2b572b5a0b5b3a571a5ba75b275a175b075867382738753a67263726072b352b2715370327072507150) = box30328_29_gram538_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x61a991849872a1729172817261728732a6b0321081b782b621758673825397a2b0a2a05163703170312063b892a6a2b572b5a0b5b3a571a5ba75b275a175b075867382738753a67263726072b352b2715370327072507150 box30328_29_gram538_run0_eq (box30328_29_gram538_run32_eq)

def box30328_29_gram538 : Tree 12 := .close 44 0x61a991849872a1729172817261728732a6b0321081b782b621758673825397a2b0a2a05163703170312063b892a6a2b572b5a0b5b3a571a5ba75b275a175b075867382738753a67263726072b352b2715370327072507150
private theorem box30328_29_gram538_checked : box30328_29_gram538.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram537_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram538_run (by decide +kernel)

private def box30328_29_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram537_right.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a082a063b8b3a782b6a2b5b1a58673b052a051a1b0b2a0a3706370b31063b8b3a73172a0726072b052b271b071a0518670b370a370317071207210a2b5b1a5b275a1752175a853a3726372a07260727152b052b271b0717251a051a1b03270217071207210a8b7a2b572b5a0b5b1a571a5b0a5ba7580738753b052a1b0b2a05370))).map Grid.toRows)
private def box30328_29_gram539_run0 : Option (Grid 12) := box30328_29_gram539_run0Rows.map Grid.ofRows
private theorem box30328_29_gram539_run0_eq : (box30328_29_gram537_right.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a082a063b8b3a782b6a2b5b1a58673b052a051a1b0b2a0a3706370b31063b8b3a73172a0726072b052b271b071a0518670b370a370317071207210a2b5b1a5b275a1752175a853a3726372a07260727152b052b271b0717251a051a1b03270217071207210a8b7a2b572b5a0b5b1a571a5b0a5ba7580738753b052a1b0b2a05370)) = box30328_29_gram539_run0 := by decide +kernel

private def box30328_29_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram539_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a082a063b8b3a782b6a2b5b1a58673b052a051a1b0b2a0a3706370b31063b8b3a73172a0726072b052b271b071a0518670b370a370317071207210a2b5b1a5b275))).map Grid.toRows)
private def box30328_29_gram539_run32 : Option (Grid 12) := box30328_29_gram539_run32Rows.map Grid.ofRows
private theorem box30328_29_gram539_run32_eq : (box30328_29_gram539_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a082a063b8b3a782b6a2b5b1a58673b052a051a1b0b2a0a3706370b31063b8b3a73172a0726072b052b271b071a0518670b370a370317071207210a2b5b1a5b275)) = box30328_29_gram539_run32 := by decide +kernel

private def box30328_29_gram539_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram539_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a0))).map Grid.toRows)
private def box30328_29_gram539_run64 : Option (Grid 12) := box30328_29_gram539_run64Rows.map Grid.ofRows
private theorem box30328_29_gram539_run64_eq : (box30328_29_gram539_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a0)) = box30328_29_gram539_run64 := by decide +kernel

private def box30328_29_gram539_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram539_run64.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170))).map Grid.toRows)
private def box30328_29_gram539_run96 : Option (Grid 12) := box30328_29_gram539_run96Rows.map Grid.ofRows
private theorem box30328_29_gram539_run96_eq : (box30328_29_gram539_run64.bind (run row30328Orientation.signs 32 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170)) = box30328_29_gram539_run96 := by decide +kernel

private def box30328_29_gram539_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram539_run96.bind (run row30328Orientation.signs 30 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052))).map Grid.toRows)
private def box30328_29_gram539_run128 : Option (Grid 12) := box30328_29_gram539_run128Rows.map Grid.ofRows
private theorem box30328_29_gram539_run128_eq : (box30328_29_gram539_run96.bind (run row30328Orientation.signs 30 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052)) = box30328_29_gram539_run128 := by decide +kernel

private theorem box30328_29_gram539_run : box30328_29_gram537_right.bind (run row30328Orientation.signs 158 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a082a063b8b3a782b6a2b5b1a58673b052a051a1b0b2a0a3706370b31063b8b3a73172a0726072b052b271b071a0518670b370a370317071207210a2b5b1a5b275a1752175a853a3726372a07260727152b052b271b0717251a051a1b03270217071207210a8b7a2b572b5a0b5b1a571a5b0a5ba7580738753b052a1b0b2a05370) = box30328_29_gram539_run128 :=
  run_from_eq row30328Orientation.signs 32 126 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a082a063b8b3a782b6a2b5b1a58673b052a051a1b0b2a0a3706370b31063b8b3a73172a0726072b052b271b071a0518670b370a370317071207210a2b5b1a5b275a1752175a853a3726372a07260727152b052b271b0717251a051a1b03270217071207210a8b7a2b572b5a0b5b1a571a5b0a5ba7580738753b052a1b0b2a05370 box30328_29_gram539_run0_eq (run_from_eq row30328Orientation.signs 32 94 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a082a063b8b3a782b6a2b5b1a58673b052a051a1b0b2a0a3706370b31063b8b3a73172a0726072b052b271b071a0518670b370a370317071207210a2b5b1a5b275 box30328_29_gram539_run32_eq (run_from_eq row30328Orientation.signs 32 62 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a0 box30328_29_gram539_run64_eq (run_from_eq row30328Orientation.signs 32 30 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170 box30328_29_gram539_run96_eq (box30328_29_gram539_run128_eq))))

private def box30328_29_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram539_run128 0 0 0 5 (203704349958797) false).map Grid.toRows)
private def box30328_29_gram539_left : Option (Grid 12) := box30328_29_gram539_leftRows.map Grid.ofRows
private theorem box30328_29_gram539_left_eq : splitChild? row30328Orientation.signs box30328_29_gram539_run128 0 0 0 5 (203704349958797) false = box30328_29_gram539_left := by decide +kernel

private def box30328_29_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram539_run128 0 0 0 5 (203704349958797) true).map Grid.toRows)
private def box30328_29_gram539_right : Option (Grid 12) := box30328_29_gram539_rightRows.map Grid.ofRows
private theorem box30328_29_gram539_right_eq : splitChild? row30328Orientation.signs box30328_29_gram539_run128 0 0 0 5 (203704349958797) true = box30328_29_gram539_right := by decide +kernel

private def box30328_29_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram539_left.bind (run row30328Orientation.signs 15 0x9184987291728172873232108194327031707120721031b7917271522150))).map Grid.toRows)
private def box30328_29_gram540_run0 : Option (Grid 12) := box30328_29_gram540_run0Rows.map Grid.ofRows
private theorem box30328_29_gram540_run0_eq : (box30328_29_gram539_left.bind (run row30328Orientation.signs 15 0x9184987291728172873232108194327031707120721031b7917271522150)) = box30328_29_gram540_run0 := by decide +kernel

private theorem box30328_29_gram540_run : box30328_29_gram539_left.bind (run row30328Orientation.signs 15 0x9184987291728172873232108194327031707120721031b7917271522150) = box30328_29_gram540_run0 :=
  box30328_29_gram540_run0_eq

def box30328_29_gram540 : Tree 12 := .close 15 0x9184987291728172873232108194327031707120721031b7917271522150
private theorem box30328_29_gram540_checked : box30328_29_gram540.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram539_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram540_run (by decide +kernel)

private def box30328_29_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram539_right.bind (run row30328Orientation.signs 32 0x987198418730813081949184807397a287a280a29872917281727152a832873292717251a051a821a37032703170873082b6a2b58194867380738753825397a280a2a1729172a0727152b2717251a051a1b071b06370537032702150))).map Grid.toRows)
private def box30328_29_gram541_run0 : Option (Grid 12) := box30328_29_gram541_run0Rows.map Grid.ofRows
private theorem box30328_29_gram541_run0_eq : (box30328_29_gram539_right.bind (run row30328Orientation.signs 32 0x987198418730813081949184807397a287a280a29872917281727152a832873292717251a051a821a37032703170873082b6a2b58194867380738753825397a280a2a1729172a0727152b2717251a051a1b071b06370537032702150)) = box30328_29_gram541_run0 := by decide +kernel

private def box30328_29_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram541_run0.bind (run row30328Orientation.signs 14 0x987198418730813081949184807397a287a280a29872917281727152))).map Grid.toRows)
private def box30328_29_gram541_run32 : Option (Grid 12) := box30328_29_gram541_run32Rows.map Grid.ofRows
private theorem box30328_29_gram541_run32_eq : (box30328_29_gram541_run0.bind (run row30328Orientation.signs 14 0x987198418730813081949184807397a287a280a29872917281727152)) = box30328_29_gram541_run32 := by decide +kernel

private theorem box30328_29_gram541_run : box30328_29_gram539_right.bind (run row30328Orientation.signs 46 0x987198418730813081949184807397a287a280a29872917281727152a832873292717251a051a821a37032703170873082b6a2b58194867380738753825397a280a2a1729172a0727152b2717251a051a1b071b06370537032702150) = box30328_29_gram541_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x987198418730813081949184807397a287a280a29872917281727152a832873292717251a051a821a37032703170873082b6a2b58194867380738753825397a280a2a1729172a0727152b2717251a051a1b071b06370537032702150 box30328_29_gram541_run0_eq (box30328_29_gram541_run32_eq)

def box30328_29_gram541 : Tree 12 := .close 46 0x987198418730813081949184807397a287a280a29872917281727152a832873292717251a051a821a37032703170873082b6a2b58194867380738753825397a280a2a1729172a0727152b2717251a051a1b071b06370537032702150
private theorem box30328_29_gram541_checked : box30328_29_gram541.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram539_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram541_run (by decide +kernel)

def box30328_29_gram539 : Tree 12 := .split 158 0x63b8a8b7b3a782b6a2b58673a8538253a0726072b05287b0b2a072a0a370637032708730b310531063b831b7b3a78673807397a280a2a0726072b052b071a05187b0a1b071b0b2a072a0a370a8b782b692a6a2b5b1a58673a853825380a2a672a072b052b071a05187b0a1b071b0b2a072a0b07182a0637032703170b310531063b8a8b731b7b3a782b6a2b5b1a58673807380a2a0726072b052b071a05187b0a1b071b0b2a082a072a0a370b31080a2a072b052b071a051a1b0b2a082a063b8b3a782b6a2b5b1a58673b052a051a1b0b2a0a3706370b31063b8b3a73172a0726072b052b271b071a0518670b370a370317071207210a2b5b1a5b275a1752175a853a3726372a07260727152b052b271b0717251a051a1b03270217071207210a8b7a2b572b5a0b5b1a571a5b0a5ba7580738753b052a1b0b2a05370 0 5 (203704349958797) box30328_29_gram540 box30328_29_gram541
private theorem box30328_29_gram539_checked : box30328_29_gram539.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram537_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram539_run box30328_29_gram539_left_eq box30328_29_gram539_right_eq box30328_29_gram540_checked box30328_29_gram541_checked

def box30328_29_gram537 : Tree 12 := .split 1 0xb052 5 7 (-159402334219390) box30328_29_gram538 box30328_29_gram539
private theorem box30328_29_gram537_checked : box30328_29_gram537.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram536_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram537_run box30328_29_gram537_left_eq box30328_29_gram537_right_eq box30328_29_gram538_checked box30328_29_gram539_checked

private def box30328_29_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram536_right.bind (run row30328Orientation.signs 32 0x32808270327072608730763072308720632082b63285807360738753865382535382805285326532873063b882b6b3a532858673875382538052b310531063b882b6b1a5b0a586738253a172b352b052b271a05163703170312063b8a2b5b3a5b1a586738273875365726372a1726072b352b27163705370327072507150))).map Grid.toRows)
private def box30328_29_gram542_run0 : Option (Grid 12) := box30328_29_gram542_run0Rows.map Grid.ofRows
private theorem box30328_29_gram542_run0_eq : (box30328_29_gram536_right.bind (run row30328Orientation.signs 32 0x32808270327072608730763072308720632082b63285807360738753865382535382805285326532873063b882b6b3a532858673875382538052b310531063b882b6b1a5b0a586738253a172b352b052b271a05163703170312063b8a2b5b3a5b1a586738273875365726372a1726072b352b27163705370327072507150)) = box30328_29_gram542_run0 := by decide +kernel

private def box30328_29_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram542_run0.bind (run row30328Orientation.signs 31 0x32808270327072608730763072308720632082b63285807360738753865382535382805285326532873063b882b6b3a532858673875382538052b3105310))).map Grid.toRows)
private def box30328_29_gram542_run32 : Option (Grid 12) := box30328_29_gram542_run32Rows.map Grid.ofRows
private theorem box30328_29_gram542_run32_eq : (box30328_29_gram542_run0.bind (run row30328Orientation.signs 31 0x32808270327072608730763072308720632082b63285807360738753865382535382805285326532873063b882b6b3a532858673875382538052b3105310)) = box30328_29_gram542_run32 := by decide +kernel

private theorem box30328_29_gram542_run : box30328_29_gram536_right.bind (run row30328Orientation.signs 63 0x32808270327072608730763072308720632082b63285807360738753865382535382805285326532873063b882b6b3a532858673875382538052b310531063b882b6b1a5b0a586738253a172b352b052b271a05163703170312063b8a2b5b3a5b1a586738273875365726372a1726072b352b27163705370327072507150) = box30328_29_gram542_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x32808270327072608730763072308720632082b63285807360738753865382535382805285326532873063b882b6b3a532858673875382538052b310531063b882b6b1a5b0a586738253a172b352b052b271a05163703170312063b8a2b5b3a5b1a586738273875365726372a1726072b352b27163705370327072507150 box30328_29_gram542_run0_eq (box30328_29_gram542_run32_eq)

def box30328_29_gram542 : Tree 12 := .close 63 0x32808270327072608730763072308720632082b63285807360738753865382535382805285326532873063b882b6b3a532858673875382538052b310531063b882b6b1a5b0a586738253a172b352b052b271a05163703170312063b8a2b5b3a5b1a586738273875365726372a1726072b352b27163705370327072507150
private theorem box30328_29_gram542_checked : box30328_29_gram542.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram536_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram542_run (by decide +kernel)

def box30328_29_gram536 : Tree 12 := .split 42 0x72b571a5a1b0b2a0a0b5b0a56072b052a051a1b0b2a0b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5a051a1b0b052b271a051a1b0a0b571a5b0a5a172b052b271a05172b571a5a152b251725071502150 0 7 (63077555366089) box30328_29_gram537 box30328_29_gram542
private theorem box30328_29_gram536_checked : box30328_29_gram536.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram526_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram536_run box30328_29_gram536_left_eq box30328_29_gram536_right_eq box30328_29_gram537_checked box30328_29_gram542_checked

def box30328_29_gram526 : Tree 12 := .split 2 0x6120ba75 0 5 (198079278175089) box30328_29_gram527 box30328_29_gram536
theorem box30328_29_gram526_checked : box30328_29_gram526.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram525_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram526_run box30328_29_gram526_left_eq box30328_29_gram526_right_eq box30328_29_gram527_checked box30328_29_gram536_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
