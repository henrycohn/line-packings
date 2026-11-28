module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram155_right.bind (run row36647Orientation.signs 6 0x425121a66194915442a69564))).map Grid.toRows)
private def box36647_12_gram197_run0 : Option (Grid 11) := box36647_12_gram197_run0Rows.map Grid.ofRows
private theorem box36647_12_gram197_run0_eq : (box36647_12_gram155_right.bind (run row36647Orientation.signs 6 0x425121a66194915442a69564)) = box36647_12_gram197_run0 := by decide +kernel

private theorem box36647_12_gram197_run : box36647_12_gram155_right.bind (run row36647Orientation.signs 6 0x425121a66194915442a69564) = box36647_12_gram197_run0 :=
  box36647_12_gram197_run0_eq

private def box36647_12_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram197_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram197_left : Option (Grid 11) := box36647_12_gram197_leftRows.map Grid.ofRows
private theorem box36647_12_gram197_left_eq : splitChild? row36647Orientation.signs box36647_12_gram197_run0 0 0 5 6 (75534551577465) false = box36647_12_gram197_left := by decide +kernel

private def box36647_12_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram197_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram197_right : Option (Grid 11) := box36647_12_gram197_rightRows.map Grid.ofRows
private theorem box36647_12_gram197_right_eq : splitChild? row36647Orientation.signs box36647_12_gram197_run0 0 0 5 6 (75534551577465) true = box36647_12_gram197_right := by decide +kernel

private def box36647_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram197_left.bind (run row36647Orientation.signs 4 0xa265426521656152))).map Grid.toRows)
private def box36647_12_gram198_run0 : Option (Grid 11) := box36647_12_gram198_run0Rows.map Grid.ofRows
private theorem box36647_12_gram198_run0_eq : (box36647_12_gram197_left.bind (run row36647Orientation.signs 4 0xa265426521656152)) = box36647_12_gram198_run0 := by decide +kernel

private theorem box36647_12_gram198_run : box36647_12_gram197_left.bind (run row36647Orientation.signs 4 0xa265426521656152) = box36647_12_gram198_run0 :=
  box36647_12_gram198_run0_eq

private def box36647_12_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram198_run0 0 0 4 5 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram198_left : Option (Grid 11) := box36647_12_gram198_leftRows.map Grid.ofRows
private theorem box36647_12_gram198_left_eq : splitChild? row36647Orientation.signs box36647_12_gram198_run0 0 0 4 5 (63107408756382) false = box36647_12_gram198_left := by decide +kernel

private def box36647_12_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram198_run0 0 0 4 5 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram198_right : Option (Grid 11) := box36647_12_gram198_rightRows.map Grid.ofRows
private theorem box36647_12_gram198_right_eq : splitChild? row36647Orientation.signs box36647_12_gram198_run0 0 0 4 5 (63107408756382) true = box36647_12_gram198_right := by decide +kernel

private def box36647_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram198_left.bind (run row36647Orientation.signs 8 0x72549154749240524051502186a492542154a462a452426595644251))).map Grid.toRows)
private def box36647_12_gram199_run0 : Option (Grid 11) := box36647_12_gram199_run0Rows.map Grid.ofRows
private theorem box36647_12_gram199_run0_eq : (box36647_12_gram198_left.bind (run row36647Orientation.signs 8 0x72549154749240524051502186a492542154a462a452426595644251)) = box36647_12_gram199_run0 := by decide +kernel

private def box36647_12_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram199_run0.bind (run row36647Orientation.signs 6 0x725491547492405240515021))).map Grid.toRows)
private def box36647_12_gram199_run8 : Option (Grid 11) := box36647_12_gram199_run8Rows.map Grid.ofRows
private theorem box36647_12_gram199_run8_eq : (box36647_12_gram199_run0.bind (run row36647Orientation.signs 6 0x725491547492405240515021)) = box36647_12_gram199_run8 := by decide +kernel

private theorem box36647_12_gram199_run : box36647_12_gram198_left.bind (run row36647Orientation.signs 14 0x72549154749240524051502186a492542154a462a452426595644251) = box36647_12_gram199_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x72549154749240524051502186a492542154a462a452426595644251 box36647_12_gram199_run0_eq (box36647_12_gram199_run8_eq)

private def box36647_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram199_run8 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram199_left : Option (Grid 11) := box36647_12_gram199_leftRows.map Grid.ofRows
private theorem box36647_12_gram199_left_eq : splitChild? row36647Orientation.signs box36647_12_gram199_run8 0 0 4 6 (-162524551325044) false = box36647_12_gram199_left := by decide +kernel

private def box36647_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram199_run8 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram199_right : Option (Grid 11) := box36647_12_gram199_rightRows.map Grid.ofRows
private theorem box36647_12_gram199_right_eq : splitChild? row36647Orientation.signs box36647_12_gram199_run8 0 0 4 6 (-162524551325044) true = box36647_12_gram199_right := by decide +kernel

private def box36647_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram199_left.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280929842904182a982a6a2658694a96498649264916472547492a46261526542))).map Grid.toRows)
private def box36647_12_gram200_run0 : Option (Grid 11) := box36647_12_gram200_run0Rows.map Grid.ofRows
private theorem box36647_12_gram200_run0_eq : (box36647_12_gram199_left.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280929842904182a982a6a2658694a96498649264916472547492a46261526542)) = box36647_12_gram200_run0 := by decide +kernel

private def box36647_12_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram200_run0.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280929842904182a982a6a2658694a964))).map Grid.toRows)
private def box36647_12_gram200_run8 : Option (Grid 11) := box36647_12_gram200_run8Rows.map Grid.ofRows
private theorem box36647_12_gram200_run8_eq : (box36647_12_gram200_run0.bind (run row36647Orientation.signs 8 0x721072547154705470838792749280929842904182a982a6a2658694a964)) = box36647_12_gram200_run8 := by decide +kernel

private def box36647_12_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram200_run8.bind (run row36647Orientation.signs 7 0x7210725471547054708387927492))).map Grid.toRows)
private def box36647_12_gram200_run16 : Option (Grid 11) := box36647_12_gram200_run16Rows.map Grid.ofRows
private theorem box36647_12_gram200_run16_eq : (box36647_12_gram200_run8.bind (run row36647Orientation.signs 7 0x7210725471547054708387927492)) = box36647_12_gram200_run16 := by decide +kernel

private theorem box36647_12_gram200_run : box36647_12_gram199_left.bind (run row36647Orientation.signs 23 0x721072547154705470838792749280929842904182a982a6a2658694a96498649264916472547492a46261526542) = box36647_12_gram200_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x721072547154705470838792749280929842904182a982a6a2658694a96498649264916472547492a46261526542 box36647_12_gram200_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x721072547154705470838792749280929842904182a982a6a2658694a964 box36647_12_gram200_run8_eq (box36647_12_gram200_run16_eq))

def box36647_12_gram200 : Tree 11 := .close 23 0x721072547154705470838792749280929842904182a982a6a2658694a96498649264916472547492a46261526542
private theorem box36647_12_gram200_checked : box36647_12_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram199_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram200_run (by decide +kernel)

private def box36647_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram199_right.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_12_gram201_run0 : Option (Grid 11) := box36647_12_gram201_run0Rows.map Grid.ofRows
private theorem box36647_12_gram201_run0_eq : (box36647_12_gram199_right.bind (run row36647Orientation.signs 1 0x5462)) = box36647_12_gram201_run0 := by decide +kernel

private theorem box36647_12_gram201_run : box36647_12_gram199_right.bind (run row36647Orientation.signs 1 0x5462) = box36647_12_gram201_run0 :=
  box36647_12_gram201_run0_eq

def box36647_12_gram201 : Tree 11 := .close 1 0x5462
private theorem box36647_12_gram201_checked : box36647_12_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram199_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram201_run (by decide +kernel)

def box36647_12_gram199 : Tree 11 := .split 14 0x72549154749240524051502186a492542154a462a452426595644251 4 6 (-162524551325044) box36647_12_gram200 box36647_12_gram201
private theorem box36647_12_gram199_checked : box36647_12_gram199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram198_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram199_run box36647_12_gram199_left_eq box36647_12_gram199_right_eq box36647_12_gram200_checked box36647_12_gram201_checked

private def box36647_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram198_right.bind (run row36647Orientation.signs 4 0x5462425154624251))).map Grid.toRows)
private def box36647_12_gram202_run0 : Option (Grid 11) := box36647_12_gram202_run0Rows.map Grid.ofRows
private theorem box36647_12_gram202_run0_eq : (box36647_12_gram198_right.bind (run row36647Orientation.signs 4 0x5462425154624251)) = box36647_12_gram202_run0 := by decide +kernel

private theorem box36647_12_gram202_run : box36647_12_gram198_right.bind (run row36647Orientation.signs 4 0x5462425154624251) = box36647_12_gram202_run0 :=
  box36647_12_gram202_run0_eq

def box36647_12_gram202 : Tree 11 := .close 4 0x5462425154624251
private theorem box36647_12_gram202_checked : box36647_12_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram198_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram202_run (by decide +kernel)

def box36647_12_gram198 : Tree 11 := .split 4 0xa265426521656152 4 5 (63107408756382) box36647_12_gram199 box36647_12_gram202
private theorem box36647_12_gram198_checked : box36647_12_gram198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram197_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram198_run box36647_12_gram198_left_eq box36647_12_gram198_right_eq box36647_12_gram199_checked box36647_12_gram202_checked

private def box36647_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram197_right.bind (run row36647Orientation.signs 7 0x6154546261526541426561546152))).map Grid.toRows)
private def box36647_12_gram203_run0 : Option (Grid 11) := box36647_12_gram203_run0Rows.map Grid.ofRows
private theorem box36647_12_gram203_run0_eq : (box36647_12_gram197_right.bind (run row36647Orientation.signs 7 0x6154546261526541426561546152)) = box36647_12_gram203_run0 := by decide +kernel

private theorem box36647_12_gram203_run : box36647_12_gram197_right.bind (run row36647Orientation.signs 7 0x6154546261526541426561546152) = box36647_12_gram203_run0 :=
  box36647_12_gram203_run0_eq

def box36647_12_gram203 : Tree 11 := .close 7 0x6154546261526541426561546152
private theorem box36647_12_gram203_checked : box36647_12_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram197_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram203_run (by decide +kernel)

def box36647_12_gram197 : Tree 11 := .split 6 0x425121a66194915442a69564 5 6 (75534551577465) box36647_12_gram198 box36647_12_gram203
theorem box36647_12_gram197_checked : box36647_12_gram197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram155_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram197_run box36647_12_gram197_left_eq box36647_12_gram197_right_eq box36647_12_gram198_checked box36647_12_gram203_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
