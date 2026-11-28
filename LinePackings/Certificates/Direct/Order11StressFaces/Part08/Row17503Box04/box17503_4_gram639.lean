module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram639_run : box17503_4_gram623_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram623_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram623_right

private def box17503_4_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram623_right 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram639_left : Option (Grid 11) := box17503_4_gram639_leftRows.map Grid.ofRows
private theorem box17503_4_gram639_left_eq : splitChild? row17503Orientation.signs box17503_4_gram623_right 0 0 1 8 (121934801418028) false = box17503_4_gram639_left := by decide +kernel

private def box17503_4_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram623_right 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram639_right : Option (Grid 11) := box17503_4_gram639_rightRows.map Grid.ofRows
private theorem box17503_4_gram639_right_eq : splitChild? row17503Orientation.signs box17503_4_gram623_right 0 0 1 8 (121934801418028) true = box17503_4_gram639_right := by decide +kernel

private def box17503_4_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram639_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram640_run0 : Option (Grid 11) := box17503_4_gram640_run0Rows.map Grid.ofRows
private theorem box17503_4_gram640_run0_eq : (box17503_4_gram639_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram640_run0 := by decide +kernel

private theorem box17503_4_gram640_run : box17503_4_gram639_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram640_run0 :=
  box17503_4_gram640_run0_eq

private def box17503_4_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram640_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram640_left : Option (Grid 11) := box17503_4_gram640_leftRows.map Grid.ofRows
private theorem box17503_4_gram640_left_eq : splitChild? row17503Orientation.signs box17503_4_gram640_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram640_left := by decide +kernel

private def box17503_4_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram640_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram640_right : Option (Grid 11) := box17503_4_gram640_rightRows.map Grid.ofRows
private theorem box17503_4_gram640_right_eq : splitChild? row17503Orientation.signs box17503_4_gram640_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram640_right := by decide +kernel

private def box17503_4_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram640_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_4_gram641_run0 : Option (Grid 11) := box17503_4_gram641_run0Rows.map Grid.ofRows
private theorem box17503_4_gram641_run0_eq : (box17503_4_gram640_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_4_gram641_run0 := by decide +kernel

private theorem box17503_4_gram641_run : box17503_4_gram640_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_4_gram641_run0 :=
  box17503_4_gram641_run0_eq

private def box17503_4_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram641_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram641_left : Option (Grid 11) := box17503_4_gram641_leftRows.map Grid.ofRows
private theorem box17503_4_gram641_left_eq : splitChild? row17503Orientation.signs box17503_4_gram641_run0 0 0 1 10 (157919275764189) false = box17503_4_gram641_left := by decide +kernel

private def box17503_4_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram641_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram641_right : Option (Grid 11) := box17503_4_gram641_rightRows.map Grid.ofRows
private theorem box17503_4_gram641_right_eq : splitChild? row17503Orientation.signs box17503_4_gram641_run0 0 0 1 10 (157919275764189) true = box17503_4_gram641_right := by decide +kernel

private def box17503_4_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram641_left.bind (run row17503Orientation.signs 8 0x9031938191a490626052a98150a891a454a1a981a081a03153a851a891a451a484a1a381))).map Grid.toRows)
private def box17503_4_gram642_run0 : Option (Grid 11) := box17503_4_gram642_run0Rows.map Grid.ofRows
private theorem box17503_4_gram642_run0_eq : (box17503_4_gram641_left.bind (run row17503Orientation.signs 8 0x9031938191a490626052a98150a891a454a1a981a081a03153a851a891a451a484a1a381)) = box17503_4_gram642_run0 := by decide +kernel

private def box17503_4_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram642_run0.bind (run row17503Orientation.signs 8 0x9031938191a490626052a98150a891a454a1a981))).map Grid.toRows)
private def box17503_4_gram642_run8 : Option (Grid 11) := box17503_4_gram642_run8Rows.map Grid.ofRows
private theorem box17503_4_gram642_run8_eq : (box17503_4_gram642_run0.bind (run row17503Orientation.signs 8 0x9031938191a490626052a98150a891a454a1a981)) = box17503_4_gram642_run8 := by decide +kernel

private def box17503_4_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram642_run8.bind (run row17503Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box17503_4_gram642_run16 : Option (Grid 11) := box17503_4_gram642_run16Rows.map Grid.ofRows
private theorem box17503_4_gram642_run16_eq : (box17503_4_gram642_run8.bind (run row17503Orientation.signs 2 0x90319381)) = box17503_4_gram642_run16 := by decide +kernel

private theorem box17503_4_gram642_run : box17503_4_gram641_left.bind (run row17503Orientation.signs 18 0x9031938191a490626052a98150a891a454a1a981a081a03153a851a891a451a484a1a381) = box17503_4_gram642_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9031938191a490626052a98150a891a454a1a981a081a03153a851a891a451a484a1a381 box17503_4_gram642_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9031938191a490626052a98150a891a454a1a981 box17503_4_gram642_run8_eq (box17503_4_gram642_run16_eq))

private def box17503_4_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram642_run16 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram642_left : Option (Grid 11) := box17503_4_gram642_leftRows.map Grid.ofRows
private theorem box17503_4_gram642_left_eq : splitChild? row17503Orientation.signs box17503_4_gram642_run16 0 0 1 8 (109529425110978) false = box17503_4_gram642_left := by decide +kernel

private def box17503_4_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram642_run16 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram642_right : Option (Grid 11) := box17503_4_gram642_rightRows.map Grid.ofRows
private theorem box17503_4_gram642_right_eq : splitChild? row17503Orientation.signs box17503_4_gram642_run16 0 0 1 8 (109529425110978) true = box17503_4_gram642_right := by decide +kernel

private def box17503_4_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram642_left.bind (run row17503Orientation.signs 8 0x321032a92198a2859285a94395439381438182a091802180a250215053a850a8918484a1a381a08190818031))).map Grid.toRows)
private def box17503_4_gram643_run0 : Option (Grid 11) := box17503_4_gram643_run0Rows.map Grid.ofRows
private theorem box17503_4_gram643_run0_eq : (box17503_4_gram642_left.bind (run row17503Orientation.signs 8 0x321032a92198a2859285a94395439381438182a091802180a250215053a850a8918484a1a381a08190818031)) = box17503_4_gram643_run0 := by decide +kernel

private def box17503_4_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram643_run0.bind (run row17503Orientation.signs 8 0x321032a92198a2859285a94395439381438182a091802180a2502150))).map Grid.toRows)
private def box17503_4_gram643_run8 : Option (Grid 11) := box17503_4_gram643_run8Rows.map Grid.ofRows
private theorem box17503_4_gram643_run8_eq : (box17503_4_gram643_run0.bind (run row17503Orientation.signs 8 0x321032a92198a2859285a94395439381438182a091802180a2502150)) = box17503_4_gram643_run8 := by decide +kernel

private def box17503_4_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram643_run8.bind (run row17503Orientation.signs 6 0x321032a92198a2859285a943))).map Grid.toRows)
private def box17503_4_gram643_run16 : Option (Grid 11) := box17503_4_gram643_run16Rows.map Grid.ofRows
private theorem box17503_4_gram643_run16_eq : (box17503_4_gram643_run8.bind (run row17503Orientation.signs 6 0x321032a92198a2859285a943)) = box17503_4_gram643_run16 := by decide +kernel

private theorem box17503_4_gram643_run : box17503_4_gram642_left.bind (run row17503Orientation.signs 22 0x321032a92198a2859285a94395439381438182a091802180a250215053a850a8918484a1a381a08190818031) = box17503_4_gram643_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a92198a2859285a94395439381438182a091802180a250215053a850a8918484a1a381a08190818031 box17503_4_gram643_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a92198a2859285a94395439381438182a091802180a2502150 box17503_4_gram643_run8_eq (box17503_4_gram643_run16_eq))

def box17503_4_gram643 : Tree 11 := .close 22 0x321032a92198a2859285a94395439381438182a091802180a250215053a850a8918484a1a381a08190818031
private theorem box17503_4_gram643_checked : box17503_4_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram642_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram643_run (by decide +kernel)

private def box17503_4_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram642_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram644_run0 : Option (Grid 11) := box17503_4_gram644_run0Rows.map Grid.ofRows
private theorem box17503_4_gram644_run0_eq : (box17503_4_gram642_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031)) = box17503_4_gram644_run0 := by decide +kernel

private def box17503_4_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram644_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8))).map Grid.toRows)
private def box17503_4_gram644_run8 : Option (Grid 11) := box17503_4_gram644_run8Rows.map Grid.ofRows
private theorem box17503_4_gram644_run8_eq : (box17503_4_gram644_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8)) = box17503_4_gram644_run8 := by decide +kernel

private def box17503_4_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram644_run8.bind (run row17503Orientation.signs 5 0x321032a921a9a28591a4))).map Grid.toRows)
private def box17503_4_gram644_run16 : Option (Grid 11) := box17503_4_gram644_run16Rows.map Grid.ofRows
private theorem box17503_4_gram644_run16_eq : (box17503_4_gram644_run8.bind (run row17503Orientation.signs 5 0x321032a921a9a28591a4)) = box17503_4_gram644_run16 := by decide +kernel

private theorem box17503_4_gram644_run : box17503_4_gram642_right.bind (run row17503Orientation.signs 21 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031) = box17503_4_gram644_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031 box17503_4_gram644_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8 box17503_4_gram644_run8_eq (box17503_4_gram644_run16_eq))

def box17503_4_gram644 : Tree 11 := .close 21 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031
private theorem box17503_4_gram644_checked : box17503_4_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram642_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram644_run (by decide +kernel)

def box17503_4_gram642 : Tree 11 := .split 18 0x9031938191a490626052a98150a891a454a1a981a081a03153a851a891a451a484a1a381 1 8 (109529425110978) box17503_4_gram643 box17503_4_gram644
private theorem box17503_4_gram642_checked : box17503_4_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram641_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram642_run box17503_4_gram642_left_eq box17503_4_gram642_right_eq box17503_4_gram643_checked box17503_4_gram644_checked

private def box17503_4_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram641_right.bind (run row17503Orientation.signs 6 0x91a453a891a884a1a981a381))).map Grid.toRows)
private def box17503_4_gram645_run0 : Option (Grid 11) := box17503_4_gram645_run0Rows.map Grid.ofRows
private theorem box17503_4_gram645_run0_eq : (box17503_4_gram641_right.bind (run row17503Orientation.signs 6 0x91a453a891a884a1a981a381)) = box17503_4_gram645_run0 := by decide +kernel

private theorem box17503_4_gram645_run : box17503_4_gram641_right.bind (run row17503Orientation.signs 6 0x91a453a891a884a1a981a381) = box17503_4_gram645_run0 :=
  box17503_4_gram645_run0_eq

private def box17503_4_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram645_run0 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram645_left : Option (Grid 11) := box17503_4_gram645_leftRows.map Grid.ofRows
private theorem box17503_4_gram645_left_eq : splitChild? row17503Orientation.signs box17503_4_gram645_run0 0 0 1 8 (109529425110978) false = box17503_4_gram645_left := by decide +kernel

private def box17503_4_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram645_run0 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram645_right : Option (Grid 11) := box17503_4_gram645_rightRows.map Grid.ofRows
private theorem box17503_4_gram645_right_eq : splitChild? row17503Orientation.signs box17503_4_gram645_run0 0 0 1 8 (109529425110978) true = box17503_4_gram645_right := by decide +kernel

private def box17503_4_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram645_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a851a484a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram646_run0 : Option (Grid 11) := box17503_4_gram646_run0Rows.map Grid.ofRows
private theorem box17503_4_gram646_run0_eq : (box17503_4_gram645_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a851a484a1a381a0818031)) = box17503_4_gram646_run0 := by decide +kernel

private def box17503_4_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram646_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a2502150))).map Grid.toRows)
private def box17503_4_gram646_run8 : Option (Grid 11) := box17503_4_gram646_run8Rows.map Grid.ofRows
private theorem box17503_4_gram646_run8_eq : (box17503_4_gram646_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a2502150)) = box17503_4_gram646_run8 := by decide +kernel

private def box17503_4_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram646_run8.bind (run row17503Orientation.signs 7 0x321032a92198a285928591a4a943))).map Grid.toRows)
private def box17503_4_gram646_run16 : Option (Grid 11) := box17503_4_gram646_run16Rows.map Grid.ofRows
private theorem box17503_4_gram646_run16_eq : (box17503_4_gram646_run8.bind (run row17503Orientation.signs 7 0x321032a92198a285928591a4a943)) = box17503_4_gram646_run16 := by decide +kernel

private theorem box17503_4_gram646_run : box17503_4_gram645_left.bind (run row17503Orientation.signs 23 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a851a484a1a381a0818031) = box17503_4_gram646_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a851a484a1a381a0818031 box17503_4_gram646_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a92198a285928591a4a943954354a19381438182a02180a2502150 box17503_4_gram646_run8_eq (box17503_4_gram646_run16_eq))

def box17503_4_gram646 : Tree 11 := .close 23 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a851a850a851a484a1a381a0818031
private theorem box17503_4_gram646_checked : box17503_4_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram645_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram646_run (by decide +kernel)

private def box17503_4_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram645_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943938182a02180a250215091a850a85198a98591a495a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram647_run0 : Option (Grid 11) := box17503_4_gram647_run0Rows.map Grid.ofRows
private theorem box17503_4_gram647_run0_eq : (box17503_4_gram645_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943938182a02180a250215091a850a85198a98591a495a3a943a38193814381a0818031)) = box17503_4_gram647_run0 := by decide +kernel

private def box17503_4_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram647_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943938182a02180a250215091a850a85198a985))).map Grid.toRows)
private def box17503_4_gram647_run8 : Option (Grid 11) := box17503_4_gram647_run8Rows.map Grid.ofRows
private theorem box17503_4_gram647_run8_eq : (box17503_4_gram647_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943938182a02180a250215091a850a85198a985)) = box17503_4_gram647_run8 := by decide +kernel

private def box17503_4_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram647_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a28591a4a9439381))).map Grid.toRows)
private def box17503_4_gram647_run16 : Option (Grid 11) := box17503_4_gram647_run16Rows.map Grid.ofRows
private theorem box17503_4_gram647_run16_eq : (box17503_4_gram647_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a28591a4a9439381)) = box17503_4_gram647_run16 := by decide +kernel

private theorem box17503_4_gram647_run : box17503_4_gram645_right.bind (run row17503Orientation.signs 23 0x321032a921a9a28591a4a943938182a02180a250215091a850a85198a98591a495a3a943a38193814381a0818031) = box17503_4_gram647_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a9a28591a4a943938182a02180a250215091a850a85198a98591a495a3a943a38193814381a0818031 box17503_4_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9a28591a4a943938182a02180a250215091a850a85198a985 box17503_4_gram647_run8_eq (box17503_4_gram647_run16_eq))

def box17503_4_gram647 : Tree 11 := .close 23 0x321032a921a9a28591a4a943938182a02180a250215091a850a85198a98591a495a3a943a38193814381a0818031
private theorem box17503_4_gram647_checked : box17503_4_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram645_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram647_run (by decide +kernel)

def box17503_4_gram645 : Tree 11 := .split 6 0x91a453a891a884a1a981a381 1 8 (109529425110978) box17503_4_gram646 box17503_4_gram647
private theorem box17503_4_gram645_checked : box17503_4_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram641_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram645_run box17503_4_gram645_left_eq box17503_4_gram645_right_eq box17503_4_gram646_checked box17503_4_gram647_checked

def box17503_4_gram641 : Tree 11 := .split 1 0x82a5 1 10 (157919275764189) box17503_4_gram642 box17503_4_gram645
private theorem box17503_4_gram641_checked : box17503_4_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram640_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram641_run box17503_4_gram641_left_eq box17503_4_gram641_right_eq box17503_4_gram642_checked box17503_4_gram645_checked

private theorem box17503_4_gram648_run : box17503_4_gram640_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram640_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram640_right

private def box17503_4_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram640_right 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram648_left : Option (Grid 11) := box17503_4_gram648_leftRows.map Grid.ofRows
private theorem box17503_4_gram648_left_eq : splitChild? row17503Orientation.signs box17503_4_gram640_right 0 0 1 10 (157919275764189) false = box17503_4_gram648_left := by decide +kernel

private def box17503_4_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram640_right 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram648_right : Option (Grid 11) := box17503_4_gram648_rightRows.map Grid.ofRows
private theorem box17503_4_gram648_right_eq : splitChild? row17503Orientation.signs box17503_4_gram640_right 0 0 1 10 (157919275764189) true = box17503_4_gram648_right := by decide +kernel

private def box17503_4_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram648_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062605254a1a981938143814081a25153a851a850a891a451a484a1a381a081a041))).map Grid.toRows)
private def box17503_4_gram649_run0 : Option (Grid 11) := box17503_4_gram649_run0Rows.map Grid.ofRows
private theorem box17503_4_gram649_run0_eq : (box17503_4_gram648_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062605254a1a981938143814081a25153a851a850a891a451a484a1a381a081a041)) = box17503_4_gram649_run0 := by decide +kernel

private def box17503_4_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram649_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062605254a1a981938143814081a25153a8))).map Grid.toRows)
private def box17503_4_gram649_run8 : Option (Grid 11) := box17503_4_gram649_run8Rows.map Grid.ofRows
private theorem box17503_4_gram649_run8_eq : (box17503_4_gram649_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062605254a1a981938143814081a25153a8)) = box17503_4_gram649_run8 := by decide +kernel

private def box17503_4_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram649_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062))).map Grid.toRows)
private def box17503_4_gram649_run16 : Option (Grid 11) := box17503_4_gram649_run16Rows.map Grid.ofRows
private theorem box17503_4_gram649_run16_eq : (box17503_4_gram649_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062)) = box17503_4_gram649_run16 := by decide +kernel

private def box17503_4_gram649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram649_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285908182a0))).map Grid.toRows)
private def box17503_4_gram649_run24 : Option (Grid 11) := box17503_4_gram649_run24Rows.map Grid.ofRows
private theorem box17503_4_gram649_run24_eq : (box17503_4_gram649_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a920a2859285908182a0)) = box17503_4_gram649_run24 := by decide +kernel

private def box17503_4_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram649_run24.bind (run row17503Orientation.signs 3 0x809490a29052))).map Grid.toRows)
private def box17503_4_gram649_run32 : Option (Grid 11) := box17503_4_gram649_run32Rows.map Grid.ofRows
private theorem box17503_4_gram649_run32_eq : (box17503_4_gram649_run24.bind (run row17503Orientation.signs 3 0x809490a29052)) = box17503_4_gram649_run32 := by decide +kernel

private theorem box17503_4_gram649_run : box17503_4_gram648_left.bind (run row17503Orientation.signs 35 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062605254a1a981938143814081a25153a851a850a891a451a484a1a381a081a041) = box17503_4_gram649_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062605254a1a981938143814081a25153a851a850a891a451a484a1a381a081a041 box17503_4_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062605254a1a981938143814081a25153a8 box17503_4_gram649_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062 box17503_4_gram649_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x809490a2905292a121a0a980a920a2859285908182a0 box17503_4_gram649_run24_eq (box17503_4_gram649_run32_eq))))

def box17503_4_gram649 : Tree 11 := .close 35 0x809490a2905292a121a0a980a920a2859285908182a0a2859084904184a082a091a495439062605254a1a981938143814081a25153a851a850a891a451a484a1a381a081a041
private theorem box17503_4_gram649_checked : box17503_4_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram648_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram649_run (by decide +kernel)

private def box17503_4_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram648_right.bind (run row17503Orientation.signs 8 0x9031938191a4a98191a49062605254a1a98153a851a850a891a451a484a1a081a371))).map Grid.toRows)
private def box17503_4_gram650_run0 : Option (Grid 11) := box17503_4_gram650_run0Rows.map Grid.ofRows
private theorem box17503_4_gram650_run0_eq : (box17503_4_gram648_right.bind (run row17503Orientation.signs 8 0x9031938191a4a98191a49062605254a1a98153a851a850a891a451a484a1a081a371)) = box17503_4_gram650_run0 := by decide +kernel

private def box17503_4_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram650_run0.bind (run row17503Orientation.signs 8 0x9031938191a4a98191a49062605254a1a981))).map Grid.toRows)
private def box17503_4_gram650_run8 : Option (Grid 11) := box17503_4_gram650_run8Rows.map Grid.ofRows
private theorem box17503_4_gram650_run8_eq : (box17503_4_gram650_run0.bind (run row17503Orientation.signs 8 0x9031938191a4a98191a49062605254a1a981)) = box17503_4_gram650_run8 := by decide +kernel

private def box17503_4_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram650_run8.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_4_gram650_run16 : Option (Grid 11) := box17503_4_gram650_run16Rows.map Grid.ofRows
private theorem box17503_4_gram650_run16_eq : (box17503_4_gram650_run8.bind (run row17503Orientation.signs 1 0x9031)) = box17503_4_gram650_run16 := by decide +kernel

private theorem box17503_4_gram650_run : box17503_4_gram648_right.bind (run row17503Orientation.signs 17 0x9031938191a4a98191a49062605254a1a98153a851a850a891a451a484a1a081a371) = box17503_4_gram650_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9031938191a4a98191a49062605254a1a98153a851a850a891a451a484a1a081a371 box17503_4_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9031938191a4a98191a49062605254a1a981 box17503_4_gram650_run8_eq (box17503_4_gram650_run16_eq))

private def box17503_4_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram650_run16 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram650_left : Option (Grid 11) := box17503_4_gram650_leftRows.map Grid.ofRows
private theorem box17503_4_gram650_left_eq : splitChild? row17503Orientation.signs box17503_4_gram650_run16 0 0 1 8 (109529425110978) false = box17503_4_gram650_left := by decide +kernel

private def box17503_4_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram650_run16 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram650_right : Option (Grid 11) := box17503_4_gram650_rightRows.map Grid.ofRows
private theorem box17503_4_gram650_right_eq : splitChild? row17503Orientation.signs box17503_4_gram650_run16 0 0 1 8 (109529425110978) true = box17503_4_gram650_right := by decide +kernel

private def box17503_4_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram650_left.bind (run row17503Orientation.signs 8 0x321032a92198a2859285a943954354a19381438182a09180a250215051a850a8918484a1a381a08190818031))).map Grid.toRows)
private def box17503_4_gram651_run0 : Option (Grid 11) := box17503_4_gram651_run0Rows.map Grid.ofRows
private theorem box17503_4_gram651_run0_eq : (box17503_4_gram650_left.bind (run row17503Orientation.signs 8 0x321032a92198a2859285a943954354a19381438182a09180a250215051a850a8918484a1a381a08190818031)) = box17503_4_gram651_run0 := by decide +kernel

private def box17503_4_gram651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram651_run0.bind (run row17503Orientation.signs 8 0x321032a92198a2859285a943954354a19381438182a09180a2502150))).map Grid.toRows)
private def box17503_4_gram651_run8 : Option (Grid 11) := box17503_4_gram651_run8Rows.map Grid.ofRows
private theorem box17503_4_gram651_run8_eq : (box17503_4_gram651_run0.bind (run row17503Orientation.signs 8 0x321032a92198a2859285a943954354a19381438182a09180a2502150)) = box17503_4_gram651_run8 := by decide +kernel

private def box17503_4_gram651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram651_run8.bind (run row17503Orientation.signs 6 0x321032a92198a2859285a943))).map Grid.toRows)
private def box17503_4_gram651_run16 : Option (Grid 11) := box17503_4_gram651_run16Rows.map Grid.ofRows
private theorem box17503_4_gram651_run16_eq : (box17503_4_gram651_run8.bind (run row17503Orientation.signs 6 0x321032a92198a2859285a943)) = box17503_4_gram651_run16 := by decide +kernel

private theorem box17503_4_gram651_run : box17503_4_gram650_left.bind (run row17503Orientation.signs 22 0x321032a92198a2859285a943954354a19381438182a09180a250215051a850a8918484a1a381a08190818031) = box17503_4_gram651_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a92198a2859285a943954354a19381438182a09180a250215051a850a8918484a1a381a08190818031 box17503_4_gram651_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a92198a2859285a943954354a19381438182a09180a2502150 box17503_4_gram651_run8_eq (box17503_4_gram651_run16_eq))

def box17503_4_gram651 : Tree 11 := .close 22 0x321032a92198a2859285a943954354a19381438182a09180a250215051a850a8918484a1a381a08190818031
private theorem box17503_4_gram651_checked : box17503_4_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram650_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram651_run (by decide +kernel)

private def box17503_4_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram650_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram652_run0 : Option (Grid 11) := box17503_4_gram652_run0Rows.map Grid.ofRows
private theorem box17503_4_gram652_run0_eq : (box17503_4_gram650_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031)) = box17503_4_gram652_run0 := by decide +kernel

private def box17503_4_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram652_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8))).map Grid.toRows)
private def box17503_4_gram652_run8 : Option (Grid 11) := box17503_4_gram652_run8Rows.map Grid.ofRows
private theorem box17503_4_gram652_run8_eq : (box17503_4_gram652_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8)) = box17503_4_gram652_run8 := by decide +kernel

private def box17503_4_gram652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram652_run8.bind (run row17503Orientation.signs 5 0x321032a921a9a28591a4))).map Grid.toRows)
private def box17503_4_gram652_run16 : Option (Grid 11) := box17503_4_gram652_run16Rows.map Grid.ofRows
private theorem box17503_4_gram652_run16_eq : (box17503_4_gram652_run8.bind (run row17503Orientation.signs 5 0x321032a921a9a28591a4)) = box17503_4_gram652_run16 := by decide +kernel

private theorem box17503_4_gram652_run : box17503_4_gram650_right.bind (run row17503Orientation.signs 21 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031) = box17503_4_gram652_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031 box17503_4_gram652_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8 box17503_4_gram652_run8_eq (box17503_4_gram652_run16_eq))

def box17503_4_gram652 : Tree 11 := .close 21 0x321032a921a9a28591a4a9439381438182a0a250215091a850a8a985954384a1a38193814381a0818031
private theorem box17503_4_gram652_checked : box17503_4_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram650_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram652_run (by decide +kernel)

def box17503_4_gram650 : Tree 11 := .split 17 0x9031938191a4a98191a49062605254a1a98153a851a850a891a451a484a1a081a371 1 8 (109529425110978) box17503_4_gram651 box17503_4_gram652
private theorem box17503_4_gram650_checked : box17503_4_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram648_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram650_run box17503_4_gram650_left_eq box17503_4_gram650_right_eq box17503_4_gram651_checked box17503_4_gram652_checked

def box17503_4_gram648 : Tree 11 := .split 0 0x0 1 10 (157919275764189) box17503_4_gram649 box17503_4_gram650
private theorem box17503_4_gram648_checked : box17503_4_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram640_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram648_run box17503_4_gram648_left_eq box17503_4_gram648_right_eq box17503_4_gram649_checked box17503_4_gram650_checked

def box17503_4_gram640 : Tree 11 := .split 1 0x8031 8 10 (-106655564436006) box17503_4_gram641 box17503_4_gram648
private theorem box17503_4_gram640_checked : box17503_4_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram639_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram640_run box17503_4_gram640_left_eq box17503_4_gram640_right_eq box17503_4_gram641_checked box17503_4_gram648_checked

private def box17503_4_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram639_right.bind (run row17503Orientation.signs 7 0x51a49381438184a140a1a0818031))).map Grid.toRows)
private def box17503_4_gram653_run0 : Option (Grid 11) := box17503_4_gram653_run0Rows.map Grid.ofRows
private theorem box17503_4_gram653_run0_eq : (box17503_4_gram639_right.bind (run row17503Orientation.signs 7 0x51a49381438184a140a1a0818031)) = box17503_4_gram653_run0 := by decide +kernel

private theorem box17503_4_gram653_run : box17503_4_gram639_right.bind (run row17503Orientation.signs 7 0x51a49381438184a140a1a0818031) = box17503_4_gram653_run0 :=
  box17503_4_gram653_run0_eq

private def box17503_4_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram653_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram653_left : Option (Grid 11) := box17503_4_gram653_leftRows.map Grid.ofRows
private theorem box17503_4_gram653_left_eq : splitChild? row17503Orientation.signs box17503_4_gram653_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram653_left := by decide +kernel

private def box17503_4_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram653_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram653_right : Option (Grid 11) := box17503_4_gram653_rightRows.map Grid.ofRows
private theorem box17503_4_gram653_right_eq : splitChild? row17503Orientation.signs box17503_4_gram653_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram653_right := by decide +kernel

private def box17503_4_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram653_left.bind (run row17503Orientation.signs 8 0x504354a1903153a891a851a891a4a981a381))).map Grid.toRows)
private def box17503_4_gram654_run0 : Option (Grid 11) := box17503_4_gram654_run0Rows.map Grid.ofRows
private theorem box17503_4_gram654_run0_eq : (box17503_4_gram653_left.bind (run row17503Orientation.signs 8 0x504354a1903153a891a851a891a4a981a381)) = box17503_4_gram654_run0 := by decide +kernel

private def box17503_4_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram654_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_4_gram654_run8 : Option (Grid 11) := box17503_4_gram654_run8Rows.map Grid.ofRows
private theorem box17503_4_gram654_run8_eq : (box17503_4_gram654_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_4_gram654_run8 := by decide +kernel

private theorem box17503_4_gram654_run : box17503_4_gram653_left.bind (run row17503Orientation.signs 9 0x504354a1903153a891a851a891a4a981a381) = box17503_4_gram654_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a1903153a891a851a891a4a981a381 box17503_4_gram654_run0_eq (box17503_4_gram654_run8_eq)

private def box17503_4_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram654_run8 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram654_left : Option (Grid 11) := box17503_4_gram654_leftRows.map Grid.ofRows
private theorem box17503_4_gram654_left_eq : splitChild? row17503Orientation.signs box17503_4_gram654_run8 0 0 1 10 (157919275764189) false = box17503_4_gram654_left := by decide +kernel

private def box17503_4_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram654_run8 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram654_right : Option (Grid 11) := box17503_4_gram654_rightRows.map Grid.ofRows
private theorem box17503_4_gram654_right_eq : splitChild? row17503Orientation.signs box17503_4_gram654_run8 0 0 1 10 (157919275764189) true = box17503_4_gram654_right := by decide +kernel

private def box17503_4_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram654_left.bind (run row17503Orientation.signs 6 0x54a151a891a451a484a1a941))).map Grid.toRows)
private def box17503_4_gram655_run0 : Option (Grid 11) := box17503_4_gram655_run0Rows.map Grid.ofRows
private theorem box17503_4_gram655_run0_eq : (box17503_4_gram654_left.bind (run row17503Orientation.signs 6 0x54a151a891a451a484a1a941)) = box17503_4_gram655_run0 := by decide +kernel

private theorem box17503_4_gram655_run : box17503_4_gram654_left.bind (run row17503Orientation.signs 6 0x54a151a891a451a484a1a941) = box17503_4_gram655_run0 :=
  box17503_4_gram655_run0_eq

private def box17503_4_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram655_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram655_left : Option (Grid 11) := box17503_4_gram655_leftRows.map Grid.ofRows
private theorem box17503_4_gram655_left_eq : splitChild? row17503Orientation.signs box17503_4_gram655_run0 0 0 1 8 (134340177725078) false = box17503_4_gram655_left := by decide +kernel

private def box17503_4_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram655_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram655_right : Option (Grid 11) := box17503_4_gram655_rightRows.map Grid.ofRows
private theorem box17503_4_gram655_right_eq : splitChild? row17503Orientation.signs box17503_4_gram655_run0 0 0 1 8 (134340177725078) true = box17503_4_gram655_right := by decide +kernel

private def box17503_4_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram655_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram656_run0 : Option (Grid 11) := box17503_4_gram656_run0Rows.map Grid.ofRows
private theorem box17503_4_gram656_run0_eq : (box17503_4_gram655_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031)) = box17503_4_gram656_run0 := by decide +kernel

private def box17503_4_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram656_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943438182a0a25050a8))).map Grid.toRows)
private def box17503_4_gram656_run8 : Option (Grid 11) := box17503_4_gram656_run8Rows.map Grid.ofRows
private theorem box17503_4_gram656_run8_eq : (box17503_4_gram656_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a943438182a0a25050a8)) = box17503_4_gram656_run8 := by decide +kernel

private def box17503_4_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram656_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_4_gram656_run16 : Option (Grid 11) := box17503_4_gram656_run16Rows.map Grid.ofRows
private theorem box17503_4_gram656_run16_eq : (box17503_4_gram656_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_4_gram656_run16 := by decide +kernel

private theorem box17503_4_gram656_run : box17503_4_gram655_left.bind (run row17503Orientation.signs 18 0x312032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031) = box17503_4_gram656_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031 box17503_4_gram656_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a28591a4a943438182a0a25050a8 box17503_4_gram656_run8_eq (box17503_4_gram656_run16_eq))

def box17503_4_gram656 : Tree 11 := .close 18 0x312032a921a9a28591a4a943438182a0a25050a8a985954384a1a38193814381a0818031
private theorem box17503_4_gram656_checked : box17503_4_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram655_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram656_run (by decide +kernel)

private def box17503_4_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram655_right.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram657_run0 : Option (Grid 11) := box17503_4_gram657_run0Rows.map Grid.ofRows
private theorem box17503_4_gram657_run0_eq : (box17503_4_gram655_right.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031)) = box17503_4_gram657_run0 := by decide +kernel

private def box17503_4_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram657_run0.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a4))).map Grid.toRows)
private def box17503_4_gram657_run8 : Option (Grid 11) := box17503_4_gram657_run8Rows.map Grid.ofRows
private theorem box17503_4_gram657_run8_eq : (box17503_4_gram657_run0.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a4)) = box17503_4_gram657_run8 := by decide +kernel

private def box17503_4_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram657_run8.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941))).map Grid.toRows)
private def box17503_4_gram657_run16 : Option (Grid 11) := box17503_4_gram657_run16Rows.map Grid.ofRows
private theorem box17503_4_gram657_run16_eq : (box17503_4_gram657_run8.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941)) = box17503_4_gram657_run16 := by decide +kernel

private def box17503_4_gram657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram657_run16.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a474a1))).map Grid.toRows)
private def box17503_4_gram657_run24 : Option (Grid 11) := box17503_4_gram657_run24Rows.map Grid.ofRows
private theorem box17503_4_gram657_run24_eq : (box17503_4_gram657_run16.bind (run row17503Orientation.signs 8 0x321032a921977296927697a491a474a1)) = box17503_4_gram657_run24 := by decide +kernel

private theorem box17503_4_gram657_run : box17503_4_gram655_right.bind (run row17503Orientation.signs 32 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031) = box17503_4_gram657_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031 box17503_4_gram657_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a4 box17503_4_gram657_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941 box17503_4_gram657_run16_eq (box17503_4_gram657_run24_eq)))

def box17503_4_gram657 : Tree 11 := .close 32 0x321032a921977296927697a491a474a192a197819381a3717451a2517251a941215075a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031
private theorem box17503_4_gram657_checked : box17503_4_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram655_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram657_run (by decide +kernel)

def box17503_4_gram655 : Tree 11 := .split 6 0x54a151a891a451a484a1a941 1 8 (134340177725078) box17503_4_gram656 box17503_4_gram657
private theorem box17503_4_gram655_checked : box17503_4_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram654_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram655_run box17503_4_gram655_left_eq box17503_4_gram655_right_eq box17503_4_gram656_checked box17503_4_gram657_checked

private def box17503_4_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram654_right.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a19381a3717451a941215075a891a851a850a891a451a4718387a154a1a981a081))).map Grid.toRows)
private def box17503_4_gram658_run0 : Option (Grid 11) := box17503_4_gram658_run0Rows.map Grid.ofRows
private theorem box17503_4_gram658_run0_eq : (box17503_4_gram654_right.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a19381a3717451a941215075a891a851a850a891a451a4718387a154a1a981a081)) = box17503_4_gram658_run0 := by decide +kernel

private def box17503_4_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram658_run0.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a19381a3717451a941215075a891a851a8))).map Grid.toRows)
private def box17503_4_gram658_run8 : Option (Grid 11) := box17503_4_gram658_run8Rows.map Grid.ofRows
private theorem box17503_4_gram658_run8_eq : (box17503_4_gram658_run0.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a19381a3717451a941215075a891a851a8)) = box17503_4_gram658_run8 := by decide +kernel

private def box17503_4_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram658_run8.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a1))).map Grid.toRows)
private def box17503_4_gram658_run16 : Option (Grid 11) := box17503_4_gram658_run16Rows.map Grid.ofRows
private theorem box17503_4_gram658_run16_eq : (box17503_4_gram658_run8.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a1)) = box17503_4_gram658_run16 := by decide +kernel

private def box17503_4_gram658_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram658_run16.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a94121503210))).map Grid.toRows)
private def box17503_4_gram658_run24 : Option (Grid 11) := box17503_4_gram658_run24Rows.map Grid.ofRows
private theorem box17503_4_gram658_run24_eq : (box17503_4_gram658_run16.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a94121503210)) = box17503_4_gram658_run24 := by decide +kernel

private def box17503_4_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram658_run24.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1))).map Grid.toRows)
private def box17503_4_gram658_run32 : Option (Grid 11) := box17503_4_gram658_run32Rows.map Grid.ofRows
private theorem box17503_4_gram658_run32_eq : (box17503_4_gram658_run24.bind (run row17503Orientation.signs 8 0x9831932121309310321021977296329597a491a492a3905292a1)) = box17503_4_gram658_run32 := by decide +kernel

private def box17503_4_gram658_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram658_run32.bind (run row17503Orientation.signs 5 0x98319321213093103210))).map Grid.toRows)
private def box17503_4_gram658_run40 : Option (Grid 11) := box17503_4_gram658_run40Rows.map Grid.ofRows
private theorem box17503_4_gram658_run40_eq : (box17503_4_gram658_run32.bind (run row17503Orientation.signs 5 0x98319321213093103210)) = box17503_4_gram658_run40 := by decide +kernel

private theorem box17503_4_gram658_run : box17503_4_gram654_right.bind (run row17503Orientation.signs 45 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a19381a3717451a941215075a891a851a850a891a451a4718387a154a1a981a081) = box17503_4_gram658_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a19381a3717451a941215075a891a851a850a891a451a4718387a154a1a981a081 box17503_4_gram658_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a19381a3717451a941215075a891a851a8 box17503_4_gram658_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a1 box17503_4_gram658_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a94121503210 box17503_4_gram658_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9831932121309310321021977296329597a491a492a3905292a1 box17503_4_gram658_run32_eq (box17503_4_gram658_run40_eq)))))

def box17503_4_gram658 : Tree 11 := .close 45 0x9831932121309310321021977296329597a491a492a3905292a1978193819081a2517251a9412150321095a853a891a85198a98591a495a374a19381a3717451a941215075a891a851a850a891a451a4718387a154a1a981a081
private theorem box17503_4_gram658_checked : box17503_4_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram654_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram658_run (by decide +kernel)

def box17503_4_gram654 : Tree 11 := .split 9 0x504354a1903153a891a851a891a4a981a381 1 10 (157919275764189) box17503_4_gram655 box17503_4_gram658
private theorem box17503_4_gram654_checked : box17503_4_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram653_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram654_run box17503_4_gram654_left_eq box17503_4_gram654_right_eq box17503_4_gram655_checked box17503_4_gram658_checked

private def box17503_4_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram653_right.bind (run row17503Orientation.signs 4 0x53a891a851a8a381))).map Grid.toRows)
private def box17503_4_gram659_run0 : Option (Grid 11) := box17503_4_gram659_run0Rows.map Grid.ofRows
private theorem box17503_4_gram659_run0_eq : (box17503_4_gram653_right.bind (run row17503Orientation.signs 4 0x53a891a851a8a381)) = box17503_4_gram659_run0 := by decide +kernel

private theorem box17503_4_gram659_run : box17503_4_gram653_right.bind (run row17503Orientation.signs 4 0x53a891a851a8a381) = box17503_4_gram659_run0 :=
  box17503_4_gram659_run0_eq

private def box17503_4_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram659_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram659_left : Option (Grid 11) := box17503_4_gram659_leftRows.map Grid.ofRows
private theorem box17503_4_gram659_left_eq : splitChild? row17503Orientation.signs box17503_4_gram659_run0 0 0 1 10 (157919275764189) false = box17503_4_gram659_left := by decide +kernel

private def box17503_4_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram659_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram659_right : Option (Grid 11) := box17503_4_gram659_rightRows.map Grid.ofRows
private theorem box17503_4_gram659_right_eq : splitChild? row17503Orientation.signs box17503_4_gram659_run0 0 0 1 10 (157919275764189) true = box17503_4_gram659_right := by decide +kernel

private def box17503_4_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram659_left.bind (run row17503Orientation.signs 7 0x54a153a851a891a484a1a981a381))).map Grid.toRows)
private def box17503_4_gram660_run0 : Option (Grid 11) := box17503_4_gram660_run0Rows.map Grid.ofRows
private theorem box17503_4_gram660_run0_eq : (box17503_4_gram659_left.bind (run row17503Orientation.signs 7 0x54a153a851a891a484a1a981a381)) = box17503_4_gram660_run0 := by decide +kernel

private theorem box17503_4_gram660_run : box17503_4_gram659_left.bind (run row17503Orientation.signs 7 0x54a153a851a891a484a1a981a381) = box17503_4_gram660_run0 :=
  box17503_4_gram660_run0_eq

private def box17503_4_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram660_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram660_left : Option (Grid 11) := box17503_4_gram660_leftRows.map Grid.ofRows
private theorem box17503_4_gram660_left_eq : splitChild? row17503Orientation.signs box17503_4_gram660_run0 0 0 1 8 (134340177725078) false = box17503_4_gram660_left := by decide +kernel

private def box17503_4_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram660_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram660_right : Option (Grid 11) := box17503_4_gram660_rightRows.map Grid.ofRows
private theorem box17503_4_gram660_right_eq : splitChild? row17503Orientation.signs box17503_4_gram660_run0 0 0 1 8 (134340177725078) true = box17503_4_gram660_right := by decide +kernel

private def box17503_4_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram660_left.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285928591a4a94395439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram661_run0 : Option (Grid 11) := box17503_4_gram661_run0Rows.map Grid.ofRows
private theorem box17503_4_gram661_run0_eq : (box17503_4_gram660_left.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285928591a4a94395439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031)) = box17503_4_gram661_run0 := by decide +kernel

private def box17503_4_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram661_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285928591a4a94395439381438182a0a250215091a851a850a8a98591a4))).map Grid.toRows)
private def box17503_4_gram661_run8 : Option (Grid 11) := box17503_4_gram661_run8Rows.map Grid.ofRows
private theorem box17503_4_gram661_run8_eq : (box17503_4_gram661_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285928591a4a94395439381438182a0a250215091a851a850a8a98591a4)) = box17503_4_gram661_run8 := by decide +kernel

private def box17503_4_gram661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram661_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285928591a4a943954393814381))).map Grid.toRows)
private def box17503_4_gram661_run16 : Option (Grid 11) := box17503_4_gram661_run16Rows.map Grid.ofRows
private theorem box17503_4_gram661_run16_eq : (box17503_4_gram661_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a985a285928591a4a943954393814381)) = box17503_4_gram661_run16 := by decide +kernel

private def box17503_4_gram661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram661_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_4_gram661_run24 : Option (Grid 11) := box17503_4_gram661_run24Rows.map Grid.ofRows
private theorem box17503_4_gram661_run24_eq : (box17503_4_gram661_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_4_gram661_run24 := by decide +kernel

private theorem box17503_4_gram661_run : box17503_4_gram660_left.bind (run row17503Orientation.signs 27 0x321032a921a9a985a285928591a4a94395439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031) = box17503_4_gram661_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a9a985a285928591a4a94395439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031 box17503_4_gram661_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9a985a285928591a4a94395439381438182a0a250215091a851a850a8a98591a4 box17503_4_gram661_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9a985a285928591a4a943954393814381 box17503_4_gram661_run16_eq (box17503_4_gram661_run24_eq)))

def box17503_4_gram661 : Tree 11 := .close 27 0x321032a921a9a985a285928591a4a94395439381438182a0a250215091a851a850a8a98591a4954384a1a981a38193814381a0818031
private theorem box17503_4_gram661_checked : box17503_4_gram661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram660_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram661_run (by decide +kernel)

private def box17503_4_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram660_right.bind (run row17503Orientation.signs 8 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a94182a0a250215075a891a851a870a850a8a9857183954387a193814381a0818031))).map Grid.toRows)
private def box17503_4_gram662_run0 : Option (Grid 11) := box17503_4_gram662_run0Rows.map Grid.ofRows
private theorem box17503_4_gram662_run0_eq : (box17503_4_gram660_right.bind (run row17503Orientation.signs 8 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a94182a0a250215075a891a851a870a850a8a9857183954387a193814381a0818031)) = box17503_4_gram662_run0 := by decide +kernel

private def box17503_4_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram662_run0.bind (run row17503Orientation.signs 8 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a94182a0a250215075a891a851a870a850a8))).map Grid.toRows)
private def box17503_4_gram662_run8 : Option (Grid 11) := box17503_4_gram662_run8Rows.map Grid.ofRows
private theorem box17503_4_gram662_run8_eq : (box17503_4_gram662_run0.bind (run row17503Orientation.signs 8 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a94182a0a250215075a891a851a870a850a8)) = box17503_4_gram662_run8 := by decide +kernel

private def box17503_4_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram662_run8.bind (run row17503Orientation.signs 8 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a941))).map Grid.toRows)
private def box17503_4_gram662_run16 : Option (Grid 11) := box17503_4_gram662_run16Rows.map Grid.ofRows
private theorem box17503_4_gram662_run16_eq : (box17503_4_gram662_run8.bind (run row17503Orientation.signs 8 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a941)) = box17503_4_gram662_run16 := by decide +kernel

private def box17503_4_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram662_run16.bind (run row17503Orientation.signs 8 0x907660929762905297a192a190817251a94190317296a28597a4))).map Grid.toRows)
private def box17503_4_gram662_run24 : Option (Grid 11) := box17503_4_gram662_run24Rows.map Grid.ofRows
private theorem box17503_4_gram662_run24_eq : (box17503_4_gram662_run16.bind (run row17503Orientation.signs 8 0x907660929762905297a192a190817251a94190317296a28597a4)) = box17503_4_gram662_run24 := by decide +kernel

private def box17503_4_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram662_run24.bind (run row17503Orientation.signs 5 0x907660929762905297a1))).map Grid.toRows)
private def box17503_4_gram662_run32 : Option (Grid 11) := box17503_4_gram662_run32Rows.map Grid.ofRows
private theorem box17503_4_gram662_run32_eq : (box17503_4_gram662_run24.bind (run row17503Orientation.signs 5 0x907660929762905297a1)) = box17503_4_gram662_run32 := by decide +kernel

private theorem box17503_4_gram662_run : box17503_4_gram660_right.bind (run row17503Orientation.signs 37 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a94182a0a250215075a891a851a870a850a8a9857183954387a193814381a0818031) = box17503_4_gram662_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a94182a0a250215075a891a851a870a850a8a9857183954387a193814381a0818031 box17503_4_gram662_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a94182a0a250215075a891a851a870a850a8 box17503_4_gram662_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a941 box17503_4_gram662_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x907660929762905297a192a190817251a94190317296a28597a4 box17503_4_gram662_run24_eq (box17503_4_gram662_run32_eq))))

def box17503_4_gram662 : Tree 11 := .close 37 0x907660929762905297a192a190817251a94190317296a28597a491a4605275a174a192a17451a251a94182a0a250215075a891a851a870a850a8a9857183954387a193814381a0818031
private theorem box17503_4_gram662_checked : box17503_4_gram662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram660_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram662_run (by decide +kernel)

def box17503_4_gram660 : Tree 11 := .split 7 0x54a153a851a891a484a1a981a381 1 8 (134340177725078) box17503_4_gram661 box17503_4_gram662
private theorem box17503_4_gram660_checked : box17503_4_gram660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram659_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram660_run box17503_4_gram660_left_eq box17503_4_gram660_right_eq box17503_4_gram661_checked box17503_4_gram662_checked

private def box17503_4_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram659_right.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a454a14381a371a94191a851a850a891a451a47183504387a184a154a140a1a981))).map Grid.toRows)
private def box17503_4_gram663_run0 : Option (Grid 11) := box17503_4_gram663_run0Rows.map Grid.ofRows
private theorem box17503_4_gram663_run0_eq : (box17503_4_gram659_right.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a454a14381a371a94191a851a850a891a451a47183504387a184a154a140a1a981)) = box17503_4_gram663_run0 := by decide +kernel

private def box17503_4_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram663_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a454a14381a371a94191a851a850a891a4))).map Grid.toRows)
private def box17503_4_gram663_run8 : Option (Grid 11) := box17503_4_gram663_run8Rows.map Grid.ofRows
private theorem box17503_4_gram663_run8_eq : (box17503_4_gram663_run0.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a454a14381a371a94191a851a850a891a4)) = box17503_4_gram663_run8 := by decide +kernel

private def box17503_4_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram663_run8.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a4))).map Grid.toRows)
private def box17503_4_gram663_run16 : Option (Grid 11) := box17503_4_gram663_run16Rows.map Grid.ofRows
private theorem box17503_4_gram663_run16_eq : (box17503_4_gram663_run8.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a4)) = box17503_4_gram663_run16 := by decide +kernel

private def box17503_4_gram663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram663_run16.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a985))).map Grid.toRows)
private def box17503_4_gram663_run24 : Option (Grid 11) := box17503_4_gram663_run24Rows.map Grid.ofRows
private theorem box17503_4_gram663_run24_eq : (box17503_4_gram663_run16.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a985)) = box17503_4_gram663_run24 := by decide +kernel

private def box17503_4_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram663_run24.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a941))).map Grid.toRows)
private def box17503_4_gram663_run32 : Option (Grid 11) := box17503_4_gram663_run32Rows.map Grid.ofRows
private theorem box17503_4_gram663_run32_eq : (box17503_4_gram663_run24.bind (run row17503Orientation.signs 8 0x9130931091a4905292a19381a251a941903195a8519891a49381a941)) = box17503_4_gram663_run32 := by decide +kernel

private def box17503_4_gram663_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram663_run32.bind (run row17503Orientation.signs 6 0x9130931091a4905292a19381))).map Grid.toRows)
private def box17503_4_gram663_run40 : Option (Grid 11) := box17503_4_gram663_run40Rows.map Grid.ofRows
private theorem box17503_4_gram663_run40_eq : (box17503_4_gram663_run32.bind (run row17503Orientation.signs 6 0x9130931091a4905292a19381)) = box17503_4_gram663_run40 := by decide +kernel

private theorem box17503_4_gram663_run : box17503_4_gram659_right.bind (run row17503Orientation.signs 46 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a454a14381a371a94191a851a850a891a451a47183504387a184a154a140a1a981) = box17503_4_gram663_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a454a14381a371a94191a851a850a891a451a47183504387a184a154a140a1a981 box17503_4_gram663_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a454a14381a371a94191a851a850a891a4 box17503_4_gram663_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a4 box17503_4_gram663_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a985 box17503_4_gram663_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x9130931091a4905292a19381a251a941903195a8519891a49381a941 box17503_4_gram663_run32_eq (box17503_4_gram663_run40_eq)))))

def box17503_4_gram663 : Tree 11 := .close 46 0x9130931091a4905292a19381a251a941903195a8519891a49381a94195a891a8a98591a4a94195a891a8a98591a4954354a19381a94153a891a451a454a14381a371a94191a851a850a891a451a47183504387a184a154a140a1a981
private theorem box17503_4_gram663_checked : box17503_4_gram663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram659_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram663_run (by decide +kernel)

def box17503_4_gram659 : Tree 11 := .split 4 0x53a891a851a8a381 1 10 (157919275764189) box17503_4_gram660 box17503_4_gram663
private theorem box17503_4_gram659_checked : box17503_4_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram653_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram659_run box17503_4_gram659_left_eq box17503_4_gram659_right_eq box17503_4_gram660_checked box17503_4_gram663_checked

def box17503_4_gram653 : Tree 11 := .split 7 0x51a49381438184a140a1a0818031 8 10 (-106655564436006) box17503_4_gram654 box17503_4_gram659
private theorem box17503_4_gram653_checked : box17503_4_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram639_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram653_run box17503_4_gram653_left_eq box17503_4_gram653_right_eq box17503_4_gram654_checked box17503_4_gram659_checked

def box17503_4_gram639 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram640 box17503_4_gram653
theorem box17503_4_gram639_checked : box17503_4_gram639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram623_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram639_run box17503_4_gram639_left_eq box17503_4_gram639_right_eq box17503_4_gram640_checked box17503_4_gram653_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
