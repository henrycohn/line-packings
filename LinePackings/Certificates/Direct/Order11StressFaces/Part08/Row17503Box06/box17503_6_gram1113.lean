module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram1113_run : box17503_6_gram1112_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1112_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1112_left

private def box17503_6_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1112_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram1113_left : Option (Grid 11) := box17503_6_gram1113_leftRows.map Grid.ofRows
private theorem box17503_6_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1112_left 0 0 1 8 (123295766157314) false = box17503_6_gram1113_left := by decide +kernel

private def box17503_6_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1112_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram1113_right : Option (Grid 11) := box17503_6_gram1113_rightRows.map Grid.ofRows
private theorem box17503_6_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1112_left 0 0 1 8 (123295766157314) true = box17503_6_gram1113_right := by decide +kernel

private def box17503_6_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1113_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram1114_run0 : Option (Grid 11) := box17503_6_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1114_run0_eq : (box17503_6_gram1113_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram1114_run0 := by decide +kernel

private theorem box17503_6_gram1114_run : box17503_6_gram1113_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram1114_run0 :=
  box17503_6_gram1114_run0_eq

private def box17503_6_gram1114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1114_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1114_left : Option (Grid 11) := box17503_6_gram1114_leftRows.map Grid.ofRows
private theorem box17503_6_gram1114_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1114_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1114_left := by decide +kernel

private def box17503_6_gram1114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1114_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1114_right : Option (Grid 11) := box17503_6_gram1114_rightRows.map Grid.ofRows
private theorem box17503_6_gram1114_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1114_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1114_right := by decide +kernel

private def box17503_6_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1114_left.bind (run row17503Orientation.signs 4 0x51a454a191a451a4))).map Grid.toRows)
private def box17503_6_gram1115_run0 : Option (Grid 11) := box17503_6_gram1115_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1115_run0_eq : (box17503_6_gram1114_left.bind (run row17503Orientation.signs 4 0x51a454a191a451a4)) = box17503_6_gram1115_run0 := by decide +kernel

private theorem box17503_6_gram1115_run : box17503_6_gram1114_left.bind (run row17503Orientation.signs 4 0x51a454a191a451a4) = box17503_6_gram1115_run0 :=
  box17503_6_gram1115_run0_eq

private def box17503_6_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1115_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1115_left : Option (Grid 11) := box17503_6_gram1115_leftRows.map Grid.ofRows
private theorem box17503_6_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1115_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram1115_left := by decide +kernel

private def box17503_6_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1115_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1115_right : Option (Grid 11) := box17503_6_gram1115_rightRows.map Grid.ofRows
private theorem box17503_6_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1115_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram1115_right := by decide +kernel

private def box17503_6_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1115_left.bind (run row17503Orientation.signs 8 0x903191a4a981938191a882a591a484a1a981))).map Grid.toRows)
private def box17503_6_gram1116_run0 : Option (Grid 11) := box17503_6_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1116_run0_eq : (box17503_6_gram1115_left.bind (run row17503Orientation.signs 8 0x903191a4a981938191a882a591a484a1a981)) = box17503_6_gram1116_run0 := by decide +kernel

private def box17503_6_gram1116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1116_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_6_gram1116_run8 : Option (Grid 11) := box17503_6_gram1116_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1116_run8_eq : (box17503_6_gram1116_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_6_gram1116_run8 := by decide +kernel

private theorem box17503_6_gram1116_run : box17503_6_gram1115_left.bind (run row17503Orientation.signs 9 0x903191a4a981938191a882a591a484a1a981) = box17503_6_gram1116_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903191a4a981938191a882a591a484a1a981 box17503_6_gram1116_run0_eq (box17503_6_gram1116_run8_eq)

private def box17503_6_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1116_run8 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram1116_left : Option (Grid 11) := box17503_6_gram1116_leftRows.map Grid.ofRows
private theorem box17503_6_gram1116_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1116_run8 0 0 1 8 (110973928951480) false = box17503_6_gram1116_left := by decide +kernel

private def box17503_6_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1116_run8 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram1116_right : Option (Grid 11) := box17503_6_gram1116_rightRows.map Grid.ofRows
private theorem box17503_6_gram1116_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1116_run8 0 0 1 8 (110973928951480) true = box17503_6_gram1116_right := by decide +kernel

private def box17503_6_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1116_left.bind (run row17503Orientation.signs 8 0x905292a1a9212130a920321032a921a9a985a285928591a4a943954354a193814381908182a0a250215053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1117_run0 : Option (Grid 11) := box17503_6_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1117_run0_eq : (box17503_6_gram1116_left.bind (run row17503Orientation.signs 8 0x905292a1a9212130a920321032a921a9a985a285928591a4a943954354a193814381908182a0a250215053a851a850a8918484a1a381a0818031)) = box17503_6_gram1117_run0 := by decide +kernel

private def box17503_6_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1117_run0.bind (run row17503Orientation.signs 8 0x905292a1a9212130a920321032a921a9a985a285928591a4a943954354a193814381908182a0a2502150))).map Grid.toRows)
private def box17503_6_gram1117_run8 : Option (Grid 11) := box17503_6_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1117_run8_eq : (box17503_6_gram1117_run0.bind (run row17503Orientation.signs 8 0x905292a1a9212130a920321032a921a9a985a285928591a4a943954354a193814381908182a0a2502150)) = box17503_6_gram1117_run8 := by decide +kernel

private def box17503_6_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1117_run8.bind (run row17503Orientation.signs 8 0x905292a1a9212130a920321032a921a9a985a285928591a4a943))).map Grid.toRows)
private def box17503_6_gram1117_run16 : Option (Grid 11) := box17503_6_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1117_run16_eq : (box17503_6_gram1117_run8.bind (run row17503Orientation.signs 8 0x905292a1a9212130a920321032a921a9a985a285928591a4a943)) = box17503_6_gram1117_run16 := by decide +kernel

private def box17503_6_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1117_run16.bind (run row17503Orientation.signs 5 0x905292a1a9212130a920))).map Grid.toRows)
private def box17503_6_gram1117_run24 : Option (Grid 11) := box17503_6_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1117_run24_eq : (box17503_6_gram1117_run16.bind (run row17503Orientation.signs 5 0x905292a1a9212130a920)) = box17503_6_gram1117_run24 := by decide +kernel

private theorem box17503_6_gram1117_run : box17503_6_gram1116_left.bind (run row17503Orientation.signs 29 0x905292a1a9212130a920321032a921a9a985a285928591a4a943954354a193814381908182a0a250215053a851a850a8918484a1a381a0818031) = box17503_6_gram1117_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x905292a1a9212130a920321032a921a9a985a285928591a4a943954354a193814381908182a0a250215053a851a850a8918484a1a381a0818031 box17503_6_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a1a9212130a920321032a921a9a985a285928591a4a943954354a193814381908182a0a2502150 box17503_6_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a9212130a920321032a921a9a985a285928591a4a943 box17503_6_gram1117_run16_eq (box17503_6_gram1117_run24_eq)))

def box17503_6_gram1117 : Tree 11 := .close 29 0x905292a1a9212130a920321032a921a9a985a285928591a4a943954354a193814381908182a0a250215053a851a850a8918484a1a381a0818031
private theorem box17503_6_gram1117_checked : box17503_6_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1116_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1117_run (by decide +kernel)

private def box17503_6_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1116_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a4a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1118_run0 : Option (Grid 11) := box17503_6_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1118_run0_eq : (box17503_6_gram1116_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a4a94384a1a38193814381a0818031)) = box17503_6_gram1118_run0 := by decide +kernel

private def box17503_6_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1118_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a8))).map Grid.toRows)
private def box17503_6_gram1118_run8 : Option (Grid 11) := box17503_6_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1118_run8_eq : (box17503_6_gram1118_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a8)) = box17503_6_gram1118_run8 := by decide +kernel

private def box17503_6_gram1118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1118_run8.bind (run row17503Orientation.signs 5 0x312032a921a993a8a285))).map Grid.toRows)
private def box17503_6_gram1118_run16 : Option (Grid 11) := box17503_6_gram1118_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1118_run16_eq : (box17503_6_gram1118_run8.bind (run row17503Orientation.signs 5 0x312032a921a993a8a285)) = box17503_6_gram1118_run16 := by decide +kernel

private theorem box17503_6_gram1118_run : box17503_6_gram1116_right.bind (run row17503Orientation.signs 21 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a4a94384a1a38193814381a0818031) = box17503_6_gram1118_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a4a94384a1a38193814381a0818031 box17503_6_gram1118_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a8 box17503_6_gram1118_run8_eq (box17503_6_gram1118_run16_eq))

def box17503_6_gram1118 : Tree 11 := .close 21 0x312032a921a993a8a28591a4a9439381438182a0a25091a850a891a4a94384a1a38193814381a0818031
private theorem box17503_6_gram1118_checked : box17503_6_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1116_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1118_run (by decide +kernel)

def box17503_6_gram1116 : Tree 11 := .split 9 0x903191a4a981938191a882a591a484a1a981 1 8 (110973928951480) box17503_6_gram1117 box17503_6_gram1118
private theorem box17503_6_gram1116_checked : box17503_6_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1115_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1116_run box17503_6_gram1116_left_eq box17503_6_gram1116_right_eq box17503_6_gram1117_checked box17503_6_gram1118_checked

private def box17503_6_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1115_right.bind (run row17503Orientation.signs 8 0x3210906221a0a285928582a0a2859543605254a1438182a0a25053a851a850a891a484a1a981a3819381a081))).map Grid.toRows)
private def box17503_6_gram1119_run0 : Option (Grid 11) := box17503_6_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1119_run0_eq : (box17503_6_gram1115_right.bind (run row17503Orientation.signs 8 0x3210906221a0a285928582a0a2859543605254a1438182a0a25053a851a850a891a484a1a981a3819381a081)) = box17503_6_gram1119_run0 := by decide +kernel

private def box17503_6_gram1119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1119_run0.bind (run row17503Orientation.signs 8 0x3210906221a0a285928582a0a2859543605254a1438182a0a25053a8))).map Grid.toRows)
private def box17503_6_gram1119_run8 : Option (Grid 11) := box17503_6_gram1119_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1119_run8_eq : (box17503_6_gram1119_run0.bind (run row17503Orientation.signs 8 0x3210906221a0a285928582a0a2859543605254a1438182a0a25053a8)) = box17503_6_gram1119_run8 := by decide +kernel

private def box17503_6_gram1119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1119_run8.bind (run row17503Orientation.signs 6 0x3210906221a0a285928582a0))).map Grid.toRows)
private def box17503_6_gram1119_run16 : Option (Grid 11) := box17503_6_gram1119_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1119_run16_eq : (box17503_6_gram1119_run8.bind (run row17503Orientation.signs 6 0x3210906221a0a285928582a0)) = box17503_6_gram1119_run16 := by decide +kernel

private theorem box17503_6_gram1119_run : box17503_6_gram1115_right.bind (run row17503Orientation.signs 22 0x3210906221a0a285928582a0a2859543605254a1438182a0a25053a851a850a891a484a1a981a3819381a081) = box17503_6_gram1119_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x3210906221a0a285928582a0a2859543605254a1438182a0a25053a851a850a891a484a1a981a3819381a081 box17503_6_gram1119_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x3210906221a0a285928582a0a2859543605254a1438182a0a25053a8 box17503_6_gram1119_run8_eq (box17503_6_gram1119_run16_eq))

private def box17503_6_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1119_run16 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram1119_left : Option (Grid 11) := box17503_6_gram1119_leftRows.map Grid.ofRows
private theorem box17503_6_gram1119_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1119_run16 0 0 1 8 (110973928951480) false = box17503_6_gram1119_left := by decide +kernel

private def box17503_6_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1119_run16 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram1119_right : Option (Grid 11) := box17503_6_gram1119_rightRows.map Grid.ofRows
private theorem box17503_6_gram1119_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1119_run16 0 0 1 8 (110973928951480) true = box17503_6_gram1119_right := by decide +kernel

private def box17503_6_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1119_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943a9819381438182a0a9209285918490849083954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1120_run0 : Option (Grid 11) := box17503_6_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1120_run0_eq : (box17503_6_gram1119_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943a9819381438182a0a9209285918490849083954384a140a1a38193814381a0818031)) = box17503_6_gram1120_run0 := by decide +kernel

private def box17503_6_gram1120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1120_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943a9819381438182a0a9209285918490849083))).map Grid.toRows)
private def box17503_6_gram1120_run8 : Option (Grid 11) := box17503_6_gram1120_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1120_run8_eq : (box17503_6_gram1120_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a4a943a9819381438182a0a9209285918490849083)) = box17503_6_gram1120_run8 := by decide +kernel

private def box17503_6_gram1120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1120_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a28591a4a943a981))).map Grid.toRows)
private def box17503_6_gram1120_run16 : Option (Grid 11) := box17503_6_gram1120_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1120_run16_eq : (box17503_6_gram1120_run8.bind (run row17503Orientation.signs 7 0x321032a921a9a28591a4a943a981)) = box17503_6_gram1120_run16 := by decide +kernel

private theorem box17503_6_gram1120_run : box17503_6_gram1119_left.bind (run row17503Orientation.signs 23 0x321032a921a9a28591a4a943a9819381438182a0a9209285918490849083954384a140a1a38193814381a0818031) = box17503_6_gram1120_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a9a28591a4a943a9819381438182a0a9209285918490849083954384a140a1a38193814381a0818031 box17503_6_gram1120_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9a28591a4a943a9819381438182a0a9209285918490849083 box17503_6_gram1120_run8_eq (box17503_6_gram1120_run16_eq))

def box17503_6_gram1120 : Tree 11 := .close 23 0x321032a921a9a28591a4a943a9819381438182a0a9209285918490849083954384a140a1a38193814381a0818031
private theorem box17503_6_gram1120_checked : box17503_6_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1119_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1120_run (by decide +kernel)

private def box17503_6_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1119_right.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381908182a053a891a89184908492a39083a94384a1a981a3819381438140818031))).map Grid.toRows)
private def box17503_6_gram1121_run0 : Option (Grid 11) := box17503_6_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1121_run0_eq : (box17503_6_gram1119_right.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381908182a053a891a89184908492a39083a94384a1a981a3819381438140818031)) = box17503_6_gram1121_run0 := by decide +kernel

private def box17503_6_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1121_run0.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381908182a053a891a89184908492a39083))).map Grid.toRows)
private def box17503_6_gram1121_run8 : Option (Grid 11) := box17503_6_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1121_run8_eq : (box17503_6_gram1121_run0.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381908182a053a891a89184908492a39083)) = box17503_6_gram1121_run8 := by decide +kernel

private def box17503_6_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1121_run8.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381))).map Grid.toRows)
private def box17503_6_gram1121_run16 : Option (Grid 11) := box17503_6_gram1121_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1121_run16_eq : (box17503_6_gram1121_run8.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381)) = box17503_6_gram1121_run16 := by decide +kernel

private def box17503_6_gram1121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1121_run16.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a993a8))).map Grid.toRows)
private def box17503_6_gram1121_run24 : Option (Grid 11) := box17503_6_gram1121_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1121_run24_eq : (box17503_6_gram1121_run16.bind (run row17503Orientation.signs 8 0xa92191802130a920321032a921a993a8)) = box17503_6_gram1121_run24 := by decide +kernel

private theorem box17503_6_gram1121_run : box17503_6_gram1119_right.bind (run row17503Orientation.signs 32 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381908182a053a891a89184908492a39083a94384a1a981a3819381438140818031) = box17503_6_gram1121_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381908182a053a891a89184908492a39083a94384a1a981a3819381438140818031 box17503_6_gram1121_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381908182a053a891a89184908492a39083 box17503_6_gram1121_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381 box17503_6_gram1121_run16_eq (box17503_6_gram1121_run24_eq)))

def box17503_6_gram1121 : Tree 11 := .close 32 0xa92191802130a920321032a921a993a8a985a28591a4a9439543905293814381908182a053a891a89184908492a39083a94384a1a981a3819381438140818031
private theorem box17503_6_gram1121_checked : box17503_6_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1119_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1121_run (by decide +kernel)

def box17503_6_gram1119 : Tree 11 := .split 22 0x3210906221a0a285928582a0a2859543605254a1438182a0a25053a851a850a891a484a1a981a3819381a081 1 8 (110973928951480) box17503_6_gram1120 box17503_6_gram1121
private theorem box17503_6_gram1119_checked : box17503_6_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1115_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1119_run box17503_6_gram1119_left_eq box17503_6_gram1119_right_eq box17503_6_gram1120_checked box17503_6_gram1121_checked

def box17503_6_gram1115 : Tree 11 := .split 4 0x51a454a191a451a4 8 10 (-82749342637074) box17503_6_gram1116 box17503_6_gram1119
private theorem box17503_6_gram1115_checked : box17503_6_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1114_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1115_run box17503_6_gram1115_left_eq box17503_6_gram1115_right_eq box17503_6_gram1116_checked box17503_6_gram1119_checked

private def box17503_6_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1114_right.bind (run row17503Orientation.signs 8 0x51a450a454a1a37151a851a4718387a140a1a041a031))).map Grid.toRows)
private def box17503_6_gram1122_run0 : Option (Grid 11) := box17503_6_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1122_run0_eq : (box17503_6_gram1114_right.bind (run row17503Orientation.signs 8 0x51a450a454a1a37151a851a4718387a140a1a041a031)) = box17503_6_gram1122_run0 := by decide +kernel

private def box17503_6_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1122_run0.bind (run row17503Orientation.signs 3 0x51a450a454a1))).map Grid.toRows)
private def box17503_6_gram1122_run8 : Option (Grid 11) := box17503_6_gram1122_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1122_run8_eq : (box17503_6_gram1122_run0.bind (run row17503Orientation.signs 3 0x51a450a454a1)) = box17503_6_gram1122_run8 := by decide +kernel

private theorem box17503_6_gram1122_run : box17503_6_gram1114_right.bind (run row17503Orientation.signs 11 0x51a450a454a1a37151a851a4718387a140a1a041a031) = box17503_6_gram1122_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a450a454a1a37151a851a4718387a140a1a041a031 box17503_6_gram1122_run0_eq (box17503_6_gram1122_run8_eq)

private def box17503_6_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1122_run8 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1122_left : Option (Grid 11) := box17503_6_gram1122_leftRows.map Grid.ofRows
private theorem box17503_6_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1122_run8 0 0 8 10 (-82749342637074) false = box17503_6_gram1122_left := by decide +kernel

private def box17503_6_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1122_run8 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1122_right : Option (Grid 11) := box17503_6_gram1122_rightRows.map Grid.ofRows
private theorem box17503_6_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1122_run8 0 0 8 10 (-82749342637074) true = box17503_6_gram1122_right := by decide +kernel

private def box17503_6_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1122_left.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3a9436052a98193814381a37153a891a851a850a886a791a4718387a184a1a981))).map Grid.toRows)
private def box17503_6_gram1123_run0 : Option (Grid 11) := box17503_6_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1123_run0_eq : (box17503_6_gram1122_left.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3a9436052a98193814381a37153a891a851a850a886a791a4718387a184a1a981)) = box17503_6_gram1123_run0 := by decide +kernel

private def box17503_6_gram1123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1123_run0.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3a9436052a98193814381a37153a891a8))).map Grid.toRows)
private def box17503_6_gram1123_run8 : Option (Grid 11) := box17503_6_gram1123_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1123_run8_eq : (box17503_6_gram1123_run0.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3a9436052a98193814381a37153a891a8)) = box17503_6_gram1123_run8 := by decide +kernel

private def box17503_6_gram1123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1123_run8.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3))).map Grid.toRows)
private def box17503_6_gram1123_run16 : Option (Grid 11) := box17503_6_gram1123_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1123_run16_eq : (box17503_6_gram1123_run8.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3)) = box17503_6_gram1123_run16 := by decide +kernel

private def box17503_6_gram1123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1123_run16.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381))).map Grid.toRows)
private def box17503_6_gram1123_run24 : Option (Grid 11) := box17503_6_gram1123_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1123_run24_eq : (box17503_6_gram1123_run16.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381)) = box17503_6_gram1123_run24 := by decide +kernel

private def box17503_6_gram1123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1123_run24.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a49781))).map Grid.toRows)
private def box17503_6_gram1123_run32 : Option (Grid 11) := box17503_6_gram1123_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1123_run32_eq : (box17503_6_gram1123_run24.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a49781)) = box17503_6_gram1123_run32 := by decide +kernel

private theorem box17503_6_gram1123_run : box17503_6_gram1122_left.bind (run row17503Orientation.signs 40 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3a9436052a98193814381a37153a891a851a850a886a791a4718387a184a1a981) = box17503_6_gram1123_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3a9436052a98193814381a37153a891a851a850a886a791a4718387a184a1a981 box17503_6_gram1123_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3a9436052a98193814381a37153a891a8 box17503_6_gram1123_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3 box17503_6_gram1123_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381 box17503_6_gram1123_run24_eq (box17503_6_gram1123_run32_eq))))

def box17503_6_gram1123 : Tree 11 := .close 40 0x50424296927192312150519891a497819381321091a8a98595a8a94395439381438142516480215091a451a484a354a3a9436052a98193814381a37153a891a851a850a886a791a4718387a184a1a981
private theorem box17503_6_gram1123_checked : box17503_6_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1122_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1123_run (by decide +kernel)

private def box17503_6_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1122_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a432106052a98182a0a250215053a891a851a850a891a484a1a981a081))).map Grid.toRows)
private def box17503_6_gram1124_run0 : Option (Grid 11) := box17503_6_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1124_run0_eq : (box17503_6_gram1122_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a432106052a98182a0a250215053a891a851a850a891a484a1a981a081)) = box17503_6_gram1124_run0 := by decide +kernel

private def box17503_6_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1124_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a432106052a98182a0a2502150))).map Grid.toRows)
private def box17503_6_gram1124_run8 : Option (Grid 11) := box17503_6_gram1124_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1124_run8_eq : (box17503_6_gram1124_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a432106052a98182a0a2502150)) = box17503_6_gram1124_run8 := by decide +kernel

private def box17503_6_gram1124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1124_run8.bind (run row17503Orientation.signs 3 0x91a4a98191a4))).map Grid.toRows)
private def box17503_6_gram1124_run16 : Option (Grid 11) := box17503_6_gram1124_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1124_run16_eq : (box17503_6_gram1124_run8.bind (run row17503Orientation.signs 3 0x91a4a98191a4)) = box17503_6_gram1124_run16 := by decide +kernel

private theorem box17503_6_gram1124_run : box17503_6_gram1122_right.bind (run row17503Orientation.signs 19 0x91a4a98191a4a98191a432106052a98182a0a250215053a891a851a850a891a484a1a981a081) = box17503_6_gram1124_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a4a98191a4a98191a432106052a98182a0a250215053a891a851a850a891a484a1a981a081 box17503_6_gram1124_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a4a98191a4a98191a432106052a98182a0a2502150 box17503_6_gram1124_run8_eq (box17503_6_gram1124_run16_eq))

private def box17503_6_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1124_run16 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram1124_left : Option (Grid 11) := box17503_6_gram1124_leftRows.map Grid.ofRows
private theorem box17503_6_gram1124_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1124_run16 0 0 1 8 (110973928951480) false = box17503_6_gram1124_left := by decide +kernel

private def box17503_6_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1124_run16 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram1124_right : Option (Grid 11) := box17503_6_gram1124_rightRows.map Grid.ofRows
private theorem box17503_6_gram1124_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1124_run16 0 0 1 8 (110973928951480) true = box17503_6_gram1124_right := by decide +kernel

private def box17503_6_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1124_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a253a9434381408182a032a0648086a7a28584a1a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram1125_run0 : Option (Grid 11) := box17503_6_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1125_run0_eq : (box17503_6_gram1124_left.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a253a9434381408182a032a0648086a7a28584a1a3819381a0818031)) = box17503_6_gram1125_run0 := by decide +kernel

private def box17503_6_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1125_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a253a9434381408182a032a0))).map Grid.toRows)
private def box17503_6_gram1125_run8 : Option (Grid 11) := box17503_6_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1125_run8_eq : (box17503_6_gram1125_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a28592a3a253a9434381408182a032a0)) = box17503_6_gram1125_run8 := by decide +kernel

private def box17503_6_gram1125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1125_run8.bind (run row17503Orientation.signs 4 0x432032a993a84296))).map Grid.toRows)
private def box17503_6_gram1125_run16 : Option (Grid 11) := box17503_6_gram1125_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1125_run16_eq : (box17503_6_gram1125_run8.bind (run row17503Orientation.signs 4 0x432032a993a84296)) = box17503_6_gram1125_run16 := by decide +kernel

private theorem box17503_6_gram1125_run : box17503_6_gram1124_left.bind (run row17503Orientation.signs 20 0x432032a993a84296a28592a3a253a9434381408182a032a0648086a7a28584a1a3819381a0818031) = box17503_6_gram1125_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x432032a993a84296a28592a3a253a9434381408182a032a0648086a7a28584a1a3819381a0818031 box17503_6_gram1125_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x432032a993a84296a28592a3a253a9434381408182a032a0 box17503_6_gram1125_run8_eq (box17503_6_gram1125_run16_eq))

def box17503_6_gram1125 : Tree 11 := .close 20 0x432032a993a84296a28592a3a253a9434381408182a032a0648086a7a28584a1a3819381a0818031
private theorem box17503_6_gram1125_checked : box17503_6_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1124_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1125_run (by decide +kernel)

private def box17503_6_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1124_right.bind (run row17503Orientation.signs 8 0x321032a993a821988295a28591a495a392a3a253a9439381438182a0215093a853a891a851a850a8a985a28591a495a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1126_run0 : Option (Grid 11) := box17503_6_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1126_run0_eq : (box17503_6_gram1124_right.bind (run row17503Orientation.signs 8 0x321032a993a821988295a28591a495a392a3a253a9439381438182a0215093a853a891a851a850a8a985a28591a495a3a94384a1a38193814381a0818031)) = box17503_6_gram1126_run0 := by decide +kernel

private def box17503_6_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1126_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a28591a495a392a3a253a9439381438182a0215093a853a891a851a850a8a985a28591a4))).map Grid.toRows)
private def box17503_6_gram1126_run8 : Option (Grid 11) := box17503_6_gram1126_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1126_run8_eq : (box17503_6_gram1126_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a28591a495a392a3a253a9439381438182a0215093a853a891a851a850a8a985a28591a4)) = box17503_6_gram1126_run8 := by decide +kernel

private def box17503_6_gram1126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1126_run8.bind (run row17503Orientation.signs 8 0x321032a993a821988295a28591a495a392a3a253a9439381438182a02150))).map Grid.toRows)
private def box17503_6_gram1126_run16 : Option (Grid 11) := box17503_6_gram1126_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1126_run16_eq : (box17503_6_gram1126_run8.bind (run row17503Orientation.signs 8 0x321032a993a821988295a28591a495a392a3a253a9439381438182a02150)) = box17503_6_gram1126_run16 := by decide +kernel

private def box17503_6_gram1126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1126_run16.bind (run row17503Orientation.signs 7 0x321032a993a821988295a28591a4))).map Grid.toRows)
private def box17503_6_gram1126_run24 : Option (Grid 11) := box17503_6_gram1126_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1126_run24_eq : (box17503_6_gram1126_run16.bind (run row17503Orientation.signs 7 0x321032a993a821988295a28591a4)) = box17503_6_gram1126_run24 := by decide +kernel

private theorem box17503_6_gram1126_run : box17503_6_gram1124_right.bind (run row17503Orientation.signs 31 0x321032a993a821988295a28591a495a392a3a253a9439381438182a0215093a853a891a851a850a8a985a28591a495a3a94384a1a38193814381a0818031) = box17503_6_gram1126_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a993a821988295a28591a495a392a3a253a9439381438182a0215093a853a891a851a850a8a985a28591a495a3a94384a1a38193814381a0818031 box17503_6_gram1126_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a993a821988295a28591a495a392a3a253a9439381438182a0215093a853a891a851a850a8a985a28591a4 box17503_6_gram1126_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a993a821988295a28591a495a392a3a253a9439381438182a02150 box17503_6_gram1126_run16_eq (box17503_6_gram1126_run24_eq)))

def box17503_6_gram1126 : Tree 11 := .close 31 0x321032a993a821988295a28591a495a392a3a253a9439381438182a0215093a853a891a851a850a8a985a28591a495a3a94384a1a38193814381a0818031
private theorem box17503_6_gram1126_checked : box17503_6_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1124_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1126_run (by decide +kernel)

def box17503_6_gram1124 : Tree 11 := .split 19 0x91a4a98191a4a98191a432106052a98182a0a250215053a891a851a850a891a484a1a981a081 1 8 (110973928951480) box17503_6_gram1125 box17503_6_gram1126
private theorem box17503_6_gram1124_checked : box17503_6_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1122_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1124_run box17503_6_gram1124_left_eq box17503_6_gram1124_right_eq box17503_6_gram1125_checked box17503_6_gram1126_checked

def box17503_6_gram1122 : Tree 11 := .split 11 0x51a450a454a1a37151a851a4718387a140a1a041a031 8 10 (-82749342637074) box17503_6_gram1123 box17503_6_gram1124
private theorem box17503_6_gram1122_checked : box17503_6_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1114_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1122_run box17503_6_gram1122_left_eq box17503_6_gram1122_right_eq box17503_6_gram1123_checked box17503_6_gram1124_checked

def box17503_6_gram1114 : Tree 11 := .split 1 0x8031 1 10 (184507073086180) box17503_6_gram1115 box17503_6_gram1122
private theorem box17503_6_gram1114_checked : box17503_6_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1113_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1114_run box17503_6_gram1114_left_eq box17503_6_gram1114_right_eq box17503_6_gram1115_checked box17503_6_gram1122_checked

private def box17503_6_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1113_right.bind (run row17503Orientation.signs 8 0x53a891a451a454a193814381a371a94191a851a851a4718387a184a18031))).map Grid.toRows)
private def box17503_6_gram1127_run0 : Option (Grid 11) := box17503_6_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1127_run0_eq : (box17503_6_gram1113_right.bind (run row17503Orientation.signs 8 0x53a891a451a454a193814381a371a94191a851a851a4718387a184a18031)) = box17503_6_gram1127_run0 := by decide +kernel

private def box17503_6_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1127_run0.bind (run row17503Orientation.signs 7 0x53a891a451a454a193814381a371))).map Grid.toRows)
private def box17503_6_gram1127_run8 : Option (Grid 11) := box17503_6_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1127_run8_eq : (box17503_6_gram1127_run0.bind (run row17503Orientation.signs 7 0x53a891a451a454a193814381a371)) = box17503_6_gram1127_run8 := by decide +kernel

private theorem box17503_6_gram1127_run : box17503_6_gram1113_right.bind (run row17503Orientation.signs 15 0x53a891a451a454a193814381a371a94191a851a851a4718387a184a18031) = box17503_6_gram1127_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a891a451a454a193814381a371a94191a851a851a4718387a184a18031 box17503_6_gram1127_run0_eq (box17503_6_gram1127_run8_eq)

private def box17503_6_gram1127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1127_run8 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1127_left : Option (Grid 11) := box17503_6_gram1127_leftRows.map Grid.ofRows
private theorem box17503_6_gram1127_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1127_run8 0 0 1 10 (184507073086180) false = box17503_6_gram1127_left := by decide +kernel

private def box17503_6_gram1127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1127_run8 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1127_right : Option (Grid 11) := box17503_6_gram1127_rightRows.map Grid.ofRows
private theorem box17503_6_gram1127_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1127_run8 0 0 1 10 (184507073086180) true = box17503_6_gram1127_right := by decide +kernel

private def box17503_6_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1127_left.bind (run row17503Orientation.signs 8 0x91a44381504384a154a140a1a371a941a031))).map Grid.toRows)
private def box17503_6_gram1128_run0 : Option (Grid 11) := box17503_6_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1128_run0_eq : (box17503_6_gram1127_left.bind (run row17503Orientation.signs 8 0x91a44381504384a154a140a1a371a941a031)) = box17503_6_gram1128_run0 := by decide +kernel

private def box17503_6_gram1128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1128_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_6_gram1128_run8 : Option (Grid 11) := box17503_6_gram1128_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1128_run8_eq : (box17503_6_gram1128_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_6_gram1128_run8 := by decide +kernel

private theorem box17503_6_gram1128_run : box17503_6_gram1127_left.bind (run row17503Orientation.signs 9 0x91a44381504384a154a140a1a371a941a031) = box17503_6_gram1128_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a44381504384a154a140a1a371a941a031 box17503_6_gram1128_run0_eq (box17503_6_gram1128_run8_eq)

private def box17503_6_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1128_run8 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram1128_left : Option (Grid 11) := box17503_6_gram1128_leftRows.map Grid.ofRows
private theorem box17503_6_gram1128_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1128_run8 0 0 8 10 (-82749342637074) false = box17503_6_gram1128_left := by decide +kernel

private def box17503_6_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1128_run8 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram1128_right : Option (Grid 11) := box17503_6_gram1128_rightRows.map Grid.ofRows
private theorem box17503_6_gram1128_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1128_run8 0 0 8 10 (-82749342637074) true = box17503_6_gram1128_right := by decide +kernel

private def box17503_6_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1128_left.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052978193814381a3714251215053a891a851a850a886a7718387a184a140a1a081))).map Grid.toRows)
private def box17503_6_gram1129_run0 : Option (Grid 11) := box17503_6_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1129_run0_eq : (box17503_6_gram1128_left.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052978193814381a3714251215053a891a851a850a886a7718387a184a140a1a081)) = box17503_6_gram1129_run0 := by decide +kernel

private def box17503_6_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1129_run0.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052978193814381a3714251215053a891a8))).map Grid.toRows)
private def box17503_6_gram1129_run8 : Option (Grid 11) := box17503_6_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1129_run8_eq : (box17503_6_gram1129_run0.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052978193814381a3714251215053a891a8)) = box17503_6_gram1129_run8 := by decide +kernel

private def box17503_6_gram1129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1129_run8.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052))).map Grid.toRows)
private def box17503_6_gram1129_run16 : Option (Grid 11) := box17503_6_gram1129_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1129_run16_eq : (box17503_6_gram1129_run8.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052)) = box17503_6_gram1129_run16 := by decide +kernel

private def box17503_6_gram1129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1129_run16.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8))).map Grid.toRows)
private def box17503_6_gram1129_run24 : Option (Grid 11) := box17503_6_gram1129_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1129_run24_eq : (box17503_6_gram1129_run16.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8)) = box17503_6_gram1129_run24 := by decide +kernel

private def box17503_6_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1129_run24.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a9419231))).map Grid.toRows)
private def box17503_6_gram1129_run32 : Option (Grid 11) := box17503_6_gram1129_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1129_run32_eq : (box17503_6_gram1129_run24.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a9419231)) = box17503_6_gram1129_run32 := by decide +kernel

private def box17503_6_gram1129_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1129_run32.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a53295))).map Grid.toRows)
private def box17503_6_gram1129_run40 : Option (Grid 11) := box17503_6_gram1129_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1129_run40_eq : (box17503_6_gram1129_run32.bind (run row17503Orientation.signs 8 0x9321918021808240324021309310429682a53295)) = box17503_6_gram1129_run40 := by decide +kernel

private def box17503_6_gram1129_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1129_run40.bind (run row17503Orientation.signs 2 0x93219180))).map Grid.toRows)
private def box17503_6_gram1129_run48 : Option (Grid 11) := box17503_6_gram1129_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1129_run48_eq : (box17503_6_gram1129_run40.bind (run row17503Orientation.signs 2 0x93219180)) = box17503_6_gram1129_run48 := by decide +kernel

private theorem box17503_6_gram1129_run : box17503_6_gram1128_left.bind (run row17503Orientation.signs 50 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052978193814381a3714251215053a891a851a850a886a7718387a184a140a1a081) = box17503_6_gram1129_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052978193814381a3714251215053a891a851a850a886a7718387a184a140a1a081 box17503_6_gram1129_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052978193814381a3714251215053a891a8 box17503_6_gram1129_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052 box17503_6_gram1129_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8 box17503_6_gram1129_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a9419231 box17503_6_gram1129_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9321918021808240324021309310429682a53295 box17503_6_gram1129_run40_eq (box17503_6_gram1129_run48_eq))))))

def box17503_6_gram1129 : Tree 11 := .close 50 0x9321918021808240324021309310429682a5329591a4a2939052938143819271a94192319031321095a891a4a9416480215091a8a98591a451a495a384a354a3a9436052978193814381a3714251215053a891a851a850a886a7718387a184a140a1a081
private theorem box17503_6_gram1129_checked : box17503_6_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1128_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1129_run (by decide +kernel)

private def box17503_6_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1128_right.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8a9439543438193a884a354a3a943438193a884a3a9439381438153a850a884a3))).map Grid.toRows)
private def box17503_6_gram1130_run0 : Option (Grid 11) := box17503_6_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1130_run0_eq : (box17503_6_gram1128_right.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8a9439543438193a884a354a3a943438193a884a3a9439381438153a850a884a3)) = box17503_6_gram1130_run0 := by decide +kernel

private def box17503_6_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_run0.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8a9439543438193a884a354a3a9434381))).map Grid.toRows)
private def box17503_6_gram1130_run8 : Option (Grid 11) := box17503_6_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1130_run8_eq : (box17503_6_gram1130_run0.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8a9439543438193a884a354a3a9434381)) = box17503_6_gram1130_run8 := by decide +kernel

private def box17503_6_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_run8.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8))).map Grid.toRows)
private def box17503_6_gram1130_run16 : Option (Grid 11) := box17503_6_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1130_run16_eq : (box17503_6_gram1130_run8.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8)) = box17503_6_gram1130_run16 := by decide +kernel

private def box17503_6_gram1130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_run16.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a941))).map Grid.toRows)
private def box17503_6_gram1130_run24 : Option (Grid 11) := box17503_6_gram1130_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1130_run24_eq : (box17503_6_gram1130_run16.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a941)) = box17503_6_gram1130_run24 := by decide +kernel

private def box17503_6_gram1130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_run24.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a9439052938192319031))).map Grid.toRows)
private def box17503_6_gram1130_run32 : Option (Grid 11) := box17503_6_gram1130_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1130_run32_eq : (box17503_6_gram1130_run24.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a9439052938192319031)) = box17503_6_gram1130_run32 := by decide +kernel

private def box17503_6_gram1130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_run32.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a941))).map Grid.toRows)
private def box17503_6_gram1130_run40 : Option (Grid 11) := box17503_6_gram1130_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1130_run40_eq : (box17503_6_gram1130_run32.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a941)) = box17503_6_gram1130_run40 := by decide +kernel

private def box17503_6_gram1130_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_run40.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a4))).map Grid.toRows)
private def box17503_6_gram1130_run48 : Option (Grid 11) := box17503_6_gram1130_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1130_run48_eq : (box17503_6_gram1130_run40.bind (run row17503Orientation.signs 8 0x95a8329591a490529381a9419231918095a891a4)) = box17503_6_gram1130_run48 := by decide +kernel

private def box17503_6_gram1130_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_run48.bind (run row17503Orientation.signs 2 0x95a83295))).map Grid.toRows)
private def box17503_6_gram1130_run56 : Option (Grid 11) := box17503_6_gram1130_run56Rows.map Grid.ofRows
private theorem box17503_6_gram1130_run56_eq : (box17503_6_gram1130_run48.bind (run row17503Orientation.signs 2 0x95a83295)) = box17503_6_gram1130_run56 := by decide +kernel

private theorem box17503_6_gram1130_run : box17503_6_gram1128_right.bind (run row17503Orientation.signs 58 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8a9439543438193a884a354a3a943438193a884a3a9439381438153a850a884a3) = box17503_6_gram1130_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8a9439543438193a884a354a3a943438193a884a3a9439381438153a850a884a3 box17503_6_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8a9439543438193a884a354a3a9434381 box17503_6_gram1130_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8 box17503_6_gram1130_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a941 box17503_6_gram1130_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a9439052938192319031 box17503_6_gram1130_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a941 box17503_6_gram1130_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x95a8329591a490529381a9419231918095a891a4 box17503_6_gram1130_run48_eq (box17503_6_gram1130_run56_eq)))))))

private def box17503_6_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1130_run56 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1130_left : Option (Grid 11) := box17503_6_gram1130_leftRows.map Grid.ofRows
private theorem box17503_6_gram1130_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1130_run56 0 0 1 8 (135617603363148) false = box17503_6_gram1130_left := by decide +kernel

private def box17503_6_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1130_run56 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1130_right : Option (Grid 11) := box17503_6_gram1130_rightRows.map Grid.ofRows
private theorem box17503_6_gram1130_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1130_run56 0 0 1 8 (135617603363148) true = box17503_6_gram1130_right := by decide +kernel

private def box17503_6_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_left.bind (run row17503Orientation.signs 8 0x931091a4905293819081a9419231803191802130))).map Grid.toRows)
private def box17503_6_gram1131_run0 : Option (Grid 11) := box17503_6_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1131_run0_eq : (box17503_6_gram1130_left.bind (run row17503Orientation.signs 8 0x931091a4905293819081a9419231803191802130)) = box17503_6_gram1131_run0 := by decide +kernel

private def box17503_6_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1131_run0.bind (run row17503Orientation.signs 2 0x931091a4))).map Grid.toRows)
private def box17503_6_gram1131_run8 : Option (Grid 11) := box17503_6_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1131_run8_eq : (box17503_6_gram1131_run0.bind (run row17503Orientation.signs 2 0x931091a4)) = box17503_6_gram1131_run8 := by decide +kernel

private theorem box17503_6_gram1131_run : box17503_6_gram1130_left.bind (run row17503Orientation.signs 10 0x931091a4905293819081a9419231803191802130) = box17503_6_gram1131_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x931091a4905293819081a9419231803191802130 box17503_6_gram1131_run0_eq (box17503_6_gram1131_run8_eq)

def box17503_6_gram1131 : Tree 11 := .close 10 0x931091a4905293819081a9419231803191802130
private theorem box17503_6_gram1131_checked : box17503_6_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1130_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1131_run (by decide +kernel)

private def box17503_6_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1130_right.bind (run row17503Orientation.signs 8 0x931091a4905293819081a941923191802130))).map Grid.toRows)
private def box17503_6_gram1132_run0 : Option (Grid 11) := box17503_6_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1132_run0_eq : (box17503_6_gram1130_right.bind (run row17503Orientation.signs 8 0x931091a4905293819081a941923191802130)) = box17503_6_gram1132_run0 := by decide +kernel

private def box17503_6_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1132_run0.bind (run row17503Orientation.signs 1 0x9310))).map Grid.toRows)
private def box17503_6_gram1132_run8 : Option (Grid 11) := box17503_6_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1132_run8_eq : (box17503_6_gram1132_run0.bind (run row17503Orientation.signs 1 0x9310)) = box17503_6_gram1132_run8 := by decide +kernel

private theorem box17503_6_gram1132_run : box17503_6_gram1130_right.bind (run row17503Orientation.signs 9 0x931091a4905293819081a941923191802130) = box17503_6_gram1132_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x931091a4905293819081a941923191802130 box17503_6_gram1132_run0_eq (box17503_6_gram1132_run8_eq)

def box17503_6_gram1132 : Tree 11 := .close 9 0x931091a4905293819081a941923191802130
private theorem box17503_6_gram1132_checked : box17503_6_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1130_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1132_run (by decide +kernel)

def box17503_6_gram1130 : Tree 11 := .split 58 0x95a8329591a490529381a9419231918095a891a49052a9419231918091a490529381a9419231918091a4a943905293819231903195a891a4a9439381438191a48491a94191a4a94393a891a8a985a94395a893a8a9439543438193a884a354a3a943438193a884a3a9439381438153a850a884a3 1 8 (135617603363148) box17503_6_gram1131 box17503_6_gram1132
private theorem box17503_6_gram1130_checked : box17503_6_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1128_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1130_run box17503_6_gram1130_left_eq box17503_6_gram1130_right_eq box17503_6_gram1131_checked box17503_6_gram1132_checked

def box17503_6_gram1128 : Tree 11 := .split 9 0x91a44381504384a154a140a1a371a941a031 8 10 (-82749342637074) box17503_6_gram1129 box17503_6_gram1130
private theorem box17503_6_gram1128_checked : box17503_6_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1127_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1128_run box17503_6_gram1128_left_eq box17503_6_gram1128_right_eq box17503_6_gram1129_checked box17503_6_gram1130_checked

private def box17503_6_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1127_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a9436052978193814381a3719031648091a850a886a791a450a4718387a184a140a1a981a081a031))).map Grid.toRows)
private def box17503_6_gram1133_run0 : Option (Grid 11) := box17503_6_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1133_run0_eq : (box17503_6_gram1127_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a9436052978193814381a3719031648091a850a886a791a450a4718387a184a140a1a981a081a031)) = box17503_6_gram1133_run0 := by decide +kernel

private def box17503_6_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1133_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a9436052978193814381a3719031648091a850a886a791a4))).map Grid.toRows)
private def box17503_6_gram1133_run8 : Option (Grid 11) := box17503_6_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1133_run8_eq : (box17503_6_gram1133_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a9436052978193814381a3719031648091a850a886a791a4)) = box17503_6_gram1133_run8 := by decide +kernel

private def box17503_6_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1133_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a943605297819381))).map Grid.toRows)
private def box17503_6_gram1133_run16 : Option (Grid 11) := box17503_6_gram1133_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1133_run16_eq : (box17503_6_gram1133_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a943605297819381)) = box17503_6_gram1133_run16 := by decide +kernel

private def box17503_6_gram1133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1133_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4))).map Grid.toRows)
private def box17503_6_gram1133_run24 : Option (Grid 11) := box17503_6_gram1133_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1133_run24_eq : (box17503_6_gram1133_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4)) = box17503_6_gram1133_run24 := by decide +kernel

private def box17503_6_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1133_run24.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081))).map Grid.toRows)
private def box17503_6_gram1133_run32 : Option (Grid 11) := box17503_6_gram1133_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1133_run32_eq : (box17503_6_gram1133_run24.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a9439062938143819081)) = box17503_6_gram1133_run32 := by decide +kernel

private def box17503_6_gram1133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1133_run32.bind (run row17503Orientation.signs 4 0x5420509842964096))).map Grid.toRows)
private def box17503_6_gram1133_run40 : Option (Grid 11) := box17503_6_gram1133_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1133_run40_eq : (box17503_6_gram1133_run32.bind (run row17503Orientation.signs 4 0x5420509842964096)) = box17503_6_gram1133_run40 := by decide +kernel

private theorem box17503_6_gram1133_run : box17503_6_gram1127_right.bind (run row17503Orientation.signs 44 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a9436052978193814381a3719031648091a850a886a791a450a4718387a184a140a1a981a081a031) = box17503_6_gram1133_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a9436052978193814381a3719031648091a850a886a791a450a4718387a184a140a1a981a081a031 box17503_6_gram1133_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a9436052978193814381a3719031648091a850a886a791a4 box17503_6_gram1133_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a943605297819381 box17503_6_gram1133_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4 box17503_6_gram1133_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x5420509842964096609495a354a3a9439062938143819081 box17503_6_gram1133_run32_eq (box17503_6_gram1133_run40_eq)))))

def box17503_6_gram1133 : Tree 11 := .close 44 0x5420509842964096609495a354a3a9439062938143819081927142516480215053a8519891a451a4608495a384a354a3a9436052978193814381a3719031648091a850a886a791a450a4718387a184a140a1a981a081a031
private theorem box17503_6_gram1133_checked : box17503_6_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1127_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1133_run (by decide +kernel)

def box17503_6_gram1127 : Tree 11 := .split 15 0x53a891a451a454a193814381a371a94191a851a851a4718387a184a18031 1 10 (184507073086180) box17503_6_gram1128 box17503_6_gram1133
private theorem box17503_6_gram1127_checked : box17503_6_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1113_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1127_run box17503_6_gram1127_left_eq box17503_6_gram1127_right_eq box17503_6_gram1128_checked box17503_6_gram1133_checked

def box17503_6_gram1113 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram1114 box17503_6_gram1127
theorem box17503_6_gram1113_checked : box17503_6_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1112_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1113_run box17503_6_gram1113_left_eq box17503_6_gram1113_right_eq box17503_6_gram1114_checked box17503_6_gram1127_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
