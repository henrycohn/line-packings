module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram1236_run : box17503_7_gram1214_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram1214_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram1214_right

private def box17503_7_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1214_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram1236_left : Option (Grid 11) := box17503_7_gram1236_leftRows.map Grid.ofRows
private theorem box17503_7_gram1236_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1214_right 0 0 1 8 (123978338667382) false = box17503_7_gram1236_left := by decide +kernel

private def box17503_7_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1214_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram1236_right : Option (Grid 11) := box17503_7_gram1236_rightRows.map Grid.ofRows
private theorem box17503_7_gram1236_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1214_right 0 0 1 8 (123978338667382) true = box17503_7_gram1236_right := by decide +kernel

private def box17503_7_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1236_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_7_gram1237_run0 : Option (Grid 11) := box17503_7_gram1237_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1237_run0_eq : (box17503_7_gram1236_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_7_gram1237_run0 := by decide +kernel

private theorem box17503_7_gram1237_run : box17503_7_gram1236_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_7_gram1237_run0 :=
  box17503_7_gram1237_run0_eq

private def box17503_7_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1237_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1237_left : Option (Grid 11) := box17503_7_gram1237_leftRows.map Grid.ofRows
private theorem box17503_7_gram1237_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1237_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1237_left := by decide +kernel

private def box17503_7_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1237_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1237_right : Option (Grid 11) := box17503_7_gram1237_rightRows.map Grid.ofRows
private theorem box17503_7_gram1237_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1237_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1237_right := by decide +kernel

private def box17503_7_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1237_left.bind (run row17503Orientation.signs 8 0x82a0a28551a4438182a0a250a310431050a884a140a1a081))).map Grid.toRows)
private def box17503_7_gram1238_run0 : Option (Grid 11) := box17503_7_gram1238_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1238_run0_eq : (box17503_7_gram1237_left.bind (run row17503Orientation.signs 8 0x82a0a28551a4438182a0a250a310431050a884a140a1a081)) = box17503_7_gram1238_run0 := by decide +kernel

private def box17503_7_gram1238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1238_run0.bind (run row17503Orientation.signs 4 0x82a0a28551a44381))).map Grid.toRows)
private def box17503_7_gram1238_run8 : Option (Grid 11) := box17503_7_gram1238_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1238_run8_eq : (box17503_7_gram1238_run0.bind (run row17503Orientation.signs 4 0x82a0a28551a44381)) = box17503_7_gram1238_run8 := by decide +kernel

private theorem box17503_7_gram1238_run : box17503_7_gram1237_left.bind (run row17503Orientation.signs 12 0x82a0a28551a4438182a0a250a310431050a884a140a1a081) = box17503_7_gram1238_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a28551a4438182a0a250a310431050a884a140a1a081 box17503_7_gram1238_run0_eq (box17503_7_gram1238_run8_eq)

private def box17503_7_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1238_run8 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1238_left : Option (Grid 11) := box17503_7_gram1238_leftRows.map Grid.ofRows
private theorem box17503_7_gram1238_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1238_run8 0 0 8 10 (-58271646482077) false = box17503_7_gram1238_left := by decide +kernel

private def box17503_7_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1238_run8 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1238_right : Option (Grid 11) := box17503_7_gram1238_rightRows.map Grid.ofRows
private theorem box17503_7_gram1238_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1238_run8 0 0 8 10 (-58271646482077) true = box17503_7_gram1238_right := by decide +kernel

private def box17503_7_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1238_left.bind (run row17503Orientation.signs 8 0x906292859543605254a1938153a851a850a8a285918484a0))).map Grid.toRows)
private def box17503_7_gram1239_run0 : Option (Grid 11) := box17503_7_gram1239_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1239_run0_eq : (box17503_7_gram1238_left.bind (run row17503Orientation.signs 8 0x906292859543605254a1938153a851a850a8a285918484a0)) = box17503_7_gram1239_run0 := by decide +kernel

private def box17503_7_gram1239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1239_run0.bind (run row17503Orientation.signs 4 0x9062928595436052))).map Grid.toRows)
private def box17503_7_gram1239_run8 : Option (Grid 11) := box17503_7_gram1239_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1239_run8_eq : (box17503_7_gram1239_run0.bind (run row17503Orientation.signs 4 0x9062928595436052)) = box17503_7_gram1239_run8 := by decide +kernel

private theorem box17503_7_gram1239_run : box17503_7_gram1238_left.bind (run row17503Orientation.signs 12 0x906292859543605254a1938153a851a850a8a285918484a0) = box17503_7_gram1239_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x906292859543605254a1938153a851a850a8a285918484a0 box17503_7_gram1239_run0_eq (box17503_7_gram1239_run8_eq)

private def box17503_7_gram1239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1239_run8 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram1239_left : Option (Grid 11) := box17503_7_gram1239_leftRows.map Grid.ofRows
private theorem box17503_7_gram1239_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1239_run8 0 0 1 8 (111698619368893) false = box17503_7_gram1239_left := by decide +kernel

private def box17503_7_gram1239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1239_run8 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram1239_right : Option (Grid 11) := box17503_7_gram1239_rightRows.map Grid.ofRows
private theorem box17503_7_gram1239_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1239_run8 0 0 1 8 (111698619368893) true = box17503_7_gram1239_right := by decide +kernel

private def box17503_7_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1239_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a09180a92091849084908384a140a1a0818031))).map Grid.toRows)
private def box17503_7_gram1240_run0 : Option (Grid 11) := box17503_7_gram1240_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1240_run0_eq : (box17503_7_gram1239_left.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94121a09180a92091849084908384a140a1a0818031)) = box17503_7_gram1240_run0 := by decide +kernel

private def box17503_7_gram1240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1240_run0.bind (run row17503Orientation.signs 7 0x90a2905292a19081a94121a09180))).map Grid.toRows)
private def box17503_7_gram1240_run8 : Option (Grid 11) := box17503_7_gram1240_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1240_run8_eq : (box17503_7_gram1240_run0.bind (run row17503Orientation.signs 7 0x90a2905292a19081a94121a09180)) = box17503_7_gram1240_run8 := by decide +kernel

private theorem box17503_7_gram1240_run : box17503_7_gram1239_left.bind (run row17503Orientation.signs 15 0x90a2905292a19081a94121a09180a92091849084908384a140a1a0818031) = box17503_7_gram1240_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a2905292a19081a94121a09180a92091849084908384a140a1a0818031 box17503_7_gram1240_run0_eq (box17503_7_gram1240_run8_eq)

def box17503_7_gram1240 : Tree 11 := .close 15 0x90a2905292a19081a94121a09180a92091849084908384a140a1a0818031
private theorem box17503_7_gram1240_checked : box17503_7_gram1240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1239_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1240_run (by decide +kernel)

private def box17503_7_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1239_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9439381438121a0a9209285918490849083954384a1a981a38193818031))).map Grid.toRows)
private def box17503_7_gram1241_run0 : Option (Grid 11) := box17503_7_gram1241_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1241_run0_eq : (box17503_7_gram1239_right.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9439381438121a0a9209285918490849083954384a1a981a38193818031)) = box17503_7_gram1241_run0 := by decide +kernel

private def box17503_7_gram1241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1241_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9439381438121a0a92092859184))).map Grid.toRows)
private def box17503_7_gram1241_run8 : Option (Grid 11) := box17503_7_gram1241_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1241_run8_eq : (box17503_7_gram1241_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a891a4a9439381438121a0a92092859184)) = box17503_7_gram1241_run8 := by decide +kernel

private def box17503_7_gram1241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1241_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_7_gram1241_run16 : Option (Grid 11) := box17503_7_gram1241_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1241_run16_eq : (box17503_7_gram1241_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_7_gram1241_run16 := by decide +kernel

private theorem box17503_7_gram1241_run : box17503_7_gram1239_right.bind (run row17503Orientation.signs 20 0x321032a921a993a891a4a9439381438121a0a9209285918490849083954384a1a981a38193818031) = box17503_7_gram1241_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a891a4a9439381438121a0a9209285918490849083954384a1a981a38193818031 box17503_7_gram1241_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a891a4a9439381438121a0a92092859184 box17503_7_gram1241_run8_eq (box17503_7_gram1241_run16_eq))

def box17503_7_gram1241 : Tree 11 := .close 20 0x321032a921a993a891a4a9439381438121a0a9209285918490849083954384a1a981a38193818031
private theorem box17503_7_gram1241_checked : box17503_7_gram1241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1239_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1241_run (by decide +kernel)

def box17503_7_gram1239 : Tree 11 := .split 12 0x906292859543605254a1938153a851a850a8a285918484a0 1 8 (111698619368893) box17503_7_gram1240 box17503_7_gram1241
private theorem box17503_7_gram1239_checked : box17503_7_gram1239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1238_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1239_run box17503_7_gram1239_left_eq box17503_7_gram1239_right_eq box17503_7_gram1240_checked box17503_7_gram1241_checked

private def box17503_7_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1238_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381904184a082a053a851a850a8a285918484a1a081))).map Grid.toRows)
private def box17503_7_gram1242_run0 : Option (Grid 11) := box17503_7_gram1242_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1242_run0_eq : (box17503_7_gram1238_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381904184a082a053a851a850a8a285918484a1a081)) = box17503_7_gram1242_run0 := by decide +kernel

private def box17503_7_gram1242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1242_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381904184a0))).map Grid.toRows)
private def box17503_7_gram1242_run8 : Option (Grid 11) := box17503_7_gram1242_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1242_run8_eq : (box17503_7_gram1242_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381904184a0)) = box17503_7_gram1242_run8 := by decide +kernel

private def box17503_7_gram1242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1242_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram1242_run16 : Option (Grid 11) := box17503_7_gram1242_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1242_run16_eq : (box17503_7_gram1242_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram1242_run16 := by decide +kernel

private theorem box17503_7_gram1242_run : box17503_7_gram1238_right.bind (run row17503Orientation.signs 17 0x809490529285954354a193814381904184a082a053a851a850a8a285918484a1a081) = box17503_7_gram1242_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490529285954354a193814381904184a082a053a851a850a8a285918484a1a081 box17503_7_gram1242_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529285954354a193814381904184a0 box17503_7_gram1242_run8_eq (box17503_7_gram1242_run16_eq))

def box17503_7_gram1242 : Tree 11 := .close 17 0x809490529285954354a193814381904184a082a053a851a850a8a285918484a1a081
private theorem box17503_7_gram1242_checked : box17503_7_gram1242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1238_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1242_run (by decide +kernel)

def box17503_7_gram1238 : Tree 11 := .split 12 0x82a0a28551a4438182a0a250a310431050a884a140a1a081 8 10 (-58271646482077) box17503_7_gram1239 box17503_7_gram1242
private theorem box17503_7_gram1238_checked : box17503_7_gram1238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1237_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1238_run box17503_7_gram1238_left_eq box17503_7_gram1238_right_eq box17503_7_gram1239_checked box17503_7_gram1242_checked

private def box17503_7_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1237_right.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a051a851a4a041))).map Grid.toRows)
private def box17503_7_gram1243_run0 : Option (Grid 11) := box17503_7_gram1243_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1243_run0_eq : (box17503_7_gram1237_right.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a051a851a4a041)) = box17503_7_gram1243_run0 := by decide +kernel

private theorem box17503_7_gram1243_run : box17503_7_gram1237_right.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a051a851a4a041) = box17503_7_gram1243_run0 :=
  box17503_7_gram1243_run0_eq

private def box17503_7_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1243_run0 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1243_left : Option (Grid 11) := box17503_7_gram1243_leftRows.map Grid.ofRows
private theorem box17503_7_gram1243_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1243_run0 0 0 8 10 (-58271646482077) false = box17503_7_gram1243_left := by decide +kernel

private def box17503_7_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1243_run0 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1243_right : Option (Grid 11) := box17503_7_gram1243_rightRows.map Grid.ofRows
private theorem box17503_7_gram1243_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1243_run0 0 0 8 10 (-58271646482077) true = box17503_7_gram1243_right := by decide +kernel

private def box17503_7_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1243_left.bind (run row17503Orientation.signs 8 0x91a46052a98150a8a28591a484a1a981))).map Grid.toRows)
private def box17503_7_gram1244_run0 : Option (Grid 11) := box17503_7_gram1244_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1244_run0_eq : (box17503_7_gram1243_left.bind (run row17503Orientation.signs 8 0x91a46052a98150a8a28591a484a1a981)) = box17503_7_gram1244_run0 := by decide +kernel

private theorem box17503_7_gram1244_run : box17503_7_gram1243_left.bind (run row17503Orientation.signs 8 0x91a46052a98150a8a28591a484a1a981) = box17503_7_gram1244_run0 :=
  box17503_7_gram1244_run0_eq

private def box17503_7_gram1244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1244_run0 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram1244_left : Option (Grid 11) := box17503_7_gram1244_leftRows.map Grid.ofRows
private theorem box17503_7_gram1244_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1244_run0 0 0 1 8 (111698619368893) false = box17503_7_gram1244_left := by decide +kernel

private def box17503_7_gram1244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1244_run0 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram1244_right : Option (Grid 11) := box17503_7_gram1244_rightRows.map Grid.ofRows
private theorem box17503_7_gram1244_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1244_run0 0 0 1 8 (111698619368893) true = box17503_7_gram1244_right := by decide +kernel

private def box17503_7_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1244_left.bind (run row17503Orientation.signs 8 0x312032a993a82198a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1245_run0 : Option (Grid 11) := box17503_7_gram1245_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1245_run0_eq : (box17503_7_gram1244_left.bind (run row17503Orientation.signs 8 0x312032a993a82198a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031)) = box17503_7_gram1245_run0 := by decide +kernel

private def box17503_7_gram1245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1245_run0.bind (run row17503Orientation.signs 8 0x312032a993a82198a285928595a3a943a9819381438182a0))).map Grid.toRows)
private def box17503_7_gram1245_run8 : Option (Grid 11) := box17503_7_gram1245_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1245_run8_eq : (box17503_7_gram1245_run0.bind (run row17503Orientation.signs 8 0x312032a993a82198a285928595a3a943a9819381438182a0)) = box17503_7_gram1245_run8 := by decide +kernel

private def box17503_7_gram1245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1245_run8.bind (run row17503Orientation.signs 4 0x312032a993a82198))).map Grid.toRows)
private def box17503_7_gram1245_run16 : Option (Grid 11) := box17503_7_gram1245_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1245_run16_eq : (box17503_7_gram1245_run8.bind (run row17503Orientation.signs 4 0x312032a993a82198)) = box17503_7_gram1245_run16 := by decide +kernel

private theorem box17503_7_gram1245_run : box17503_7_gram1244_left.bind (run row17503Orientation.signs 20 0x312032a993a82198a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031) = box17503_7_gram1245_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a993a82198a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031 box17503_7_gram1245_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a993a82198a285928595a3a943a9819381438182a0 box17503_7_gram1245_run8_eq (box17503_7_gram1245_run16_eq))

def box17503_7_gram1245 : Tree 11 := .close 20 0x312032a993a82198a285928595a3a943a9819381438182a0431053a8918484a140a1a381a0818031
private theorem box17503_7_gram1245_checked : box17503_7_gram1245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1244_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1245_run (by decide +kernel)

private def box17503_7_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1244_right.bind (run row17503Orientation.signs 8 0x905292819081823191802130321032a993a8a28591a495a3a943906243819081903182a0215093a853a891a851a850a891a492a3a94384a1a981a381938143818031))).map Grid.toRows)
private def box17503_7_gram1246_run0 : Option (Grid 11) := box17503_7_gram1246_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1246_run0_eq : (box17503_7_gram1244_right.bind (run row17503Orientation.signs 8 0x905292819081823191802130321032a993a8a28591a495a3a943906243819081903182a0215093a853a891a851a850a891a492a3a94384a1a981a381938143818031)) = box17503_7_gram1246_run0 := by decide +kernel

private def box17503_7_gram1246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1246_run0.bind (run row17503Orientation.signs 8 0x905292819081823191802130321032a993a8a28591a495a3a943906243819081903182a0215093a853a891a851a850a891a4))).map Grid.toRows)
private def box17503_7_gram1246_run8 : Option (Grid 11) := box17503_7_gram1246_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1246_run8_eq : (box17503_7_gram1246_run0.bind (run row17503Orientation.signs 8 0x905292819081823191802130321032a993a8a28591a495a3a943906243819081903182a0215093a853a891a851a850a891a4)) = box17503_7_gram1246_run8 := by decide +kernel

private def box17503_7_gram1246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1246_run8.bind (run row17503Orientation.signs 8 0x905292819081823191802130321032a993a8a28591a495a3a9439062438190819031))).map Grid.toRows)
private def box17503_7_gram1246_run16 : Option (Grid 11) := box17503_7_gram1246_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1246_run16_eq : (box17503_7_gram1246_run8.bind (run row17503Orientation.signs 8 0x905292819081823191802130321032a993a8a28591a495a3a9439062438190819031)) = box17503_7_gram1246_run16 := by decide +kernel

private def box17503_7_gram1246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1246_run16.bind (run row17503Orientation.signs 8 0x905292819081823191802130321032a993a8))).map Grid.toRows)
private def box17503_7_gram1246_run24 : Option (Grid 11) := box17503_7_gram1246_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1246_run24_eq : (box17503_7_gram1246_run16.bind (run row17503Orientation.signs 8 0x905292819081823191802130321032a993a8)) = box17503_7_gram1246_run24 := by decide +kernel

private def box17503_7_gram1246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1246_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_7_gram1246_run32 : Option (Grid 11) := box17503_7_gram1246_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1246_run32_eq : (box17503_7_gram1246_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_7_gram1246_run32 := by decide +kernel

private theorem box17503_7_gram1246_run : box17503_7_gram1244_right.bind (run row17503Orientation.signs 33 0x905292819081823191802130321032a993a8a28591a495a3a943906243819081903182a0215093a853a891a851a850a891a492a3a94384a1a981a381938143818031) = box17503_7_gram1246_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292819081823191802130321032a993a8a28591a495a3a943906243819081903182a0215093a853a891a851a850a891a492a3a94384a1a981a381938143818031 box17503_7_gram1246_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292819081823191802130321032a993a8a28591a495a3a943906243819081903182a0215093a853a891a851a850a891a4 box17503_7_gram1246_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292819081823191802130321032a993a8a28591a495a3a9439062438190819031 box17503_7_gram1246_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292819081823191802130321032a993a8 box17503_7_gram1246_run24_eq (box17503_7_gram1246_run32_eq))))

def box17503_7_gram1246 : Tree 11 := .close 33 0x905292819081823191802130321032a993a8a28591a495a3a943906243819081903182a0215093a853a891a851a850a891a492a3a94384a1a981a381938143818031
private theorem box17503_7_gram1246_checked : box17503_7_gram1246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1244_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1246_run (by decide +kernel)

def box17503_7_gram1244 : Tree 11 := .split 8 0x91a46052a98150a8a28591a484a1a981 1 8 (111698619368893) box17503_7_gram1245 box17503_7_gram1246
private theorem box17503_7_gram1244_checked : box17503_7_gram1244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1243_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1244_run box17503_7_gram1244_left_eq box17503_7_gram1244_right_eq box17503_7_gram1245_checked box17503_7_gram1246_checked

private def box17503_7_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1243_right.bind (run row17503Orientation.signs 8 0x53a8a2859062605254a182a0a310431051a850a8a285918484a140a1a081))).map Grid.toRows)
private def box17503_7_gram1247_run0 : Option (Grid 11) := box17503_7_gram1247_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1247_run0_eq : (box17503_7_gram1243_right.bind (run row17503Orientation.signs 8 0x53a8a2859062605254a182a0a310431051a850a8a285918484a140a1a081)) = box17503_7_gram1247_run0 := by decide +kernel

private def box17503_7_gram1247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1247_run0.bind (run row17503Orientation.signs 7 0x53a8a2859062605254a182a0a310))).map Grid.toRows)
private def box17503_7_gram1247_run8 : Option (Grid 11) := box17503_7_gram1247_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1247_run8_eq : (box17503_7_gram1247_run0.bind (run row17503Orientation.signs 7 0x53a8a2859062605254a182a0a310)) = box17503_7_gram1247_run8 := by decide +kernel

private theorem box17503_7_gram1247_run : box17503_7_gram1243_right.bind (run row17503Orientation.signs 15 0x53a8a2859062605254a182a0a310431051a850a8a285918484a140a1a081) = box17503_7_gram1247_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a8a2859062605254a182a0a310431051a850a8a285918484a140a1a081 box17503_7_gram1247_run0_eq (box17503_7_gram1247_run8_eq)

private def box17503_7_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1247_run8 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram1247_left : Option (Grid 11) := box17503_7_gram1247_leftRows.map Grid.ofRows
private theorem box17503_7_gram1247_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1247_run8 0 0 1 8 (111698619368893) false = box17503_7_gram1247_left := by decide +kernel

private def box17503_7_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1247_run8 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram1247_right : Option (Grid 11) := box17503_7_gram1247_rightRows.map Grid.ofRows
private theorem box17503_7_gram1247_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1247_run8 0 0 1 8 (111698619368893) true = box17503_7_gram1247_right := by decide +kernel

private def box17503_7_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1247_left.bind (run row17503Orientation.signs 8 0x219882a5928591a495a3a293a9439582a981938182a032a021a0a920431053a89285918490849083954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1248_run0 : Option (Grid 11) := box17503_7_gram1248_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1248_run0_eq : (box17503_7_gram1247_left.bind (run row17503Orientation.signs 8 0x219882a5928591a495a3a293a9439582a981938182a032a021a0a920431053a89285918490849083954384a140a1a38193814381a0818031)) = box17503_7_gram1248_run0 := by decide +kernel

private def box17503_7_gram1248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1248_run0.bind (run row17503Orientation.signs 8 0x219882a5928591a495a3a293a9439582a981938182a032a021a0a920431053a89285918490849083))).map Grid.toRows)
private def box17503_7_gram1248_run8 : Option (Grid 11) := box17503_7_gram1248_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1248_run8_eq : (box17503_7_gram1248_run0.bind (run row17503Orientation.signs 8 0x219882a5928591a495a3a293a9439582a981938182a032a021a0a920431053a89285918490849083)) = box17503_7_gram1248_run8 := by decide +kernel

private def box17503_7_gram1248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1248_run8.bind (run row17503Orientation.signs 8 0x219882a5928591a495a3a293a9439582a981938182a032a0))).map Grid.toRows)
private def box17503_7_gram1248_run16 : Option (Grid 11) := box17503_7_gram1248_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1248_run16_eq : (box17503_7_gram1248_run8.bind (run row17503Orientation.signs 8 0x219882a5928591a495a3a293a9439582a981938182a032a0)) = box17503_7_gram1248_run16 := by decide +kernel

private def box17503_7_gram1248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1248_run16.bind (run row17503Orientation.signs 4 0x219882a5928591a4))).map Grid.toRows)
private def box17503_7_gram1248_run24 : Option (Grid 11) := box17503_7_gram1248_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1248_run24_eq : (box17503_7_gram1248_run16.bind (run row17503Orientation.signs 4 0x219882a5928591a4)) = box17503_7_gram1248_run24 := by decide +kernel

private theorem box17503_7_gram1248_run : box17503_7_gram1247_left.bind (run row17503Orientation.signs 28 0x219882a5928591a495a3a293a9439582a981938182a032a021a0a920431053a89285918490849083954384a140a1a38193814381a0818031) = box17503_7_gram1248_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x219882a5928591a495a3a293a9439582a981938182a032a021a0a920431053a89285918490849083954384a140a1a38193814381a0818031 box17503_7_gram1248_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x219882a5928591a495a3a293a9439582a981938182a032a021a0a920431053a89285918490849083 box17503_7_gram1248_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x219882a5928591a495a3a293a9439582a981938182a032a0 box17503_7_gram1248_run16_eq (box17503_7_gram1248_run24_eq)))

def box17503_7_gram1248 : Tree 11 := .close 28 0x219882a5928591a495a3a293a9439582a981938182a032a021a0a920431053a89285918490849083954384a140a1a38193814381a0818031
private theorem box17503_7_gram1248_checked : box17503_7_gram1248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1247_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1248_run (by decide +kernel)

private def box17503_7_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1247_right.bind (run row17503Orientation.signs 8 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a9819381438182a042a03280928591849083954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1249_run0 : Option (Grid 11) := box17503_7_gram1249_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1249_run0_eq : (box17503_7_gram1247_right.bind (run row17503Orientation.signs 8 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a9819381438182a042a03280928591849083954384a140a1a38193814381a0818031)) = box17503_7_gram1249_run0 := by decide +kernel

private def box17503_7_gram1249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1249_run0.bind (run row17503Orientation.signs 8 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a9819381438182a042a03280928591849083))).map Grid.toRows)
private def box17503_7_gram1249_run8 : Option (Grid 11) := box17503_7_gram1249_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1249_run8_eq : (box17503_7_gram1249_run0.bind (run row17503Orientation.signs 8 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a9819381438182a042a03280928591849083)) = box17503_7_gram1249_run8 := by decide +kernel

private def box17503_7_gram1249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1249_run8.bind (run row17503Orientation.signs 8 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a981))).map Grid.toRows)
private def box17503_7_gram1249_run16 : Option (Grid 11) := box17503_7_gram1249_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1249_run16_eq : (box17503_7_gram1249_run8.bind (run row17503Orientation.signs 8 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a981)) = box17503_7_gram1249_run16 := by decide +kernel

private def box17503_7_gram1249_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1249_run16.bind (run row17503Orientation.signs 8 0x905290323291908192319321918032402130432032a9))).map Grid.toRows)
private def box17503_7_gram1249_run24 : Option (Grid 11) := box17503_7_gram1249_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1249_run24_eq : (box17503_7_gram1249_run16.bind (run row17503Orientation.signs 8 0x905290323291908192319321918032402130432032a9)) = box17503_7_gram1249_run24 := by decide +kernel

private def box17503_7_gram1249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1249_run24.bind (run row17503Orientation.signs 3 0x905290323291))).map Grid.toRows)
private def box17503_7_gram1249_run32 : Option (Grid 11) := box17503_7_gram1249_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1249_run32_eq : (box17503_7_gram1249_run24.bind (run row17503Orientation.signs 3 0x905290323291)) = box17503_7_gram1249_run32 := by decide +kernel

private theorem box17503_7_gram1249_run : box17503_7_gram1247_right.bind (run row17503Orientation.signs 35 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a9819381438182a042a03280928591849083954384a140a1a38193814381a0818031) = box17503_7_gram1249_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a9819381438182a042a03280928591849083954384a140a1a38193814381a0818031 box17503_7_gram1249_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a9819381438182a042a03280928591849083 box17503_7_gram1249_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a981 box17503_7_gram1249_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905290323291908192319321918032402130432032a9 box17503_7_gram1249_run24_eq (box17503_7_gram1249_run32_eq))))

def box17503_7_gram1249 : Tree 11 := .close 35 0x905290323291908192319321918032402130432032a993a890a84298a28592a3a9439052a9819381438182a042a03280928591849083954384a140a1a38193814381a0818031
private theorem box17503_7_gram1249_checked : box17503_7_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1247_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1249_run (by decide +kernel)

def box17503_7_gram1247 : Tree 11 := .split 15 0x53a8a2859062605254a182a0a310431051a850a8a285918484a140a1a081 1 8 (111698619368893) box17503_7_gram1248 box17503_7_gram1249
private theorem box17503_7_gram1247_checked : box17503_7_gram1247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1243_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1247_run box17503_7_gram1247_left_eq box17503_7_gram1247_right_eq box17503_7_gram1248_checked box17503_7_gram1249_checked

def box17503_7_gram1243 : Tree 11 := .split 8 0x82a0a28551a454a182a051a851a4a041 8 10 (-58271646482077) box17503_7_gram1244 box17503_7_gram1247
private theorem box17503_7_gram1243_checked : box17503_7_gram1243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1237_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1243_run box17503_7_gram1243_left_eq box17503_7_gram1243_right_eq box17503_7_gram1244_checked box17503_7_gram1247_checked

def box17503_7_gram1237 : Tree 11 := .split 2 0xa0818031 1 10 (184985290096838) box17503_7_gram1238 box17503_7_gram1243
private theorem box17503_7_gram1237_checked : box17503_7_gram1237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1236_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1237_run box17503_7_gram1237_left_eq box17503_7_gram1237_right_eq box17503_7_gram1238_checked box17503_7_gram1243_checked

private def box17503_7_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1236_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram1250_run0 : Option (Grid 11) := box17503_7_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1250_run0_eq : (box17503_7_gram1236_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram1250_run0 := by decide +kernel

private theorem box17503_7_gram1250_run : box17503_7_gram1236_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram1250_run0 :=
  box17503_7_gram1250_run0_eq

private def box17503_7_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1250_run0 0 0 1 10 (184985290096838) false).map Grid.toRows)
private def box17503_7_gram1250_left : Option (Grid 11) := box17503_7_gram1250_leftRows.map Grid.ofRows
private theorem box17503_7_gram1250_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1250_run0 0 0 1 10 (184985290096838) false = box17503_7_gram1250_left := by decide +kernel

private def box17503_7_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1250_run0 0 0 1 10 (184985290096838) true).map Grid.toRows)
private def box17503_7_gram1250_right : Option (Grid 11) := box17503_7_gram1250_rightRows.map Grid.ofRows
private theorem box17503_7_gram1250_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1250_run0 0 0 1 10 (184985290096838) true = box17503_7_gram1250_right := by decide +kernel

private def box17503_7_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1250_left.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a1a98191a451a440a1))).map Grid.toRows)
private def box17503_7_gram1251_run0 : Option (Grid 11) := box17503_7_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1251_run0_eq : (box17503_7_gram1250_left.bind (run row17503Orientation.signs 8 0x91a451a454a1a98191a451a454a1a98191a451a440a1)) = box17503_7_gram1251_run0 := by decide +kernel

private def box17503_7_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1251_run0.bind (run row17503Orientation.signs 3 0x91a451a454a1))).map Grid.toRows)
private def box17503_7_gram1251_run8 : Option (Grid 11) := box17503_7_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1251_run8_eq : (box17503_7_gram1251_run0.bind (run row17503Orientation.signs 3 0x91a451a454a1)) = box17503_7_gram1251_run8 := by decide +kernel

private theorem box17503_7_gram1251_run : box17503_7_gram1250_left.bind (run row17503Orientation.signs 11 0x91a451a454a1a98191a451a454a1a98191a451a440a1) = box17503_7_gram1251_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a451a454a1a98191a451a454a1a98191a451a440a1 box17503_7_gram1251_run0_eq (box17503_7_gram1251_run8_eq)

private def box17503_7_gram1251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1251_run8 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1251_left : Option (Grid 11) := box17503_7_gram1251_leftRows.map Grid.ofRows
private theorem box17503_7_gram1251_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1251_run8 0 0 8 10 (-58271646482077) false = box17503_7_gram1251_left := by decide +kernel

private def box17503_7_gram1251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1251_run8 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1251_right : Option (Grid 11) := box17503_7_gram1251_rightRows.map Grid.ofRows
private theorem box17503_7_gram1251_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1251_run8 0 0 8 10 (-58271646482077) true = box17503_7_gram1251_right := by decide +kernel

private def box17503_7_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1251_left.bind (run row17503Orientation.signs 8 0x91a4a98184a184a591a487a3504354a19381438153a891a851a8a981a381))).map Grid.toRows)
private def box17503_7_gram1252_run0 : Option (Grid 11) := box17503_7_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1252_run0_eq : (box17503_7_gram1251_left.bind (run row17503Orientation.signs 8 0x91a4a98184a184a591a487a3504354a19381438153a891a851a8a981a381)) = box17503_7_gram1252_run0 := by decide +kernel

private def box17503_7_gram1252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1252_run0.bind (run row17503Orientation.signs 7 0x91a4a98184a184a591a487a35043))).map Grid.toRows)
private def box17503_7_gram1252_run8 : Option (Grid 11) := box17503_7_gram1252_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1252_run8_eq : (box17503_7_gram1252_run0.bind (run row17503Orientation.signs 7 0x91a4a98184a184a591a487a35043)) = box17503_7_gram1252_run8 := by decide +kernel

private theorem box17503_7_gram1252_run : box17503_7_gram1251_left.bind (run row17503Orientation.signs 15 0x91a4a98184a184a591a487a3504354a19381438153a891a851a8a981a381) = box17503_7_gram1252_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a4a98184a184a591a487a3504354a19381438153a891a851a8a981a381 box17503_7_gram1252_run0_eq (box17503_7_gram1252_run8_eq)

private def box17503_7_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1252_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1252_left : Option (Grid 11) := box17503_7_gram1252_leftRows.map Grid.ofRows
private theorem box17503_7_gram1252_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1252_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1252_left := by decide +kernel

private def box17503_7_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1252_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1252_right : Option (Grid 11) := box17503_7_gram1252_rightRows.map Grid.ofRows
private theorem box17503_7_gram1252_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1252_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1252_right := by decide +kernel

private def box17503_7_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1252_left.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a28591a4a94395434381408182a0a25093a850a8a94384a1a38193814381a08190318031))).map Grid.toRows)
private def box17503_7_gram1253_run0 : Option (Grid 11) := box17503_7_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1253_run0_eq : (box17503_7_gram1252_left.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a28591a4a94395434381408182a0a25093a850a8a94384a1a38193814381a08190318031)) = box17503_7_gram1253_run0 := by decide +kernel

private def box17503_7_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1253_run0.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a28591a4a94395434381408182a0a25093a850a8))).map Grid.toRows)
private def box17503_7_gram1253_run8 : Option (Grid 11) := box17503_7_gram1253_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1253_run8_eq : (box17503_7_gram1253_run0.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a28591a4a94395434381408182a0a25093a850a8)) = box17503_7_gram1253_run8 := by decide +kernel

private def box17503_7_gram1253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1253_run8.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a28591a4))).map Grid.toRows)
private def box17503_7_gram1253_run16 : Option (Grid 11) := box17503_7_gram1253_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1253_run16_eq : (box17503_7_gram1253_run8.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a28591a4)) = box17503_7_gram1253_run16 := by decide +kernel

private def box17503_7_gram1253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1253_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_7_gram1253_run24 : Option (Grid 11) := box17503_7_gram1253_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1253_run24_eq : (box17503_7_gram1253_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_7_gram1253_run24 := by decide +kernel

private theorem box17503_7_gram1253_run : box17503_7_gram1252_left.bind (run row17503Orientation.signs 25 0x4098905292a1213032a995a893a8a28591a4a94395434381408182a0a25093a850a8a94384a1a38193814381a08190318031) = box17503_7_gram1253_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098905292a1213032a995a893a8a28591a4a94395434381408182a0a25093a850a8a94384a1a38193814381a08190318031 box17503_7_gram1253_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098905292a1213032a995a893a8a28591a4a94395434381408182a0a25093a850a8 box17503_7_gram1253_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098905292a1213032a995a893a8a28591a4 box17503_7_gram1253_run16_eq (box17503_7_gram1253_run24_eq)))

def box17503_7_gram1253 : Tree 11 := .close 25 0x4098905292a1213032a995a893a8a28591a4a94395434381408182a0a25093a850a8a94384a1a38193814381a08190318031
private theorem box17503_7_gram1253_checked : box17503_7_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1252_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1253_run (by decide +kernel)

private def box17503_7_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1252_right.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a887a395a37183a94387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1254_run0 : Option (Grid 11) := box17503_7_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1254_run0_eq : (box17503_7_gram1252_right.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a887a395a37183a94387a184a140a1a38193814381a0818031)) = box17503_7_gram1254_run0 := by decide +kernel

private def box17503_7_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1254_run0.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a887a395a37183a943))).map Grid.toRows)
private def box17503_7_gram1254_run8 : Option (Grid 11) := box17503_7_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1254_run8_eq : (box17503_7_gram1254_run0.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a887a395a37183a943)) = box17503_7_gram1254_run8 := by decide +kernel

private def box17503_7_gram1254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1254_run8.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a2512150))).map Grid.toRows)
private def box17503_7_gram1254_run16 : Option (Grid 11) := box17503_7_gram1254_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1254_run16_eq : (box17503_7_gram1254_run8.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a2512150)) = box17503_7_gram1254_run16 := by decide +kernel

private def box17503_7_gram1254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1254_run16.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a3))).map Grid.toRows)
private def box17503_7_gram1254_run24 : Option (Grid 11) := box17503_7_gram1254_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1254_run24_eq : (box17503_7_gram1254_run16.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a3)) = box17503_7_gram1254_run24 := by decide +kernel

private def box17503_7_gram1254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1254_run24.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150))).map Grid.toRows)
private def box17503_7_gram1254_run32 : Option (Grid 11) := box17503_7_gram1254_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1254_run32_eq : (box17503_7_gram1254_run24.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150)) = box17503_7_gram1254_run32 := by decide +kernel

private def box17503_7_gram1254_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1254_run32.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293))).map Grid.toRows)
private def box17503_7_gram1254_run40 : Option (Grid 11) := box17503_7_gram1254_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1254_run40_eq : (box17503_7_gram1254_run32.bind (run row17503Orientation.signs 8 0x84308420432032a8409842968295a2859285a293)) = box17503_7_gram1254_run40 := by decide +kernel

private def box17503_7_gram1254_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1254_run40.bind (run row17503Orientation.signs 2 0x84308420))).map Grid.toRows)
private def box17503_7_gram1254_run48 : Option (Grid 11) := box17503_7_gram1254_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1254_run48_eq : (box17503_7_gram1254_run40.bind (run row17503Orientation.signs 2 0x84308420)) = box17503_7_gram1254_run48 := by decide +kernel

private theorem box17503_7_gram1254_run : box17503_7_gram1252_right.bind (run row17503Orientation.signs 50 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a887a395a37183a94387a184a140a1a38193814381a0818031) = box17503_7_gram1254_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a887a395a37183a94387a184a140a1a38193814381a0818031 box17503_7_gram1254_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a887a395a37183a943 box17503_7_gram1254_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a2512150 box17503_7_gram1254_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a3 box17503_7_gram1254_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150 box17503_7_gram1254_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x84308420432032a8409842968295a2859285a293 box17503_7_gram1254_run40_eq (box17503_7_gram1254_run48_eq))))))

def box17503_7_gram1254 : Tree 11 := .close 50 0x84308420432032a8409842968295a2859285a293a9439052a3714251903182a064802150321064a995a893a886a751a487a354a392a37183a94360524381a371a251215093a853a851a850a887a395a37183a94387a184a140a1a38193814381a0818031
private theorem box17503_7_gram1254_checked : box17503_7_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1252_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1254_run (by decide +kernel)

def box17503_7_gram1252 : Tree 11 := .split 15 0x91a4a98184a184a591a487a3504354a19381438153a891a851a8a981a381 1 8 (136258057965871) box17503_7_gram1253 box17503_7_gram1254
private theorem box17503_7_gram1252_checked : box17503_7_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1251_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1252_run box17503_7_gram1252_left_eq box17503_7_gram1252_right_eq box17503_7_gram1253_checked box17503_7_gram1254_checked

private def box17503_7_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1251_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a091a450a1a981a25151a891a484a1a981a081))).map Grid.toRows)
private def box17503_7_gram1255_run0 : Option (Grid 11) := box17503_7_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1255_run0_eq : (box17503_7_gram1251_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a091a450a1a981a25151a891a484a1a981a081)) = box17503_7_gram1255_run0 := by decide +kernel

private def box17503_7_gram1255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1255_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a091a4))).map Grid.toRows)
private def box17503_7_gram1255_run8 : Option (Grid 11) := box17503_7_gram1255_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1255_run8_eq : (box17503_7_gram1255_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a091a4)) = box17503_7_gram1255_run8 := by decide +kernel

private theorem box17503_7_gram1255_run : box17503_7_gram1251_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a091a450a1a981a25151a891a484a1a981a081) = box17503_7_gram1255_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a091a450a1a981a25151a891a484a1a981a081 box17503_7_gram1255_run0_eq (box17503_7_gram1255_run8_eq)

private def box17503_7_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1255_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1255_left : Option (Grid 11) := box17503_7_gram1255_leftRows.map Grid.ofRows
private theorem box17503_7_gram1255_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1255_run8 0 0 1 8 (136258057965871) false = box17503_7_gram1255_left := by decide +kernel

private def box17503_7_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1255_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1255_right : Option (Grid 11) := box17503_7_gram1255_rightRows.map Grid.ofRows
private theorem box17503_7_gram1255_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1255_run8 0 0 1 8 (136258057965871) true = box17503_7_gram1255_right := by decide +kernel

private def box17503_7_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1255_left.bind (run row17503Orientation.signs 8 0x4392934242a1432132404230213032a993a892a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1256_run0 : Option (Grid 11) := box17503_7_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1256_run0_eq : (box17503_7_gram1255_left.bind (run row17503Orientation.signs 8 0x4392934242a1432132404230213032a993a892a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031)) = box17503_7_gram1256_run0 := by decide +kernel

private def box17503_7_gram1256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1256_run0.bind (run row17503Orientation.signs 8 0x4392934242a1432132404230213032a993a892a832a84298a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_7_gram1256_run8 : Option (Grid 11) := box17503_7_gram1256_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1256_run8_eq : (box17503_7_gram1256_run0.bind (run row17503Orientation.signs 8 0x4392934242a1432132404230213032a993a892a832a84298a2859285a943954354a1a98193814381408182a0)) = box17503_7_gram1256_run8 := by decide +kernel

private def box17503_7_gram1256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1256_run8.bind (run row17503Orientation.signs 8 0x4392934242a1432132404230213032a993a892a832a84298a2859285))).map Grid.toRows)
private def box17503_7_gram1256_run16 : Option (Grid 11) := box17503_7_gram1256_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1256_run16_eq : (box17503_7_gram1256_run8.bind (run row17503Orientation.signs 8 0x4392934242a1432132404230213032a993a892a832a84298a2859285)) = box17503_7_gram1256_run16 := by decide +kernel

private def box17503_7_gram1256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1256_run16.bind (run row17503Orientation.signs 6 0x4392934242a1432132404230))).map Grid.toRows)
private def box17503_7_gram1256_run24 : Option (Grid 11) := box17503_7_gram1256_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1256_run24_eq : (box17503_7_gram1256_run16.bind (run row17503Orientation.signs 6 0x4392934242a1432132404230)) = box17503_7_gram1256_run24 := by decide +kernel

private theorem box17503_7_gram1256_run : box17503_7_gram1255_left.bind (run row17503Orientation.signs 30 0x4392934242a1432132404230213032a993a892a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031) = box17503_7_gram1256_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4392934242a1432132404230213032a993a892a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031 box17503_7_gram1256_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4392934242a1432132404230213032a993a892a832a84298a2859285a943954354a1a98193814381408182a0 box17503_7_gram1256_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4392934242a1432132404230213032a993a892a832a84298a2859285 box17503_7_gram1256_run16_eq (box17503_7_gram1256_run24_eq)))

def box17503_7_gram1256 : Tree 11 := .close 30 0x4392934242a1432132404230213032a993a892a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031
private theorem box17503_7_gram1256_checked : box17503_7_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1255_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1256_run (by decide +kernel)

private def box17503_7_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1255_right.bind (run row17503Orientation.signs 8 0x8094905292a1213032a993a8a28591a4a943954354a14381408182a093a853a891a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1257_run0 : Option (Grid 11) := box17503_7_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1257_run0_eq : (box17503_7_gram1255_right.bind (run row17503Orientation.signs 8 0x8094905292a1213032a993a8a28591a4a943954354a14381408182a093a853a891a850a8a94384a1a981a38193814381a0818031)) = box17503_7_gram1257_run0 := by decide +kernel

private def box17503_7_gram1257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1257_run0.bind (run row17503Orientation.signs 8 0x8094905292a1213032a993a8a28591a4a943954354a14381408182a093a853a891a850a8))).map Grid.toRows)
private def box17503_7_gram1257_run8 : Option (Grid 11) := box17503_7_gram1257_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1257_run8_eq : (box17503_7_gram1257_run0.bind (run row17503Orientation.signs 8 0x8094905292a1213032a993a8a28591a4a943954354a14381408182a093a853a891a850a8)) = box17503_7_gram1257_run8 := by decide +kernel

private def box17503_7_gram1257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1257_run8.bind (run row17503Orientation.signs 8 0x8094905292a1213032a993a8a28591a4a9439543))).map Grid.toRows)
private def box17503_7_gram1257_run16 : Option (Grid 11) := box17503_7_gram1257_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1257_run16_eq : (box17503_7_gram1257_run8.bind (run row17503Orientation.signs 8 0x8094905292a1213032a993a8a28591a4a9439543)) = box17503_7_gram1257_run16 := by decide +kernel

private def box17503_7_gram1257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1257_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_7_gram1257_run24 : Option (Grid 11) := box17503_7_gram1257_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1257_run24_eq : (box17503_7_gram1257_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_7_gram1257_run24 := by decide +kernel

private theorem box17503_7_gram1257_run : box17503_7_gram1255_right.bind (run row17503Orientation.signs 26 0x8094905292a1213032a993a8a28591a4a943954354a14381408182a093a853a891a850a8a94384a1a981a38193814381a0818031) = box17503_7_gram1257_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094905292a1213032a993a8a28591a4a943954354a14381408182a093a853a891a850a8a94384a1a981a38193814381a0818031 box17503_7_gram1257_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a1213032a993a8a28591a4a943954354a14381408182a093a853a891a850a8 box17503_7_gram1257_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1213032a993a8a28591a4a9439543 box17503_7_gram1257_run16_eq (box17503_7_gram1257_run24_eq)))

def box17503_7_gram1257 : Tree 11 := .close 26 0x8094905292a1213032a993a8a28591a4a943954354a14381408182a093a853a891a850a8a94384a1a981a38193814381a0818031
private theorem box17503_7_gram1257_checked : box17503_7_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1255_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1257_run (by decide +kernel)

def box17503_7_gram1255 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a091a450a1a981a25151a891a484a1a981a081 1 8 (136258057965871) box17503_7_gram1256 box17503_7_gram1257
private theorem box17503_7_gram1255_checked : box17503_7_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1251_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1255_run box17503_7_gram1255_left_eq box17503_7_gram1255_right_eq box17503_7_gram1256_checked box17503_7_gram1257_checked

def box17503_7_gram1251 : Tree 11 := .split 11 0x91a451a454a1a98191a451a454a1a98191a451a440a1 8 10 (-58271646482077) box17503_7_gram1252 box17503_7_gram1255
private theorem box17503_7_gram1251_checked : box17503_7_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1250_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1251_run box17503_7_gram1251_left_eq box17503_7_gram1251_right_eq box17503_7_gram1252_checked box17503_7_gram1255_checked

private def box17503_7_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1250_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981504353a891a451a487a354a354a1a9814381a37184a053a891a851a891a451a4718387a184a140a1a031a310))).map Grid.toRows)
private def box17503_7_gram1258_run0 : Option (Grid 11) := box17503_7_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1258_run0_eq : (box17503_7_gram1250_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981504353a891a451a487a354a354a1a9814381a37184a053a891a851a891a451a4718387a184a140a1a031a310)) = box17503_7_gram1258_run0 := by decide +kernel

private def box17503_7_gram1258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1258_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981504353a891a451a487a354a354a1a9814381a37184a053a891a851a8))).map Grid.toRows)
private def box17503_7_gram1258_run8 : Option (Grid 11) := box17503_7_gram1258_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1258_run8_eq : (box17503_7_gram1258_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981504353a891a451a487a354a354a1a9814381a37184a053a891a851a8)) = box17503_7_gram1258_run8 := by decide +kernel

private def box17503_7_gram1258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1258_run8.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981504353a891a451a487a354a3))).map Grid.toRows)
private def box17503_7_gram1258_run16 : Option (Grid 11) := box17503_7_gram1258_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1258_run16_eq : (box17503_7_gram1258_run8.bind (run row17503Orientation.signs 8 0x91a4a98191a4a981504353a891a451a487a354a3)) = box17503_7_gram1258_run16 := by decide +kernel

private def box17503_7_gram1258_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1258_run16.bind (run row17503Orientation.signs 2 0x91a4a981))).map Grid.toRows)
private def box17503_7_gram1258_run24 : Option (Grid 11) := box17503_7_gram1258_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1258_run24_eq : (box17503_7_gram1258_run16.bind (run row17503Orientation.signs 2 0x91a4a981)) = box17503_7_gram1258_run24 := by decide +kernel

private theorem box17503_7_gram1258_run : box17503_7_gram1250_right.bind (run row17503Orientation.signs 26 0x91a4a98191a4a981504353a891a451a487a354a354a1a9814381a37184a053a891a851a891a451a4718387a184a140a1a031a310) = box17503_7_gram1258_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91a4a98191a4a981504353a891a451a487a354a354a1a9814381a37184a053a891a851a891a451a4718387a184a140a1a031a310 box17503_7_gram1258_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91a4a98191a4a981504353a891a451a487a354a354a1a9814381a37184a053a891a851a8 box17503_7_gram1258_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91a4a98191a4a981504353a891a451a487a354a3 box17503_7_gram1258_run16_eq (box17503_7_gram1258_run24_eq)))

private def box17503_7_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1258_run24 0 0 8 10 (-58271646482077) false).map Grid.toRows)
private def box17503_7_gram1258_left : Option (Grid 11) := box17503_7_gram1258_leftRows.map Grid.ofRows
private theorem box17503_7_gram1258_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1258_run24 0 0 8 10 (-58271646482077) false = box17503_7_gram1258_left := by decide +kernel

private def box17503_7_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1258_run24 0 0 8 10 (-58271646482077) true).map Grid.toRows)
private def box17503_7_gram1258_right : Option (Grid 11) := box17503_7_gram1258_rightRows.map Grid.ofRows
private theorem box17503_7_gram1258_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1258_run24 0 0 8 10 (-58271646482077) true = box17503_7_gram1258_right := by decide +kernel

private def box17503_7_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1258_left.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381a371a271215093a853a851a850a886a77183a94387a184a140a1a9819381a081))).map Grid.toRows)
private def box17503_7_gram1259_run0 : Option (Grid 11) := box17503_7_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1259_run0_eq : (box17503_7_gram1258_left.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381a371a271215093a853a851a850a886a77183a94387a184a140a1a9819381a081)) = box17503_7_gram1259_run0 := by decide +kernel

private def box17503_7_gram1259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1259_run0.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381a371a271215093a853a851a850a886a7))).map Grid.toRows)
private def box17503_7_gram1259_run8 : Option (Grid 11) := box17503_7_gram1259_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1259_run8_eq : (box17503_7_gram1259_run0.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381a371a271215093a853a851a850a886a7)) = box17503_7_gram1259_run8 := by decide +kernel

private def box17503_7_gram1259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1259_run8.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381))).map Grid.toRows)
private def box17503_7_gram1259_run16 : Option (Grid 11) := box17503_7_gram1259_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1259_run16_eq : (box17503_7_gram1259_run8.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381)) = box17503_7_gram1259_run16 := by decide +kernel

private def box17503_7_gram1259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1259_run16.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a8))).map Grid.toRows)
private def box17503_7_gram1259_run24 : Option (Grid 11) := box17503_7_gram1259_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1259_run24_eq : (box17503_7_gram1259_run16.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a8)) = box17503_7_gram1259_run24 := by decide +kernel

private def box17503_7_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1259_run24.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a94390529271))).map Grid.toRows)
private def box17503_7_gram1259_run32 : Option (Grid 11) := box17503_7_gram1259_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1259_run32_eq : (box17503_7_gram1259_run24.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a94390529271)) = box17503_7_gram1259_run32 := by decide +kernel

private def box17503_7_gram1259_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1259_run32.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8))).map Grid.toRows)
private def box17503_7_gram1259_run40 : Option (Grid 11) := box17503_7_gram1259_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1259_run40_eq : (box17503_7_gram1259_run32.bind (run row17503Orientation.signs 8 0x8132329192319321918021808240324091302130432093a8)) = box17503_7_gram1259_run40 := by decide +kernel

private def box17503_7_gram1259_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1259_run40.bind (run row17503Orientation.signs 4 0x8132329192319321))).map Grid.toRows)
private def box17503_7_gram1259_run48 : Option (Grid 11) := box17503_7_gram1259_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1259_run48_eq : (box17503_7_gram1259_run40.bind (run row17503Orientation.signs 4 0x8132329192319321)) = box17503_7_gram1259_run48 := by decide +kernel

private theorem box17503_7_gram1259_run : box17503_7_gram1258_left.bind (run row17503Orientation.signs 52 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381a371a271215093a853a851a850a886a77183a94387a184a140a1a9819381a081) = box17503_7_gram1259_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381a371a271215093a853a851a850a886a77183a94387a184a140a1a9819381a081 box17503_7_gram1259_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381a371a271215093a853a851a850a886a7 box17503_7_gram1259_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381 box17503_7_gram1259_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a8 box17503_7_gram1259_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a94390529271 box17503_7_gram1259_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x8132329192319321918021808240324091302130432093a8 box17503_7_gram1259_run40_eq (box17503_7_gram1259_run48_eq))))))

def box17503_7_gram1259 : Tree 11 := .close 52 0x8132329192319321918021808240324091302130432093a8429682953295928591a4a9439052927142519231903182a0648095a893a853a891a451a495a354a3a943605297814381a371a271215093a853a851a850a886a77183a94387a184a140a1a9819381a081
private theorem box17503_7_gram1259_checked : box17503_7_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1258_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1259_run (by decide +kernel)

private def box17503_7_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1258_right.bind (run row17503Orientation.signs 4 0x53a891a891a4a981))).map Grid.toRows)
private def box17503_7_gram1260_run0 : Option (Grid 11) := box17503_7_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1260_run0_eq : (box17503_7_gram1258_right.bind (run row17503Orientation.signs 4 0x53a891a891a4a981)) = box17503_7_gram1260_run0 := by decide +kernel

private theorem box17503_7_gram1260_run : box17503_7_gram1258_right.bind (run row17503Orientation.signs 4 0x53a891a891a4a981) = box17503_7_gram1260_run0 :=
  box17503_7_gram1260_run0_eq

private def box17503_7_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1260_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram1260_left : Option (Grid 11) := box17503_7_gram1260_leftRows.map Grid.ofRows
private theorem box17503_7_gram1260_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1260_run0 0 0 1 8 (136258057965871) false = box17503_7_gram1260_left := by decide +kernel

private def box17503_7_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1260_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram1260_right : Option (Grid 11) := box17503_7_gram1260_rightRows.map Grid.ofRows
private theorem box17503_7_gram1260_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1260_run0 0 0 1 8 (136258057965871) true = box17503_7_gram1260_right := by decide +kernel

private def box17503_7_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1260_left.bind (run row17503Orientation.signs 8 0x8094409390524081923191802130321032a995a893a890a8a285a94390524381923182a0a250215095a893a851a850a891a490a495a3a94384a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1261_run0 : Option (Grid 11) := box17503_7_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1261_run0_eq : (box17503_7_gram1260_left.bind (run row17503Orientation.signs 8 0x8094409390524081923191802130321032a995a893a890a8a285a94390524381923182a0a250215095a893a851a850a891a490a495a3a94384a193814381a0818031)) = box17503_7_gram1261_run0 := by decide +kernel

private def box17503_7_gram1261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1261_run0.bind (run row17503Orientation.signs 8 0x8094409390524081923191802130321032a995a893a890a8a285a94390524381923182a0a250215095a893a851a850a891a4))).map Grid.toRows)
private def box17503_7_gram1261_run8 : Option (Grid 11) := box17503_7_gram1261_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1261_run8_eq : (box17503_7_gram1261_run0.bind (run row17503Orientation.signs 8 0x8094409390524081923191802130321032a995a893a890a8a285a94390524381923182a0a250215095a893a851a850a891a4)) = box17503_7_gram1261_run8 := by decide +kernel

private def box17503_7_gram1261_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1261_run8.bind (run row17503Orientation.signs 8 0x8094409390524081923191802130321032a995a893a890a8a285a943905243819231))).map Grid.toRows)
private def box17503_7_gram1261_run16 : Option (Grid 11) := box17503_7_gram1261_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1261_run16_eq : (box17503_7_gram1261_run8.bind (run row17503Orientation.signs 8 0x8094409390524081923191802130321032a995a893a890a8a285a943905243819231)) = box17503_7_gram1261_run16 := by decide +kernel

private def box17503_7_gram1261_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1261_run16.bind (run row17503Orientation.signs 8 0x8094409390524081923191802130321032a9))).map Grid.toRows)
private def box17503_7_gram1261_run24 : Option (Grid 11) := box17503_7_gram1261_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1261_run24_eq : (box17503_7_gram1261_run16.bind (run row17503Orientation.signs 8 0x8094409390524081923191802130321032a9)) = box17503_7_gram1261_run24 := by decide +kernel

private def box17503_7_gram1261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1261_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_7_gram1261_run32 : Option (Grid 11) := box17503_7_gram1261_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1261_run32_eq : (box17503_7_gram1261_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_7_gram1261_run32 := by decide +kernel

private theorem box17503_7_gram1261_run : box17503_7_gram1260_left.bind (run row17503Orientation.signs 33 0x8094409390524081923191802130321032a995a893a890a8a285a94390524381923182a0a250215095a893a851a850a891a490a495a3a94384a193814381a0818031) = box17503_7_gram1261_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094409390524081923191802130321032a995a893a890a8a285a94390524381923182a0a250215095a893a851a850a891a490a495a3a94384a193814381a0818031 box17503_7_gram1261_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094409390524081923191802130321032a995a893a890a8a285a94390524381923182a0a250215095a893a851a850a891a4 box17503_7_gram1261_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094409390524081923191802130321032a995a893a890a8a285a943905243819231 box17503_7_gram1261_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094409390524081923191802130321032a9 box17503_7_gram1261_run24_eq (box17503_7_gram1261_run32_eq))))

def box17503_7_gram1261 : Tree 11 := .close 33 0x8094409390524081923191802130321032a995a893a890a8a285a94390524381923182a0a250215095a893a851a850a891a490a495a3a94384a193814381a0818031
private theorem box17503_7_gram1261_checked : box17503_7_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1260_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1261_run (by decide +kernel)

private def box17503_7_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1260_right.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3a9434381a37182a0a25093a891a850a87183a94387a184a193814381a0818031))).map Grid.toRows)
private def box17503_7_gram1262_run0 : Option (Grid 11) := box17503_7_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1262_run0_eq : (box17503_7_gram1260_right.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3a9434381a37182a0a25093a891a850a87183a94387a184a193814381a0818031)) = box17503_7_gram1262_run0 := by decide +kernel

private def box17503_7_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1262_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3a9434381a37182a0a25093a891a850a8))).map Grid.toRows)
private def box17503_7_gram1262_run8 : Option (Grid 11) := box17503_7_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1262_run8_eq : (box17503_7_gram1262_run0.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3a9434381a37182a0a25093a891a850a8)) = box17503_7_gram1262_run8 := by decide +kernel

private def box17503_7_gram1262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1262_run8.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3))).map Grid.toRows)
private def box17503_7_gram1262_run16 : Option (Grid 11) := box17503_7_gram1262_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1262_run16_eq : (box17503_7_gram1262_run8.bind (run row17503Orientation.signs 8 0x321032a993a821988295a285928591a495a3)) = box17503_7_gram1262_run16 := by decide +kernel

private def box17503_7_gram1262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1262_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram1262_run24 : Option (Grid 11) := box17503_7_gram1262_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1262_run24_eq : (box17503_7_gram1262_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram1262_run24 := by decide +kernel

private theorem box17503_7_gram1262_run : box17503_7_gram1260_right.bind (run row17503Orientation.signs 25 0x321032a993a821988295a285928591a495a3a9434381a37182a0a25093a891a850a87183a94387a184a193814381a0818031) = box17503_7_gram1262_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a993a821988295a285928591a495a3a9434381a37182a0a25093a891a850a87183a94387a184a193814381a0818031 box17503_7_gram1262_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a993a821988295a285928591a495a3a9434381a37182a0a25093a891a850a8 box17503_7_gram1262_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a993a821988295a285928591a495a3 box17503_7_gram1262_run16_eq (box17503_7_gram1262_run24_eq)))

def box17503_7_gram1262 : Tree 11 := .close 25 0x321032a993a821988295a285928591a495a3a9434381a37182a0a25093a891a850a87183a94387a184a193814381a0818031
private theorem box17503_7_gram1262_checked : box17503_7_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1260_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1262_run (by decide +kernel)

def box17503_7_gram1260 : Tree 11 := .split 4 0x53a891a891a4a981 1 8 (136258057965871) box17503_7_gram1261 box17503_7_gram1262
private theorem box17503_7_gram1260_checked : box17503_7_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1258_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1260_run box17503_7_gram1260_left_eq box17503_7_gram1260_right_eq box17503_7_gram1261_checked box17503_7_gram1262_checked

def box17503_7_gram1258 : Tree 11 := .split 26 0x91a4a98191a4a981504353a891a451a487a354a354a1a9814381a37184a053a891a851a891a451a4718387a184a140a1a031a310 8 10 (-58271646482077) box17503_7_gram1259 box17503_7_gram1260
private theorem box17503_7_gram1258_checked : box17503_7_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1250_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1258_run box17503_7_gram1258_left_eq box17503_7_gram1258_right_eq box17503_7_gram1259_checked box17503_7_gram1260_checked

def box17503_7_gram1250 : Tree 11 := .split 1 0x8031 1 10 (184985290096838) box17503_7_gram1251 box17503_7_gram1258
private theorem box17503_7_gram1250_checked : box17503_7_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1236_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1250_run box17503_7_gram1250_left_eq box17503_7_gram1250_right_eq box17503_7_gram1251_checked box17503_7_gram1258_checked

def box17503_7_gram1236 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram1237 box17503_7_gram1250
theorem box17503_7_gram1236_checked : box17503_7_gram1236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1214_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1236_run box17503_7_gram1236_left_eq box17503_7_gram1236_right_eq box17503_7_gram1237_checked box17503_7_gram1250_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
