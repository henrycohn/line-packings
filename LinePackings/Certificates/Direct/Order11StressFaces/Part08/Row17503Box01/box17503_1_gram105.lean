module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram71_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_1_gram105_run0 : Option (Grid 11) := box17503_1_gram105_run0Rows.map Grid.ofRows
private theorem box17503_1_gram105_run0_eq : (box17503_1_gram71_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_1_gram105_run0 := by decide +kernel

private theorem box17503_1_gram105_run : box17503_1_gram71_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_1_gram105_run0 :=
  box17503_1_gram105_run0_eq

private def box17503_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram105_run0 0 0 1 10 (65487321938682) false).map Grid.toRows)
private def box17503_1_gram105_left : Option (Grid 11) := box17503_1_gram105_leftRows.map Grid.ofRows
private theorem box17503_1_gram105_left_eq : splitChild? row17503Orientation.signs box17503_1_gram105_run0 0 0 1 10 (65487321938682) false = box17503_1_gram105_left := by decide +kernel

private def box17503_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram105_run0 0 0 1 10 (65487321938682) true).map Grid.toRows)
private def box17503_1_gram105_right : Option (Grid 11) := box17503_1_gram105_rightRows.map Grid.ofRows
private theorem box17503_1_gram105_right_eq : splitChild? row17503Orientation.signs box17503_1_gram105_run0 0 0 1 10 (65487321938682) true = box17503_1_gram105_right := by decide +kernel

private def box17503_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram105_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_1_gram106_run0 : Option (Grid 11) := box17503_1_gram106_run0Rows.map Grid.ofRows
private theorem box17503_1_gram106_run0_eq : (box17503_1_gram105_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_1_gram106_run0 := by decide +kernel

private theorem box17503_1_gram106_run : box17503_1_gram105_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_1_gram106_run0 :=
  box17503_1_gram106_run0_eq

private def box17503_1_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram106_run0 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram106_left : Option (Grid 11) := box17503_1_gram106_leftRows.map Grid.ofRows
private theorem box17503_1_gram106_left_eq : splitChild? row17503Orientation.signs box17503_1_gram106_run0 0 0 8 10 (-169159435637610) false = box17503_1_gram106_left := by decide +kernel

private def box17503_1_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram106_run0 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram106_right : Option (Grid 11) := box17503_1_gram106_rightRows.map Grid.ofRows
private theorem box17503_1_gram106_right_eq : splitChild? row17503Orientation.signs box17503_1_gram106_run0 0 0 8 10 (-169159435637610) true = box17503_1_gram106_right := by decide +kernel

private def box17503_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram106_left.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_1_gram107_run0 : Option (Grid 11) := box17503_1_gram107_run0Rows.map Grid.ofRows
private theorem box17503_1_gram107_run0_eq : (box17503_1_gram106_left.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_1_gram107_run0 := by decide +kernel

private theorem box17503_1_gram107_run : box17503_1_gram106_left.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_1_gram107_run0 :=
  box17503_1_gram107_run0_eq

private def box17503_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram107_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram107_left : Option (Grid 11) := box17503_1_gram107_leftRows.map Grid.ofRows
private theorem box17503_1_gram107_left_eq : splitChild? row17503Orientation.signs box17503_1_gram107_run0 0 0 1 8 (170019590148610) false = box17503_1_gram107_left := by decide +kernel

private def box17503_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram107_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram107_right : Option (Grid 11) := box17503_1_gram107_rightRows.map Grid.ofRows
private theorem box17503_1_gram107_right_eq : splitChild? row17503Orientation.signs box17503_1_gram107_run0 0 0 1 8 (170019590148610) true = box17503_1_gram107_right := by decide +kernel

private def box17503_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram107_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98090a1a0414031a98090a14381a0414031908384a1a98193814381a0818031))).map Grid.toRows)
private def box17503_1_gram108_run0 : Option (Grid 11) := box17503_1_gram108_run0Rows.map Grid.ofRows
private theorem box17503_1_gram108_run0_eq : (box17503_1_gram107_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98090a1a0414031a98090a14381a0414031908384a1a98193814381a0818031)) = box17503_1_gram108_run0 := by decide +kernel

private def box17503_1_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram108_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98090a1a0414031a98090a14381a041))).map Grid.toRows)
private def box17503_1_gram108_run8 : Option (Grid 11) := box17503_1_gram108_run8Rows.map Grid.ofRows
private theorem box17503_1_gram108_run8_eq : (box17503_1_gram108_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1a98090a1a0414031a98090a14381a041)) = box17503_1_gram108_run8 := by decide +kernel

private def box17503_1_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram108_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1))).map Grid.toRows)
private def box17503_1_gram108_run16 : Option (Grid 11) := box17503_1_gram108_run16Rows.map Grid.ofRows
private theorem box17503_1_gram108_run16_eq : (box17503_1_gram108_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312130321021a9927697a1)) = box17503_1_gram108_run16 := by decide +kernel

private def box17503_1_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram108_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_1_gram108_run24 : Option (Grid 11) := box17503_1_gram108_run24Rows.map Grid.ofRows
private theorem box17503_1_gram108_run24_eq : (box17503_1_gram108_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_1_gram108_run24 := by decide +kernel

private theorem box17503_1_gram108_run : box17503_1_gram107_left.bind (run row17503Orientation.signs 26 0x21a77296a28592a182312130321021a9927697a1a98090a1a0414031a98090a14381a0414031908384a1a98193814381a0818031) = box17503_1_gram108_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a28592a182312130321021a9927697a1a98090a1a0414031a98090a14381a0414031908384a1a98193814381a0818031 box17503_1_gram108_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a28592a182312130321021a9927697a1a98090a1a0414031a98090a14381a041 box17503_1_gram108_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a182312130321021a9927697a1 box17503_1_gram108_run16_eq (box17503_1_gram108_run24_eq)))

def box17503_1_gram108 : Tree 11 := .close 26 0x21a77296a28592a182312130321021a9927697a1a98090a1a0414031a98090a14381a0414031908384a1a98193814381a0818031
private theorem box17503_1_gram108_checked : box17503_1_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram108_run (by decide +kernel)

private def box17503_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram107_right.bind (run row17503Orientation.signs 8 0xa85282312130a210321021a99276a98497a184a1a981a0818431))).map Grid.toRows)
private def box17503_1_gram109_run0 : Option (Grid 11) := box17503_1_gram109_run0Rows.map Grid.ofRows
private theorem box17503_1_gram109_run0_eq : (box17503_1_gram107_right.bind (run row17503Orientation.signs 8 0xa85282312130a210321021a99276a98497a184a1a981a0818431)) = box17503_1_gram109_run0 := by decide +kernel

private def box17503_1_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram109_run0.bind (run row17503Orientation.signs 5 0xa85282312130a2103210))).map Grid.toRows)
private def box17503_1_gram109_run8 : Option (Grid 11) := box17503_1_gram109_run8Rows.map Grid.ofRows
private theorem box17503_1_gram109_run8_eq : (box17503_1_gram109_run0.bind (run row17503Orientation.signs 5 0xa85282312130a2103210)) = box17503_1_gram109_run8 := by decide +kernel

private theorem box17503_1_gram109_run : box17503_1_gram107_right.bind (run row17503Orientation.signs 13 0xa85282312130a210321021a99276a98497a184a1a981a0818431) = box17503_1_gram109_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa85282312130a210321021a99276a98497a184a1a981a0818431 box17503_1_gram109_run0_eq (box17503_1_gram109_run8_eq)

def box17503_1_gram109 : Tree 11 := .close 13 0xa85282312130a210321021a99276a98497a184a1a981a0818431
private theorem box17503_1_gram109_checked : box17503_1_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram107_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram109_run (by decide +kernel)

def box17503_1_gram107 : Tree 11 := .split 2 0x91a884a1 1 8 (170019590148610) box17503_1_gram108 box17503_1_gram109
private theorem box17503_1_gram107_checked : box17503_1_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram106_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram107_run box17503_1_gram107_left_eq box17503_1_gram107_right_eq box17503_1_gram108_checked box17503_1_gram109_checked

private def box17503_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram106_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_1_gram110_run0 : Option (Grid 11) := box17503_1_gram110_run0Rows.map Grid.ofRows
private theorem box17503_1_gram110_run0_eq : (box17503_1_gram106_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_1_gram110_run0 := by decide +kernel

private theorem box17503_1_gram110_run : box17503_1_gram106_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_1_gram110_run0 :=
  box17503_1_gram110_run0_eq

private def box17503_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram110_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram110_left : Option (Grid 11) := box17503_1_gram110_leftRows.map Grid.ofRows
private theorem box17503_1_gram110_left_eq : splitChild? row17503Orientation.signs box17503_1_gram110_run0 0 0 1 8 (170019590148610) false = box17503_1_gram110_left := by decide +kernel

private def box17503_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram110_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram110_right : Option (Grid 11) := box17503_1_gram110_rightRows.map Grid.ofRows
private theorem box17503_1_gram110_right_eq : splitChild? row17503Orientation.signs box17503_1_gram110_run0 0 0 1 8 (170019590148610) true = box17503_1_gram110_right := by decide +kernel

private def box17503_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram110_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_1_gram111_run0 : Option (Grid 11) := box17503_1_gram111_run0Rows.map Grid.ofRows
private theorem box17503_1_gram111_run0_eq : (box17503_1_gram110_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_1_gram111_run0 := by decide +kernel

private theorem box17503_1_gram111_run : box17503_1_gram110_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_1_gram111_run0 :=
  box17503_1_gram111_run0_eq

private def box17503_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram111_run0 0 0 1 10 (52528307726316) false).map Grid.toRows)
private def box17503_1_gram111_left : Option (Grid 11) := box17503_1_gram111_leftRows.map Grid.ofRows
private theorem box17503_1_gram111_left_eq : splitChild? row17503Orientation.signs box17503_1_gram111_run0 0 0 1 10 (52528307726316) false = box17503_1_gram111_left := by decide +kernel

private def box17503_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram111_run0 0 0 1 10 (52528307726316) true).map Grid.toRows)
private def box17503_1_gram111_right : Option (Grid 11) := box17503_1_gram111_rightRows.map Grid.ofRows
private theorem box17503_1_gram111_right_eq : splitChild? row17503Orientation.signs box17503_1_gram111_run0 0 0 1 10 (52528307726316) true = box17503_1_gram111_right := by decide +kernel

private def box17503_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram111_left.bind (run row17503Orientation.signs 7 0x512050a8918472a1a081a341a041))).map Grid.toRows)
private def box17503_1_gram112_run0 : Option (Grid 11) := box17503_1_gram112_run0Rows.map Grid.ofRows
private theorem box17503_1_gram112_run0_eq : (box17503_1_gram111_left.bind (run row17503Orientation.signs 7 0x512050a8918472a1a081a341a041)) = box17503_1_gram112_run0 := by decide +kernel

private theorem box17503_1_gram112_run : box17503_1_gram111_left.bind (run row17503Orientation.signs 7 0x512050a8918472a1a081a341a041) = box17503_1_gram112_run0 :=
  box17503_1_gram112_run0_eq

private def box17503_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram112_run0 0 0 8 10 (-156200421425244) false).map Grid.toRows)
private def box17503_1_gram112_left : Option (Grid 11) := box17503_1_gram112_leftRows.map Grid.ofRows
private theorem box17503_1_gram112_left_eq : splitChild? row17503Orientation.signs box17503_1_gram112_run0 0 0 8 10 (-156200421425244) false = box17503_1_gram112_left := by decide +kernel

private def box17503_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram112_run0 0 0 8 10 (-156200421425244) true).map Grid.toRows)
private def box17503_1_gram112_right : Option (Grid 11) := box17503_1_gram112_rightRows.map Grid.ofRows
private theorem box17503_1_gram112_right_eq : splitChild? row17503Orientation.signs box17503_1_gram112_run0 0 0 8 10 (-156200421425244) true = box17503_1_gram112_right := by decide +kernel

private def box17503_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram112_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a892769062605297a190a1a9419041512050a89276918497a184a1a981a081))).map Grid.toRows)
private def box17503_1_gram113_run0 : Option (Grid 11) := box17503_1_gram113_run0Rows.map Grid.ofRows
private theorem box17503_1_gram113_run0_eq : (box17503_1_gram112_left.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a892769062605297a190a1a9419041512050a89276918497a184a1a981a081)) = box17503_1_gram113_run0 := by decide +kernel

private def box17503_1_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram113_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a892769062605297a190a1a9419041))).map Grid.toRows)
private def box17503_1_gram113_run8 : Option (Grid 11) := box17503_1_gram113_run8Rows.map Grid.ofRows
private theorem box17503_1_gram113_run8_eq : (box17503_1_gram113_run0.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a951a892769062605297a190a1a9419041)) = box17503_1_gram113_run8 := by decide +kernel

private def box17503_1_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram113_run8.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a9))).map Grid.toRows)
private def box17503_1_gram113_run16 : Option (Grid 11) := box17503_1_gram113_run16Rows.map Grid.ofRows
private theorem box17503_1_gram113_run16_eq : (box17503_1_gram113_run8.bind (run row17503Orientation.signs 8 0x729697a192a172a1a251a9802130321021a9)) = box17503_1_gram113_run16 := by decide +kernel

private def box17503_1_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram113_run16.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_1_gram113_run24 : Option (Grid 11) := box17503_1_gram113_run24Rows.map Grid.ofRows
private theorem box17503_1_gram113_run24_eq : (box17503_1_gram113_run16.bind (run row17503Orientation.signs 1 0x7296)) = box17503_1_gram113_run24 := by decide +kernel

private theorem box17503_1_gram113_run : box17503_1_gram112_left.bind (run row17503Orientation.signs 25 0x729697a192a172a1a251a9802130321021a951a892769062605297a190a1a9419041512050a89276918497a184a1a981a081) = box17503_1_gram113_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x729697a192a172a1a251a9802130321021a951a892769062605297a190a1a9419041512050a89276918497a184a1a981a081 box17503_1_gram113_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x729697a192a172a1a251a9802130321021a951a892769062605297a190a1a9419041 box17503_1_gram113_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x729697a192a172a1a251a9802130321021a9 box17503_1_gram113_run16_eq (box17503_1_gram113_run24_eq)))

def box17503_1_gram113 : Tree 11 := .close 25 0x729697a192a172a1a251a9802130321021a951a892769062605297a190a1a9419041512050a89276918497a184a1a981a081
private theorem box17503_1_gram113_checked : box17503_1_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram112_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram113_run (by decide +kernel)

private def box17503_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram112_right.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a471a487a175a174a154a172a174814381a25151a850a8a98487a384a1a381a081))).map Grid.toRows)
private def box17503_1_gram114_run0 : Option (Grid 11) := box17503_1_gram114_run0Rows.map Grid.ofRows
private theorem box17503_1_gram114_run0_eq : (box17503_1_gram112_right.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a471a487a175a174a154a172a174814381a25151a850a8a98487a384a1a381a081)) = box17503_1_gram114_run0 := by decide +kernel

private def box17503_1_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram114_run0.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a471a487a175a174a154a172a174814381))).map Grid.toRows)
private def box17503_1_gram114_run8 : Option (Grid 11) := box17503_1_gram114_run8Rows.map Grid.ofRows
private theorem box17503_1_gram114_run8_eq : (box17503_1_gram114_run0.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a471a487a175a174a154a172a174814381)) = box17503_1_gram114_run8 := by decide +kernel

private def box17503_1_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram114_run8.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a4))).map Grid.toRows)
private def box17503_1_gram114_run16 : Option (Grid 11) := box17503_1_gram114_run16Rows.map Grid.ofRows
private theorem box17503_1_gram114_run16_eq : (box17503_1_gram114_run8.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a4)) = box17503_1_gram114_run16 := by decide +kernel

private def box17503_1_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram114_run16.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823121a05120))).map Grid.toRows)
private def box17503_1_gram114_run24 : Option (Grid 11) := box17503_1_gram114_run24Rows.map Grid.ofRows
private theorem box17503_1_gram114_run24_eq : (box17503_1_gram114_run16.bind (run row17503Orientation.signs 8 0x843242a13271a25172514251823121a05120)) = box17503_1_gram114_run24 := by decide +kernel

private def box17503_1_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram114_run24.bind (run row17503Orientation.signs 1 0x8432))).map Grid.toRows)
private def box17503_1_gram114_run32 : Option (Grid 11) := box17503_1_gram114_run32Rows.map Grid.ofRows
private theorem box17503_1_gram114_run32_eq : (box17503_1_gram114_run24.bind (run row17503Orientation.signs 1 0x8432)) = box17503_1_gram114_run32 := by decide +kernel

private theorem box17503_1_gram114_run : box17503_1_gram112_right.bind (run row17503Orientation.signs 33 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a471a487a175a174a154a172a174814381a25151a850a8a98487a384a1a381a081) = box17503_1_gram114_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a471a487a175a174a154a172a174814381a25151a850a8a98487a384a1a381a081 box17503_1_gram114_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a471a487a175a174a154a172a174814381 box17503_1_gram114_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a4 box17503_1_gram114_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x843242a13271a25172514251823121a05120 box17503_1_gram114_run24_eq (box17503_1_gram114_run32_eq))))

def box17503_1_gram114 : Tree 11 := .close 33 0x843242a13271a25172514251823121a05120a210321021a942985187927682a597a471a487a175a174a154a172a174814381a25151a850a8a98487a384a1a381a081
private theorem box17503_1_gram114_checked : box17503_1_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram112_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram114_run (by decide +kernel)

def box17503_1_gram112 : Tree 11 := .split 7 0x512050a8918472a1a081a341a041 8 10 (-156200421425244) box17503_1_gram113 box17503_1_gram114
private theorem box17503_1_gram112_checked : box17503_1_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram111_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram112_run box17503_1_gram112_left_eq box17503_1_gram112_right_eq box17503_1_gram113_checked box17503_1_gram114_checked

private def box17503_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram111_right.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1))).map Grid.toRows)
private def box17503_1_gram115_run0 : Option (Grid 11) := box17503_1_gram115_run0Rows.map Grid.ofRows
private theorem box17503_1_gram115_run0_eq : (box17503_1_gram111_right.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1)) = box17503_1_gram115_run0 := by decide +kernel

private theorem box17503_1_gram115_run : box17503_1_gram111_right.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1) = box17503_1_gram115_run0 :=
  box17503_1_gram115_run0_eq

private def box17503_1_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram115_run0 0 0 8 10 (-156200421425244) false).map Grid.toRows)
private def box17503_1_gram115_left : Option (Grid 11) := box17503_1_gram115_leftRows.map Grid.ofRows
private theorem box17503_1_gram115_left_eq : splitChild? row17503Orientation.signs box17503_1_gram115_run0 0 0 8 10 (-156200421425244) false = box17503_1_gram115_left := by decide +kernel

private def box17503_1_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram115_run0 0 0 8 10 (-156200421425244) true).map Grid.toRows)
private def box17503_1_gram115_right : Option (Grid 11) := box17503_1_gram115_rightRows.map Grid.ofRows
private theorem box17503_1_gram115_right_eq : splitChild? row17503Orientation.signs box17503_1_gram115_run0 0 0 8 10 (-156200421425244) true = box17503_1_gram115_right := by decide +kernel

private def box17503_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram115_left.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_1_gram116_run0 : Option (Grid 11) := box17503_1_gram116_run0Rows.map Grid.ofRows
private theorem box17503_1_gram116_run0_eq : (box17503_1_gram115_left.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a1a081)) = box17503_1_gram116_run0 := by decide +kernel

private def box17503_1_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram116_run0.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4745375a154a190a193814381a9419041))).map Grid.toRows)
private def box17503_1_gram116_run8 : Option (Grid 11) := box17503_1_gram116_run8Rows.map Grid.ofRows
private theorem box17503_1_gram116_run8_eq : (box17503_1_gram116_run0.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4745375a154a190a193814381a9419041)) = box17503_1_gram116_run8 := by decide +kernel

private def box17503_1_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram116_run8.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4))).map Grid.toRows)
private def box17503_1_gram116_run16 : Option (Grid 11) := box17503_1_gram116_run16Rows.map Grid.ofRows
private theorem box17503_1_gram116_run16_eq : (box17503_1_gram116_run8.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4)) = box17503_1_gram116_run16 := by decide +kernel

private def box17503_1_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram116_run16.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a1))).map Grid.toRows)
private def box17503_1_gram116_run24 : Option (Grid 11) := box17503_1_gram116_run24Rows.map Grid.ofRows
private theorem box17503_1_gram116_run24_eq : (box17503_1_gram116_run16.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a1)) = box17503_1_gram116_run24 := by decide +kernel

private def box17503_1_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram116_run24.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a980213051203210))).map Grid.toRows)
private def box17503_1_gram116_run32 : Option (Grid 11) := box17503_1_gram116_run32Rows.map Grid.ofRows
private theorem box17503_1_gram116_run32_eq : (box17503_1_gram116_run24.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a980213051203210)) = box17503_1_gram116_run32 := by decide +kernel

private def box17503_1_gram116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram116_run32.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a9729642969276))).map Grid.toRows)
private def box17503_1_gram116_run40 : Option (Grid 11) := box17503_1_gram116_run40Rows.map Grid.ofRows
private theorem box17503_1_gram116_run40_eq : (box17503_1_gram116_run32.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251425121305120321021a9729642969276)) = box17503_1_gram116_run40 := by decide +kernel

private def box17503_1_gram116_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram116_run40.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251))).map Grid.toRows)
private def box17503_1_gram116_run48 : Option (Grid 11) := box17503_1_gram116_run48Rows.map Grid.ofRows
private theorem box17503_1_gram116_run48_eq : (box17503_1_gram116_run40.bind (run row17503Orientation.signs 8 0x426342534392637254a172a142a1a251)) = box17503_1_gram116_run48 := by decide +kernel

private theorem box17503_1_gram116_run : box17503_1_gram115_left.bind (run row17503Orientation.signs 56 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a1a081) = box17503_1_gram116_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a1a081 box17503_1_gram116_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4745375a154a190a193814381a9419041 box17503_1_gram116_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4 box17503_1_gram116_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a1 box17503_1_gram116_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a980213051203210 box17503_1_gram116_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x426342534392637254a172a142a1a251425121305120321021a9729642969276 box17503_1_gram116_run40_eq (box17503_1_gram116_run48_eq))))))

def box17503_1_gram116 : Tree 11 := .close 56 0x426342534392637254a172a142a1a251425121305120321021a972964296927697a154a192a172a1a98021305120321021a953a850a864a7927671a497a174a172a190a1a371a341a0414031a98071a4745375a154a190a193814381a941904121a0512053a851a850a8918484a1a081
private theorem box17503_1_gram116_checked : box17503_1_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram115_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram116_run (by decide +kernel)

private def box17503_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram115_right.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_1_gram117_run0 : Option (Grid 11) := box17503_1_gram117_run0Rows.map Grid.ofRows
private theorem box17503_1_gram117_run0_eq : (box17503_1_gram115_right.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081)) = box17503_1_gram117_run0 := by decide +kernel

private def box17503_1_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram117_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1a25151a871a4745375a154a193814381))).map Grid.toRows)
private def box17503_1_gram117_run8 : Option (Grid 11) := box17503_1_gram117_run8Rows.map Grid.ofRows
private theorem box17503_1_gram117_run8_eq : (box17503_1_gram117_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1a25151a871a4745375a154a193814381)) = box17503_1_gram117_run8 := by decide +kernel

private def box17503_1_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram117_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1))).map Grid.toRows)
private def box17503_1_gram117_run16 : Option (Grid 11) := box17503_1_gram117_run16Rows.map Grid.ofRows
private theorem box17503_1_gram117_run16_eq : (box17503_1_gram117_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1)) = box17503_1_gram117_run16 := by decide +kernel

private def box17503_1_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram117_run16.bind (run row17503Orientation.signs 6 0x9183934242a1a251425121a0))).map Grid.toRows)
private def box17503_1_gram117_run24 : Option (Grid 11) := box17503_1_gram117_run24Rows.map Grid.ofRows
private theorem box17503_1_gram117_run24_eq : (box17503_1_gram117_run16.bind (run row17503Orientation.signs 6 0x9183934242a1a251425121a0)) = box17503_1_gram117_run24 := by decide +kernel

private theorem box17503_1_gram117_run : box17503_1_gram115_right.bind (run row17503Orientation.signs 30 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081) = box17503_1_gram117_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081 box17503_1_gram117_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1a25151a871a4745375a154a193814381 box17503_1_gram117_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1 box17503_1_gram117_run16_eq (box17503_1_gram117_run24_eq)))

def box17503_1_gram117 : Tree 11 := .close 30 0x9183934242a1a251425121a0321021a94298927697a474a154a172a1a25151a871a4745375a154a193814381a941512053a851a850a8918484a1a081
private theorem box17503_1_gram117_checked : box17503_1_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram115_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram117_run (by decide +kernel)

def box17503_1_gram115 : Tree 11 := .split 5 0xa341a0414031438184a1 8 10 (-156200421425244) box17503_1_gram116 box17503_1_gram117
private theorem box17503_1_gram115_checked : box17503_1_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram111_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram115_run box17503_1_gram115_left_eq box17503_1_gram115_right_eq box17503_1_gram116_checked box17503_1_gram117_checked

def box17503_1_gram111 : Tree 11 := .split 4 0x4031438184a18031 1 10 (52528307726316) box17503_1_gram112 box17503_1_gram115
private theorem box17503_1_gram111_checked : box17503_1_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram110_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram111_run box17503_1_gram111_left_eq box17503_1_gram111_right_eq box17503_1_gram112_checked box17503_1_gram115_checked

private def box17503_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram110_right.bind (run row17503Orientation.signs 8 0x42a0a0414031438191a884a1a08184318031))).map Grid.toRows)
private def box17503_1_gram118_run0 : Option (Grid 11) := box17503_1_gram118_run0Rows.map Grid.ofRows
private theorem box17503_1_gram118_run0_eq : (box17503_1_gram110_right.bind (run row17503Orientation.signs 8 0x42a0a0414031438191a884a1a08184318031)) = box17503_1_gram118_run0 := by decide +kernel

private def box17503_1_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram118_run0.bind (run row17503Orientation.signs 1 0x42a0))).map Grid.toRows)
private def box17503_1_gram118_run8 : Option (Grid 11) := box17503_1_gram118_run8Rows.map Grid.ofRows
private theorem box17503_1_gram118_run8_eq : (box17503_1_gram118_run0.bind (run row17503Orientation.signs 1 0x42a0)) = box17503_1_gram118_run8 := by decide +kernel

private theorem box17503_1_gram118_run : box17503_1_gram110_right.bind (run row17503Orientation.signs 9 0x42a0a0414031438191a884a1a08184318031) = box17503_1_gram118_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x42a0a0414031438191a884a1a08184318031 box17503_1_gram118_run0_eq (box17503_1_gram118_run8_eq)

private def box17503_1_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram118_run8 0 0 1 10 (52528307726316) false).map Grid.toRows)
private def box17503_1_gram118_left : Option (Grid 11) := box17503_1_gram118_leftRows.map Grid.ofRows
private theorem box17503_1_gram118_left_eq : splitChild? row17503Orientation.signs box17503_1_gram118_run8 0 0 1 10 (52528307726316) false = box17503_1_gram118_left := by decide +kernel

private def box17503_1_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram118_run8 0 0 1 10 (52528307726316) true).map Grid.toRows)
private def box17503_1_gram118_right : Option (Grid 11) := box17503_1_gram118_rightRows.map Grid.ofRows
private theorem box17503_1_gram118_right_eq : splitChild? row17503Orientation.signs box17503_1_gram118_run8 0 0 1 10 (52528307726316) true = box17503_1_gram118_right := by decide +kernel

private def box17503_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram118_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a172a1a94121a0824051a850a842989276918497a184a172a140a1a941a04121a0))).map Grid.toRows)
private def box17503_1_gram119_run0 : Option (Grid 11) := box17503_1_gram119_run0Rows.map Grid.ofRows
private theorem box17503_1_gram119_run0_eq : (box17503_1_gram118_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a172a1a94121a0824051a850a842989276918497a184a172a140a1a941a04121a0)) = box17503_1_gram119_run0 := by decide +kernel

private def box17503_1_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram119_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a172a1a94121a0824051a850a842989276))).map Grid.toRows)
private def box17503_1_gram119_run8 : Option (Grid 11) := box17503_1_gram119_run8Rows.map Grid.ofRows
private theorem box17503_1_gram119_run8_eq : (box17503_1_gram119_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a172a1a94121a0824051a850a842989276)) = box17503_1_gram119_run8 := by decide +kernel

private def box17503_1_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram119_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1))).map Grid.toRows)
private def box17503_1_gram119_run16 : Option (Grid 11) := box17503_1_gram119_run16Rows.map Grid.ofRows
private theorem box17503_1_gram119_run16_eq : (box17503_1_gram119_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a99276a28597a1)) = box17503_1_gram119_run16 := by decide +kernel

private theorem box17503_1_gram119_run : box17503_1_gram118_left.bind (run row17503Orientation.signs 24 0xa52121a05120a21021a99276a28597a172a1a94121a0824051a850a842989276918497a184a172a140a1a941a04121a0) = box17503_1_gram119_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa52121a05120a21021a99276a28597a172a1a94121a0824051a850a842989276918497a184a172a140a1a941a04121a0 box17503_1_gram119_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa52121a05120a21021a99276a28597a172a1a94121a0824051a850a842989276 box17503_1_gram119_run8_eq (box17503_1_gram119_run16_eq))

def box17503_1_gram119 : Tree 11 := .close 24 0xa52121a05120a21021a99276a28597a172a1a94121a0824051a850a842989276918497a184a172a140a1a941a04121a0
private theorem box17503_1_gram119_checked : box17503_1_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram118_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram119_run (by decide +kernel)

private def box17503_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram118_right.bind (run row17503Orientation.signs 8 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081))).map Grid.toRows)
private def box17503_1_gram120_run0 : Option (Grid 11) := box17503_1_gram120_run0Rows.map Grid.ofRows
private theorem box17503_1_gram120_run0_eq : (box17503_1_gram118_right.bind (run row17503Orientation.signs 8 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081)) = box17503_1_gram120_run0 := by decide +kernel

private def box17503_1_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram120_run0.bind (run row17503Orientation.signs 5 0xa2515120a21021a99276))).map Grid.toRows)
private def box17503_1_gram120_run8 : Option (Grid 11) := box17503_1_gram120_run8Rows.map Grid.ofRows
private theorem box17503_1_gram120_run8_eq : (box17503_1_gram120_run0.bind (run row17503Orientation.signs 5 0xa2515120a21021a99276)) = box17503_1_gram120_run8 := by decide +kernel

private theorem box17503_1_gram120_run : box17503_1_gram118_right.bind (run row17503Orientation.signs 13 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081) = box17503_1_gram120_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081 box17503_1_gram120_run0_eq (box17503_1_gram120_run8_eq)

def box17503_1_gram120 : Tree 11 := .close 13 0xa2515120a21021a9927697a172a1a94121a091a851a850a8a081
private theorem box17503_1_gram120_checked : box17503_1_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram118_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram120_run (by decide +kernel)

def box17503_1_gram118 : Tree 11 := .split 9 0x42a0a0414031438191a884a1a08184318031 1 10 (52528307726316) box17503_1_gram119 box17503_1_gram120
private theorem box17503_1_gram118_checked : box17503_1_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram110_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram118_run box17503_1_gram118_left_eq box17503_1_gram118_right_eq box17503_1_gram119_checked box17503_1_gram120_checked

def box17503_1_gram110 : Tree 11 := .split 2 0xa28582a5 1 8 (170019590148610) box17503_1_gram111 box17503_1_gram118
private theorem box17503_1_gram110_checked : box17503_1_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram106_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram110_run box17503_1_gram110_left_eq box17503_1_gram110_right_eq box17503_1_gram111_checked box17503_1_gram118_checked

def box17503_1_gram106 : Tree 11 := .split 1 0x72a1 8 10 (-169159435637610) box17503_1_gram107 box17503_1_gram110
private theorem box17503_1_gram106_checked : box17503_1_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram105_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram106_run box17503_1_gram106_left_eq box17503_1_gram106_right_eq box17503_1_gram107_checked box17503_1_gram110_checked

private theorem box17503_1_gram121_run : box17503_1_gram105_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram105_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram105_right

private def box17503_1_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram105_right 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram121_left : Option (Grid 11) := box17503_1_gram121_leftRows.map Grid.ofRows
private theorem box17503_1_gram121_left_eq : splitChild? row17503Orientation.signs box17503_1_gram105_right 0 0 8 10 (-169159435637610) false = box17503_1_gram121_left := by decide +kernel

private def box17503_1_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram105_right 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram121_right : Option (Grid 11) := box17503_1_gram121_rightRows.map Grid.ofRows
private theorem box17503_1_gram121_right_eq : splitChild? row17503Orientation.signs box17503_1_gram105_right 0 0 8 10 (-169159435637610) true = box17503_1_gram121_right := by decide +kernel

private def box17503_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram121_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_1_gram122_run0 : Option (Grid 11) := box17503_1_gram122_run0Rows.map Grid.ofRows
private theorem box17503_1_gram122_run0_eq : (box17503_1_gram121_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_1_gram122_run0 := by decide +kernel

private theorem box17503_1_gram122_run : box17503_1_gram121_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_1_gram122_run0 :=
  box17503_1_gram122_run0_eq

private def box17503_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram122_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram122_left : Option (Grid 11) := box17503_1_gram122_leftRows.map Grid.ofRows
private theorem box17503_1_gram122_left_eq : splitChild? row17503Orientation.signs box17503_1_gram122_run0 0 0 1 8 (170019590148610) false = box17503_1_gram122_left := by decide +kernel

private def box17503_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram122_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram122_right : Option (Grid 11) := box17503_1_gram122_rightRows.map Grid.ofRows
private theorem box17503_1_gram122_right_eq : splitChild? row17503Orientation.signs box17503_1_gram122_run0 0 0 1 8 (170019590148610) true = box17503_1_gram122_right := by decide +kernel

private def box17503_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram122_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271729697a192a121a0718387a1a041403171a4748387a184a14381a0818031))).map Grid.toRows)
private def box17503_1_gram123_run0 : Option (Grid 11) := box17503_1_gram123_run0Rows.map Grid.ofRows
private theorem box17503_1_gram123_run0_eq : (box17503_1_gram122_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271729697a192a121a0718387a1a041403171a4748387a184a14381a0818031)) = box17503_1_gram123_run0 := by decide +kernel

private def box17503_1_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram123_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271729697a192a121a0718387a1a041))).map Grid.toRows)
private def box17503_1_gram123_run8 : Option (Grid 11) := box17503_1_gram123_run8Rows.map Grid.ofRows
private theorem box17503_1_gram123_run8_eq : (box17503_1_gram123_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271729697a192a121a0718387a1a041)) = box17503_1_gram123_run8 := by decide +kernel

private def box17503_1_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram123_run8.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231218082a5))).map Grid.toRows)
private def box17503_1_gram123_run16 : Option (Grid 11) := box17503_1_gram123_run16Rows.map Grid.ofRows
private theorem box17503_1_gram123_run16_eq : (box17503_1_gram123_run8.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231218082a5)) = box17503_1_gram123_run16 := by decide +kernel

private theorem box17503_1_gram123_run : box17503_1_gram122_left.bind (run row17503Orientation.signs 23 0x21a77296a28592a18231218082a5a271729697a192a121a0718387a1a041403171a4748387a184a14381a0818031) = box17503_1_gram123_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a77296a28592a18231218082a5a271729697a192a121a0718387a1a041403171a4748387a184a14381a0818031 box17503_1_gram123_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a18231218082a5a271729697a192a121a0718387a1a041 box17503_1_gram123_run8_eq (box17503_1_gram123_run16_eq))

def box17503_1_gram123 : Tree 11 := .close 23 0x21a77296a28592a18231218082a5a271729697a192a121a0718387a1a041403171a4748387a184a14381a0818031
private theorem box17503_1_gram123_checked : box17503_1_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram122_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram123_run (by decide +kernel)

private def box17503_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram122_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_1_gram124_run0 : Option (Grid 11) := box17503_1_gram124_run0Rows.map Grid.ofRows
private theorem box17503_1_gram124_run0_eq : (box17503_1_gram122_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_1_gram124_run0 := by decide +kernel

private theorem box17503_1_gram124_run : box17503_1_gram122_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_1_gram124_run0 :=
  box17503_1_gram124_run0_eq

def box17503_1_gram124 : Tree 11 := .close 2 0x41a88431
private theorem box17503_1_gram124_checked : box17503_1_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram122_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram124_run (by decide +kernel)

def box17503_1_gram122 : Tree 11 := .split 3 0xa94191a884a1 1 8 (170019590148610) box17503_1_gram123 box17503_1_gram124
private theorem box17503_1_gram122_checked : box17503_1_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram121_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram122_run box17503_1_gram122_left_eq box17503_1_gram122_right_eq box17503_1_gram123_checked box17503_1_gram124_checked

private theorem box17503_1_gram125_run : box17503_1_gram121_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram121_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram121_right

private def box17503_1_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram121_right 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram125_left : Option (Grid 11) := box17503_1_gram125_leftRows.map Grid.ofRows
private theorem box17503_1_gram125_left_eq : splitChild? row17503Orientation.signs box17503_1_gram121_right 0 0 1 8 (170019590148610) false = box17503_1_gram125_left := by decide +kernel

private def box17503_1_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram121_right 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram125_right : Option (Grid 11) := box17503_1_gram125_rightRows.map Grid.ofRows
private theorem box17503_1_gram125_right_eq : splitChild? row17503Orientation.signs box17503_1_gram121_right 0 0 1 8 (170019590148610) true = box17503_1_gram125_right := by decide +kernel

private def box17503_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram125_left.bind (run row17503Orientation.signs 3 0x75a8a0818031))).map Grid.toRows)
private def box17503_1_gram126_run0 : Option (Grid 11) := box17503_1_gram126_run0Rows.map Grid.ofRows
private theorem box17503_1_gram126_run0_eq : (box17503_1_gram125_left.bind (run row17503Orientation.signs 3 0x75a8a0818031)) = box17503_1_gram126_run0 := by decide +kernel

private theorem box17503_1_gram126_run : box17503_1_gram125_left.bind (run row17503Orientation.signs 3 0x75a8a0818031) = box17503_1_gram126_run0 :=
  box17503_1_gram126_run0_eq

private def box17503_1_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram126_run0 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram126_left : Option (Grid 11) := box17503_1_gram126_leftRows.map Grid.ofRows
private theorem box17503_1_gram126_left_eq : splitChild? row17503Orientation.signs box17503_1_gram126_run0 0 0 1 10 (78446336151048) false = box17503_1_gram126_left := by decide +kernel

private def box17503_1_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram126_run0 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram126_right : Option (Grid 11) := box17503_1_gram126_rightRows.map Grid.ofRows
private theorem box17503_1_gram126_right_eq : splitChild? row17503Orientation.signs box17503_1_gram126_run0 0 0 1 10 (78446336151048) true = box17503_1_gram126_right := by decide +kernel

private def box17503_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram126_left.bind (run row17503Orientation.signs 5 0xa0414031438187a184a1))).map Grid.toRows)
private def box17503_1_gram127_run0 : Option (Grid 11) := box17503_1_gram127_run0Rows.map Grid.ofRows
private theorem box17503_1_gram127_run0_eq : (box17503_1_gram126_left.bind (run row17503Orientation.signs 5 0xa0414031438187a184a1)) = box17503_1_gram127_run0 := by decide +kernel

private theorem box17503_1_gram127_run : box17503_1_gram126_left.bind (run row17503Orientation.signs 5 0xa0414031438187a184a1) = box17503_1_gram127_run0 :=
  box17503_1_gram127_run0_eq

private def box17503_1_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram127_run0 0 0 8 10 (-156200421425244) false).map Grid.toRows)
private def box17503_1_gram127_left : Option (Grid 11) := box17503_1_gram127_leftRows.map Grid.ofRows
private theorem box17503_1_gram127_left_eq : splitChild? row17503Orientation.signs box17503_1_gram127_run0 0 0 8 10 (-156200421425244) false = box17503_1_gram127_left := by decide +kernel

private def box17503_1_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram127_run0 0 0 8 10 (-156200421425244) true).map Grid.toRows)
private def box17503_1_gram127_right : Option (Grid 11) := box17503_1_gram127_rightRows.map Grid.ofRows
private theorem box17503_1_gram127_right_eq : splitChild? row17503Orientation.signs box17503_1_gram127_run0 0 0 8 10 (-156200421425244) true = box17503_1_gram127_right := by decide +kernel

private def box17503_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram127_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081))).map Grid.toRows)
private def box17503_1_gram128_run0 : Option (Grid 11) := box17503_1_gram128_run0Rows.map Grid.ofRows
private theorem box17503_1_gram128_run0_eq : (box17503_1_gram127_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081)) = box17503_1_gram128_run0 := by decide +kernel

private def box17503_1_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram128_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231218082a5))).map Grid.toRows)
private def box17503_1_gram128_run8 : Option (Grid 11) := box17503_1_gram128_run8Rows.map Grid.ofRows
private theorem box17503_1_gram128_run8_eq : (box17503_1_gram128_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231218082a5)) = box17503_1_gram128_run8 := by decide +kernel

private theorem box17503_1_gram128_run : box17503_1_gram127_left.bind (run row17503Orientation.signs 15 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081) = box17503_1_gram128_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081 box17503_1_gram128_run0_eq (box17503_1_gram128_run8_eq)

def box17503_1_gram128 : Tree 11 := .close 15 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081
private theorem box17503_1_gram128_checked : box17503_1_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram127_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram128_run (by decide +kernel)

private def box17503_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram127_right.bind (run row17503Orientation.signs 8 0x745375a154a172a1512050a8a041403190839381438153a851a8918484a1))).map Grid.toRows)
private def box17503_1_gram129_run0 : Option (Grid 11) := box17503_1_gram129_run0Rows.map Grid.ofRows
private theorem box17503_1_gram129_run0_eq : (box17503_1_gram127_right.bind (run row17503Orientation.signs 8 0x745375a154a172a1512050a8a041403190839381438153a851a8918484a1)) = box17503_1_gram129_run0 := by decide +kernel

private def box17503_1_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram129_run0.bind (run row17503Orientation.signs 7 0x745375a154a172a1512050a8a041))).map Grid.toRows)
private def box17503_1_gram129_run8 : Option (Grid 11) := box17503_1_gram129_run8Rows.map Grid.ofRows
private theorem box17503_1_gram129_run8_eq : (box17503_1_gram129_run0.bind (run row17503Orientation.signs 7 0x745375a154a172a1512050a8a041)) = box17503_1_gram129_run8 := by decide +kernel

private theorem box17503_1_gram129_run : box17503_1_gram127_right.bind (run row17503Orientation.signs 15 0x745375a154a172a1512050a8a041403190839381438153a851a8918484a1) = box17503_1_gram129_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x745375a154a172a1512050a8a041403190839381438153a851a8918484a1 box17503_1_gram129_run0_eq (box17503_1_gram129_run8_eq)

private def box17503_1_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram129_run8 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram129_left : Option (Grid 11) := box17503_1_gram129_leftRows.map Grid.ofRows
private theorem box17503_1_gram129_left_eq : splitChild? row17503Orientation.signs box17503_1_gram129_run8 0 0 1 8 (157490653191744) false = box17503_1_gram129_left := by decide +kernel

private def box17503_1_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram129_run8 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram129_right : Option (Grid 11) := box17503_1_gram129_rightRows.map Grid.ofRows
private theorem box17503_1_gram129_right_eq : splitChild? row17503Orientation.signs box17503_1_gram129_run8 0 0 1 8 (157490653191744) true = box17503_1_gram129_right := by decide +kernel

private def box17503_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram129_left.bind (run row17503Orientation.signs 8 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187927671a49184908487a397a184a174a190a170a140a1a9817481a381a0818031))).map Grid.toRows)
private def box17503_1_gram130_run0 : Option (Grid 11) := box17503_1_gram130_run0Rows.map Grid.ofRows
private theorem box17503_1_gram130_run0_eq : (box17503_1_gram129_left.bind (run row17503Orientation.signs 8 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187927671a49184908487a397a184a174a190a170a140a1a9817481a381a0818031)) = box17503_1_gram130_run0 := by decide +kernel

private def box17503_1_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram130_run0.bind (run row17503Orientation.signs 8 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187927671a49184908487a397a184a174a1))).map Grid.toRows)
private def box17503_1_gram130_run8 : Option (Grid 11) := box17503_1_gram130_run8Rows.map Grid.ofRows
private theorem box17503_1_gram130_run8_eq : (box17503_1_gram130_run0.bind (run row17503Orientation.signs 8 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187927671a49184908487a397a184a174a1)) = box17503_1_gram130_run8 := by decide +kernel

private def box17503_1_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram130_run8.bind (run row17503Orientation.signs 8 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187))).map Grid.toRows)
private def box17503_1_gram130_run16 : Option (Grid 11) := box17503_1_gram130_run16Rows.map Grid.ofRows
private theorem box17503_1_gram130_run16_eq : (box17503_1_gram130_run8.bind (run row17503Orientation.signs 8 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187)) = box17503_1_gram130_run16 := by decide +kernel

private def box17503_1_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram130_run16.bind (run row17503Orientation.signs 8 0x907390a27092a0829762905292a172a197819381a251))).map Grid.toRows)
private def box17503_1_gram130_run24 : Option (Grid 11) := box17503_1_gram130_run24Rows.map Grid.ofRows
private theorem box17503_1_gram130_run24_eq : (box17503_1_gram130_run16.bind (run row17503Orientation.signs 8 0x907390a27092a0829762905292a172a197819381a251)) = box17503_1_gram130_run24 := by decide +kernel

private def box17503_1_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram130_run24.bind (run row17503Orientation.signs 3 0x907390a27092))).map Grid.toRows)
private def box17503_1_gram130_run32 : Option (Grid 11) := box17503_1_gram130_run32Rows.map Grid.ofRows
private theorem box17503_1_gram130_run32_eq : (box17503_1_gram130_run24.bind (run row17503Orientation.signs 3 0x907390a27092)) = box17503_1_gram130_run32 := by decide +kernel

private theorem box17503_1_gram130_run : box17503_1_gram129_left.bind (run row17503Orientation.signs 35 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187927671a49184908487a397a184a174a190a170a140a1a9817481a381a0818031) = box17503_1_gram130_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187927671a49184908487a397a184a174a190a170a140a1a9817481a381a0818031 box17503_1_gram130_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187927671a49184908487a397a184a174a1 box17503_1_gram130_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187 box17503_1_gram130_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x907390a27092a0829762905292a172a197819381a251 box17503_1_gram130_run24_eq (box17503_1_gram130_run32_eq))))

def box17503_1_gram130 : Tree 11 := .close 35 0x907390a27092a0829762905292a172a197819381a25187317031a9802180215051a850a85187927671a49184908487a397a184a174a190a170a140a1a9817481a381a0818031
private theorem box17503_1_gram130_checked : box17503_1_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram129_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram130_run (by decide +kernel)

private def box17503_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram129_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a251a94121a0512051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_1_gram131_run0 : Option (Grid 11) := box17503_1_gram131_run0Rows.map Grid.ofRows
private theorem box17503_1_gram131_run0_eq : (box17503_1_gram129_right.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a251a94121a0512051a850a8918484a1a0818031)) = box17503_1_gram131_run0 := by decide +kernel

private def box17503_1_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram131_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a251a941))).map Grid.toRows)
private def box17503_1_gram131_run8 : Option (Grid 11) := box17503_1_gram131_run8Rows.map Grid.ofRows
private theorem box17503_1_gram131_run8_eq : (box17503_1_gram131_run0.bind (run row17503Orientation.signs 6 0x21a7729697a192a1a251a941)) = box17503_1_gram131_run8 := by decide +kernel

private theorem box17503_1_gram131_run : box17503_1_gram129_right.bind (run row17503Orientation.signs 14 0x21a7729697a192a1a251a94121a0512051a850a8918484a1a0818031) = box17503_1_gram131_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a7729697a192a1a251a94121a0512051a850a8918484a1a0818031 box17503_1_gram131_run0_eq (box17503_1_gram131_run8_eq)

def box17503_1_gram131 : Tree 11 := .close 14 0x21a7729697a192a1a251a94121a0512051a850a8918484a1a0818031
private theorem box17503_1_gram131_checked : box17503_1_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram129_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram131_run (by decide +kernel)

def box17503_1_gram129 : Tree 11 := .split 15 0x745375a154a172a1512050a8a041403190839381438153a851a8918484a1 1 8 (157490653191744) box17503_1_gram130 box17503_1_gram131
private theorem box17503_1_gram129_checked : box17503_1_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram127_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram129_run box17503_1_gram129_left_eq box17503_1_gram129_right_eq box17503_1_gram130_checked box17503_1_gram131_checked

def box17503_1_gram127 : Tree 11 := .split 5 0xa0414031438187a184a1 8 10 (-156200421425244) box17503_1_gram128 box17503_1_gram129
private theorem box17503_1_gram127_checked : box17503_1_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram126_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram127_run box17503_1_gram127_left_eq box17503_1_gram127_right_eq box17503_1_gram128_checked box17503_1_gram129_checked

private def box17503_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram126_right.bind (run row17503Orientation.signs 7 0xa341a0414031438191a451a484a1))).map Grid.toRows)
private def box17503_1_gram132_run0 : Option (Grid 11) := box17503_1_gram132_run0Rows.map Grid.ofRows
private theorem box17503_1_gram132_run0_eq : (box17503_1_gram126_right.bind (run row17503Orientation.signs 7 0xa341a0414031438191a451a484a1)) = box17503_1_gram132_run0 := by decide +kernel

private theorem box17503_1_gram132_run : box17503_1_gram126_right.bind (run row17503Orientation.signs 7 0xa341a0414031438191a451a484a1) = box17503_1_gram132_run0 :=
  box17503_1_gram132_run0_eq

private def box17503_1_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram132_run0 0 0 8 10 (-156200421425244) false).map Grid.toRows)
private def box17503_1_gram132_left : Option (Grid 11) := box17503_1_gram132_leftRows.map Grid.ofRows
private theorem box17503_1_gram132_left_eq : splitChild? row17503Orientation.signs box17503_1_gram132_run0 0 0 8 10 (-156200421425244) false = box17503_1_gram132_left := by decide +kernel

private def box17503_1_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram132_run0 0 0 8 10 (-156200421425244) true).map Grid.toRows)
private def box17503_1_gram132_right : Option (Grid 11) := box17503_1_gram132_rightRows.map Grid.ofRows
private theorem box17503_1_gram132_right_eq : splitChild? row17503Orientation.signs box17503_1_gram132_run0 0 0 8 10 (-156200421425244) true = box17503_1_gram132_right := by decide +kernel

private def box17503_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram132_left.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a4718397a187a174a192a172a1a94121a053a891a871a47483718387a184a140a1a081))).map Grid.toRows)
private def box17503_1_gram133_run0 : Option (Grid 11) := box17503_1_gram133_run0Rows.map Grid.ofRows
private theorem box17503_1_gram133_run0_eq : (box17503_1_gram132_left.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a4718397a187a174a192a172a1a94121a053a891a871a47483718387a184a140a1a081)) = box17503_1_gram133_run0 := by decide +kernel

private def box17503_1_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram133_run0.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a4718397a187a174a192a172a1a94121a053a8))).map Grid.toRows)
private def box17503_1_gram133_run8 : Option (Grid 11) := box17503_1_gram133_run8Rows.map Grid.ofRows
private theorem box17503_1_gram133_run8_eq : (box17503_1_gram133_run0.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a4718397a187a174a192a172a1a94121a053a8)) = box17503_1_gram133_run8 := by decide +kernel

private def box17503_1_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram133_run8.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a47183))).map Grid.toRows)
private def box17503_1_gram133_run16 : Option (Grid 11) := box17503_1_gram133_run16Rows.map Grid.ofRows
private theorem box17503_1_gram133_run16_eq : (box17503_1_gram133_run8.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a47183)) = box17503_1_gram133_run16 := by decide +kernel

private def box17503_1_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram133_run16.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a385))).map Grid.toRows)
private def box17503_1_gram133_run24 : Option (Grid 11) := box17503_1_gram133_run24Rows.map Grid.ofRows
private theorem box17503_1_gram133_run24_eq : (box17503_1_gram133_run16.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a385)) = box17503_1_gram133_run24 := by decide +kernel

private def box17503_1_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram133_run24.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721))).map Grid.toRows)
private def box17503_1_gram133_run32 : Option (Grid 11) := box17503_1_gram133_run32Rows.map Grid.ofRows
private theorem box17503_1_gram133_run32_eq : (box17503_1_gram133_run24.bind (run row17503Orientation.signs 8 0x80648692608292a18671873182318721)) = box17503_1_gram133_run32 := by decide +kernel

private theorem box17503_1_gram133_run : box17503_1_gram132_left.bind (run row17503Orientation.signs 40 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a4718397a187a174a192a172a1a94121a053a891a871a47483718387a184a140a1a081) = box17503_1_gram133_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a4718397a187a174a192a172a1a94121a053a891a871a47483718387a184a140a1a081 box17503_1_gram133_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a4718397a187a174a192a172a1a94121a053a8 box17503_1_gram133_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a47183 box17503_1_gram133_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x80648692608292a18671873182318721842142a0213032a89276427682a5a385 box17503_1_gram133_run24_eq (box17503_1_gram133_run32_eq))))

def box17503_1_gram133 : Tree 11 := .close 40 0x80648692608292a18671873182318721842142a0213032a89276427682a5a3856194a371a271321064a7729671a4718397a187a174a192a172a1a94121a053a891a871a47483718387a184a140a1a081
private theorem box17503_1_gram133_checked : box17503_1_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram132_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram133_run (by decide +kernel)

private def box17503_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram132_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8))).map Grid.toRows)
private def box17503_1_gram134_run0 : Option (Grid 11) := box17503_1_gram134_run0Rows.map Grid.ofRows
private theorem box17503_1_gram134_run0_eq : (box17503_1_gram132_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8)) = box17503_1_gram134_run0 := by decide +kernel

private theorem box17503_1_gram134_run : box17503_1_gram132_right.bind (run row17503Orientation.signs 4 0x54a153a891a851a8) = box17503_1_gram134_run0 :=
  box17503_1_gram134_run0_eq

private def box17503_1_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram134_run0 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram134_left : Option (Grid 11) := box17503_1_gram134_leftRows.map Grid.ofRows
private theorem box17503_1_gram134_left_eq : splitChild? row17503Orientation.signs box17503_1_gram134_run0 0 0 1 8 (157490653191744) false = box17503_1_gram134_left := by decide +kernel

private def box17503_1_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram134_run0 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram134_right : Option (Grid 11) := box17503_1_gram134_rightRows.map Grid.ofRows
private theorem box17503_1_gram134_right_eq : splitChild? row17503Orientation.signs box17503_1_gram134_run0 0 0 1 8 (157490653191744) true = box17503_1_gram134_right := by decide +kernel

private def box17503_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram134_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251218051a8a94121a0512050a8a083a381a0818031))).map Grid.toRows)
private def box17503_1_gram135_run0 : Option (Grid 11) := box17503_1_gram135_run0Rows.map Grid.ofRows
private theorem box17503_1_gram135_run0_eq : (box17503_1_gram134_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251218051a8a94121a0512050a8a083a381a0818031)) = box17503_1_gram135_run0 := by decide +kernel

private def box17503_1_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram135_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251218051a8))).map Grid.toRows)
private def box17503_1_gram135_run8 : Option (Grid 11) := box17503_1_gram135_run8Rows.map Grid.ofRows
private theorem box17503_1_gram135_run8_eq : (box17503_1_gram135_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a251218051a8)) = box17503_1_gram135_run8 := by decide +kernel

private theorem box17503_1_gram135_run : box17503_1_gram134_left.bind (run row17503Orientation.signs 15 0x927697a192a172a1a251218051a8a94121a0512050a8a083a381a0818031) = box17503_1_gram135_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a251218051a8a94121a0512050a8a083a381a0818031 box17503_1_gram135_run0_eq (box17503_1_gram135_run8_eq)

def box17503_1_gram135 : Tree 11 := .close 15 0x927697a192a172a1a251218051a8a94121a0512050a8a083a381a0818031
private theorem box17503_1_gram135_checked : box17503_1_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram135_run (by decide +kernel)

private def box17503_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram134_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_1_gram136_run0 : Option (Grid 11) := box17503_1_gram136_run0Rows.map Grid.ofRows
private theorem box17503_1_gram136_run0_eq : (box17503_1_gram134_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031)) = box17503_1_gram136_run0 := by decide +kernel

private def box17503_1_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram136_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a053a891a851a8519871a4918474839543))).map Grid.toRows)
private def box17503_1_gram136_run8 : Option (Grid 11) := box17503_1_gram136_run8Rows.map Grid.ofRows
private theorem box17503_1_gram136_run8_eq : (box17503_1_gram136_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a053a891a851a8519871a4918474839543)) = box17503_1_gram136_run8 := by decide +kernel

private def box17503_1_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram136_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a0))).map Grid.toRows)
private def box17503_1_gram136_run16 : Option (Grid 11) := box17503_1_gram136_run16Rows.map Grid.ofRows
private theorem box17503_1_gram136_run16_eq : (box17503_1_gram136_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a0)) = box17503_1_gram136_run16 := by decide +kernel

private def box17503_1_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram136_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a1))).map Grid.toRows)
private def box17503_1_gram136_run24 : Option (Grid 11) := box17503_1_gram136_run24Rows.map Grid.ofRows
private theorem box17503_1_gram136_run24_eq : (box17503_1_gram136_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a1)) = box17503_1_gram136_run24 := by decide +kernel

private def box17503_1_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram136_run24.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25172514251))).map Grid.toRows)
private def box17503_1_gram136_run32 : Option (Grid 11) := box17503_1_gram136_run32Rows.map Grid.ofRows
private theorem box17503_1_gram136_run32_eq : (box17503_1_gram136_run24.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a25172514251)) = box17503_1_gram136_run32 := by decide +kernel

private def box17503_1_gram136_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram136_run32.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_1_gram136_run40 : Option (Grid 11) := box17503_1_gram136_run40Rows.map Grid.ofRows
private theorem box17503_1_gram136_run40_eq : (box17503_1_gram136_run32.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_1_gram136_run40 := by decide +kernel

private theorem box17503_1_gram136_run : box17503_1_gram134_right.bind (run row17503Orientation.signs 42 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031) = box17503_1_gram136_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031 box17503_1_gram136_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a053a891a851a8519871a4918474839543 box17503_1_gram136_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a0 box17503_1_gram136_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a1 box17503_1_gram136_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285824392a142a1a271a25172514251 box17503_1_gram136_run32_eq (box17503_1_gram136_run40_eq)))))

def box17503_1_gram136 : Tree 11 := .close 42 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a14381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031
private theorem box17503_1_gram136_checked : box17503_1_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram134_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram136_run (by decide +kernel)

def box17503_1_gram134 : Tree 11 := .split 4 0x54a153a891a851a8 1 8 (157490653191744) box17503_1_gram135 box17503_1_gram136
private theorem box17503_1_gram134_checked : box17503_1_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram132_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram134_run box17503_1_gram134_left_eq box17503_1_gram134_right_eq box17503_1_gram135_checked box17503_1_gram136_checked

def box17503_1_gram132 : Tree 11 := .split 7 0xa341a0414031438191a451a484a1 8 10 (-156200421425244) box17503_1_gram133 box17503_1_gram134
private theorem box17503_1_gram132_checked : box17503_1_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram126_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram132_run box17503_1_gram132_left_eq box17503_1_gram132_right_eq box17503_1_gram133_checked box17503_1_gram134_checked

def box17503_1_gram126 : Tree 11 := .split 3 0x75a8a0818031 1 10 (78446336151048) box17503_1_gram127 box17503_1_gram132
private theorem box17503_1_gram126_checked : box17503_1_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram125_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram126_run box17503_1_gram126_left_eq box17503_1_gram126_right_eq box17503_1_gram127_checked box17503_1_gram132_checked

private def box17503_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram125_right.bind (run row17503Orientation.signs 8 0x21a0a341a0414031438191a884a1a0818431))).map Grid.toRows)
private def box17503_1_gram137_run0 : Option (Grid 11) := box17503_1_gram137_run0Rows.map Grid.ofRows
private theorem box17503_1_gram137_run0_eq : (box17503_1_gram125_right.bind (run row17503Orientation.signs 8 0x21a0a341a0414031438191a884a1a0818431)) = box17503_1_gram137_run0 := by decide +kernel

private def box17503_1_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram137_run0.bind (run row17503Orientation.signs 1 0x21a0))).map Grid.toRows)
private def box17503_1_gram137_run8 : Option (Grid 11) := box17503_1_gram137_run8Rows.map Grid.ofRows
private theorem box17503_1_gram137_run8_eq : (box17503_1_gram137_run0.bind (run row17503Orientation.signs 1 0x21a0)) = box17503_1_gram137_run8 := by decide +kernel

private theorem box17503_1_gram137_run : box17503_1_gram125_right.bind (run row17503Orientation.signs 9 0x21a0a341a0414031438191a884a1a0818431) = box17503_1_gram137_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x21a0a341a0414031438191a884a1a0818431 box17503_1_gram137_run0_eq (box17503_1_gram137_run8_eq)

private def box17503_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram137_run8 0 0 1 10 (78446336151048) false).map Grid.toRows)
private def box17503_1_gram137_left : Option (Grid 11) := box17503_1_gram137_leftRows.map Grid.ofRows
private theorem box17503_1_gram137_left_eq : splitChild? row17503Orientation.signs box17503_1_gram137_run8 0 0 1 10 (78446336151048) false = box17503_1_gram137_left := by decide +kernel

private def box17503_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram137_run8 0 0 1 10 (78446336151048) true).map Grid.toRows)
private def box17503_1_gram137_right : Option (Grid 11) := box17503_1_gram137_rightRows.map Grid.ofRows
private theorem box17503_1_gram137_right_eq : splitChild? row17503Orientation.signs box17503_1_gram137_run8 0 0 1 10 (78446336151048) true = box17503_1_gram137_right := by decide +kernel

private def box17503_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram137_left.bind (run row17503Orientation.signs 8 0xa852a271823121a0a210321021a97296927697a192a172a1a941a04121a0))).map Grid.toRows)
private def box17503_1_gram138_run0 : Option (Grid 11) := box17503_1_gram138_run0Rows.map Grid.ofRows
private theorem box17503_1_gram138_run0_eq : (box17503_1_gram137_left.bind (run row17503Orientation.signs 8 0xa852a271823121a0a210321021a97296927697a192a172a1a941a04121a0)) = box17503_1_gram138_run0 := by decide +kernel

private def box17503_1_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram138_run0.bind (run row17503Orientation.signs 7 0xa852a271823121a0a210321021a9))).map Grid.toRows)
private def box17503_1_gram138_run8 : Option (Grid 11) := box17503_1_gram138_run8Rows.map Grid.ofRows
private theorem box17503_1_gram138_run8_eq : (box17503_1_gram138_run0.bind (run row17503Orientation.signs 7 0xa852a271823121a0a210321021a9)) = box17503_1_gram138_run8 := by decide +kernel

private theorem box17503_1_gram138_run : box17503_1_gram137_left.bind (run row17503Orientation.signs 15 0xa852a271823121a0a210321021a97296927697a192a172a1a941a04121a0) = box17503_1_gram138_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa852a271823121a0a210321021a97296927697a192a172a1a941a04121a0 box17503_1_gram138_run0_eq (box17503_1_gram138_run8_eq)

def box17503_1_gram138 : Tree 11 := .close 15 0xa852a271823121a0a210321021a97296927697a192a172a1a941a04121a0
private theorem box17503_1_gram138_checked : box17503_1_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram137_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram138_run (by decide +kernel)

private def box17503_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram137_right.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a8729682a592a1a271a94121a0a310a21091a8729697a192a1a081a941))).map Grid.toRows)
private def box17503_1_gram139_run0 : Option (Grid 11) := box17503_1_gram139_run0Rows.map Grid.ofRows
private theorem box17503_1_gram139_run0_eq : (box17503_1_gram137_right.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a8729682a592a1a271a94121a0a310a21091a8729697a192a1a081a941)) = box17503_1_gram139_run0 := by decide +kernel

private def box17503_1_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram139_run0.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a8729682a592a1a271a94121a0))).map Grid.toRows)
private def box17503_1_gram139_run8 : Option (Grid 11) := box17503_1_gram139_run8Rows.map Grid.ofRows
private theorem box17503_1_gram139_run8_eq : (box17503_1_gram139_run0.bind (run row17503Orientation.signs 8 0xa852a27182312130321032a8729682a592a1a271a94121a0)) = box17503_1_gram139_run8 := by decide +kernel

private def box17503_1_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram139_run8.bind (run row17503Orientation.signs 4 0xa852a27182312130))).map Grid.toRows)
private def box17503_1_gram139_run16 : Option (Grid 11) := box17503_1_gram139_run16Rows.map Grid.ofRows
private theorem box17503_1_gram139_run16_eq : (box17503_1_gram139_run8.bind (run row17503Orientation.signs 4 0xa852a27182312130)) = box17503_1_gram139_run16 := by decide +kernel

private theorem box17503_1_gram139_run : box17503_1_gram137_right.bind (run row17503Orientation.signs 20 0xa852a27182312130321032a8729682a592a1a271a94121a0a310a21091a8729697a192a1a081a941) = box17503_1_gram139_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa852a27182312130321032a8729682a592a1a271a94121a0a310a21091a8729697a192a1a081a941 box17503_1_gram139_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a27182312130321032a8729682a592a1a271a94121a0 box17503_1_gram139_run8_eq (box17503_1_gram139_run16_eq))

def box17503_1_gram139 : Tree 11 := .close 20 0xa852a27182312130321032a8729682a592a1a271a94121a0a310a21091a8729697a192a1a081a941
private theorem box17503_1_gram139_checked : box17503_1_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram137_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram139_run (by decide +kernel)

def box17503_1_gram137 : Tree 11 := .split 9 0x21a0a341a0414031438191a884a1a0818431 1 10 (78446336151048) box17503_1_gram138 box17503_1_gram139
private theorem box17503_1_gram137_checked : box17503_1_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram125_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram137_run box17503_1_gram137_left_eq box17503_1_gram137_right_eq box17503_1_gram138_checked box17503_1_gram139_checked

def box17503_1_gram125 : Tree 11 := .split 0 0x0 1 8 (170019590148610) box17503_1_gram126 box17503_1_gram137
private theorem box17503_1_gram125_checked : box17503_1_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram121_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram125_run box17503_1_gram125_left_eq box17503_1_gram125_right_eq box17503_1_gram126_checked box17503_1_gram137_checked

def box17503_1_gram121 : Tree 11 := .split 0 0x0 8 10 (-169159435637610) box17503_1_gram122 box17503_1_gram125
private theorem box17503_1_gram121_checked : box17503_1_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram105_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram121_run box17503_1_gram121_left_eq box17503_1_gram121_right_eq box17503_1_gram122_checked box17503_1_gram125_checked

def box17503_1_gram105 : Tree 11 := .split 1 0x8431 1 10 (65487321938682) box17503_1_gram106 box17503_1_gram121
theorem box17503_1_gram105_checked : box17503_1_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram105_run box17503_1_gram105_left_eq box17503_1_gram105_right_eq box17503_1_gram106_checked box17503_1_gram121_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
