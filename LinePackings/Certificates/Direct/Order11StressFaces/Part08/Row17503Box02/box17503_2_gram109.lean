module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram75_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_2_gram109_run0 : Option (Grid 11) := box17503_2_gram109_run0Rows.map Grid.ofRows
private theorem box17503_2_gram109_run0_eq : (box17503_2_gram75_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_2_gram109_run0 := by decide +kernel

private theorem box17503_2_gram109_run : box17503_2_gram75_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_2_gram109_run0 :=
  box17503_2_gram109_run0_eq

private def box17503_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram109_run0 0 0 1 10 (66392500394353) false).map Grid.toRows)
private def box17503_2_gram109_left : Option (Grid 11) := box17503_2_gram109_leftRows.map Grid.ofRows
private theorem box17503_2_gram109_left_eq : splitChild? row17503Orientation.signs box17503_2_gram109_run0 0 0 1 10 (66392500394353) false = box17503_2_gram109_left := by decide +kernel

private def box17503_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram109_run0 0 0 1 10 (66392500394353) true).map Grid.toRows)
private def box17503_2_gram109_right : Option (Grid 11) := box17503_2_gram109_rightRows.map Grid.ofRows
private theorem box17503_2_gram109_right_eq : splitChild? row17503Orientation.signs box17503_2_gram109_run0 0 0 1 10 (66392500394353) true = box17503_2_gram109_right := by decide +kernel

private def box17503_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram109_left.bind (run row17503Orientation.signs 1 0x72a1))).map Grid.toRows)
private def box17503_2_gram110_run0 : Option (Grid 11) := box17503_2_gram110_run0Rows.map Grid.ofRows
private theorem box17503_2_gram110_run0_eq : (box17503_2_gram109_left.bind (run row17503Orientation.signs 1 0x72a1)) = box17503_2_gram110_run0 := by decide +kernel

private theorem box17503_2_gram110_run : box17503_2_gram109_left.bind (run row17503Orientation.signs 1 0x72a1) = box17503_2_gram110_run0 :=
  box17503_2_gram110_run0_eq

private def box17503_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram110_run0 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram110_left : Option (Grid 11) := box17503_2_gram110_leftRows.map Grid.ofRows
private theorem box17503_2_gram110_left_eq : splitChild? row17503Orientation.signs box17503_2_gram110_run0 0 0 8 10 (-169684363381541) false = box17503_2_gram110_left := by decide +kernel

private def box17503_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram110_run0 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram110_right : Option (Grid 11) := box17503_2_gram110_rightRows.map Grid.ofRows
private theorem box17503_2_gram110_right_eq : splitChild? row17503Orientation.signs box17503_2_gram110_run0 0 0 8 10 (-169684363381541) true = box17503_2_gram110_right := by decide +kernel

private def box17503_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram110_left.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_2_gram111_run0 : Option (Grid 11) := box17503_2_gram111_run0Rows.map Grid.ofRows
private theorem box17503_2_gram111_run0_eq : (box17503_2_gram110_left.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_2_gram111_run0 := by decide +kernel

private theorem box17503_2_gram111_run : box17503_2_gram110_left.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_2_gram111_run0 :=
  box17503_2_gram111_run0_eq

private def box17503_2_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram111_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram111_left : Option (Grid 11) := box17503_2_gram111_leftRows.map Grid.ofRows
private theorem box17503_2_gram111_left_eq : splitChild? row17503Orientation.signs box17503_2_gram111_run0 0 0 1 8 (170531361739392) false = box17503_2_gram111_left := by decide +kernel

private def box17503_2_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram111_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram111_right : Option (Grid 11) := box17503_2_gram111_rightRows.map Grid.ofRows
private theorem box17503_2_gram111_right_eq : splitChild? row17503Orientation.signs box17503_2_gram111_run0 0 0 1 8 (170531361739392) true = box17503_2_gram111_right := by decide +kernel

private def box17503_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram111_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a98090a1a341a0414031a98090a14381a0414031908384a1a98193814381a0818031))).map Grid.toRows)
private def box17503_2_gram112_run0 : Option (Grid 11) := box17503_2_gram112_run0Rows.map Grid.ofRows
private theorem box17503_2_gram112_run0_eq : (box17503_2_gram111_left.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a98090a1a341a0414031a98090a14381a0414031908384a1a98193814381a0818031)) = box17503_2_gram112_run0 := by decide +kernel

private def box17503_2_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram112_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a98090a1a341a0414031a98090a14381a041))).map Grid.toRows)
private def box17503_2_gram112_run8 : Option (Grid 11) := box17503_2_gram112_run8Rows.map Grid.ofRows
private theorem box17503_2_gram112_run8_eq : (box17503_2_gram112_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a98090a1a341a0414031a98090a14381a041)) = box17503_2_gram112_run8 := by decide +kernel

private def box17503_2_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram112_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a980))).map Grid.toRows)
private def box17503_2_gram112_run16 : Option (Grid 11) := box17503_2_gram112_run16Rows.map Grid.ofRows
private theorem box17503_2_gram112_run16_eq : (box17503_2_gram112_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a980)) = box17503_2_gram112_run16 := by decide +kernel

private def box17503_2_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram112_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a271823121303210))).map Grid.toRows)
private def box17503_2_gram112_run24 : Option (Grid 11) := box17503_2_gram112_run24Rows.map Grid.ofRows
private theorem box17503_2_gram112_run24_eq : (box17503_2_gram112_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28572a1a271823121303210)) = box17503_2_gram112_run24 := by decide +kernel

private def box17503_2_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram112_run24.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_2_gram112_run32 : Option (Grid 11) := box17503_2_gram112_run32Rows.map Grid.ofRows
private theorem box17503_2_gram112_run32_eq : (box17503_2_gram112_run24.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_2_gram112_run32 := by decide +kernel

private theorem box17503_2_gram112_run : box17503_2_gram111_left.bind (run row17503Orientation.signs 35 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a98090a1a341a0414031a98090a14381a0414031908384a1a98193814381a0818031) = box17503_2_gram112_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a98090a1a341a0414031a98090a14381a0414031908384a1a98193814381a0818031 box17503_2_gram112_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a98090a1a341a0414031a98090a14381a041 box17503_2_gram112_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a980 box17503_2_gram112_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a8927682a5a28572a1a271823121303210 box17503_2_gram112_run24_eq (box17503_2_gram112_run32_eq))))

def box17503_2_gram112 : Tree 11 := .close 35 0x312021a932a8927682a5a28572a1a27182312130321021a97296927697a192a172a121a0a98090a1a341a0414031a98090a14381a0414031908384a1a98193814381a0818031
private theorem box17503_2_gram112_checked : box17503_2_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram111_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram112_run (by decide +kernel)

private def box17503_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram111_right.bind (run row17503Orientation.signs 8 0xa85282312130a210321021a99276a984a08497a184a1a981a08184318031))).map Grid.toRows)
private def box17503_2_gram113_run0 : Option (Grid 11) := box17503_2_gram113_run0Rows.map Grid.ofRows
private theorem box17503_2_gram113_run0_eq : (box17503_2_gram111_right.bind (run row17503Orientation.signs 8 0xa85282312130a210321021a99276a984a08497a184a1a981a08184318031)) = box17503_2_gram113_run0 := by decide +kernel

private def box17503_2_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram113_run0.bind (run row17503Orientation.signs 7 0xa85282312130a210321021a99276))).map Grid.toRows)
private def box17503_2_gram113_run8 : Option (Grid 11) := box17503_2_gram113_run8Rows.map Grid.ofRows
private theorem box17503_2_gram113_run8_eq : (box17503_2_gram113_run0.bind (run row17503Orientation.signs 7 0xa85282312130a210321021a99276)) = box17503_2_gram113_run8 := by decide +kernel

private theorem box17503_2_gram113_run : box17503_2_gram111_right.bind (run row17503Orientation.signs 15 0xa85282312130a210321021a99276a984a08497a184a1a981a08184318031) = box17503_2_gram113_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa85282312130a210321021a99276a984a08497a184a1a981a08184318031 box17503_2_gram113_run0_eq (box17503_2_gram113_run8_eq)

def box17503_2_gram113 : Tree 11 := .close 15 0xa85282312130a210321021a99276a984a08497a184a1a981a08184318031
private theorem box17503_2_gram113_checked : box17503_2_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram111_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram113_run (by decide +kernel)

def box17503_2_gram111 : Tree 11 := .split 2 0x91a884a1 1 8 (170531361739392) box17503_2_gram112 box17503_2_gram113
private theorem box17503_2_gram111_checked : box17503_2_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram110_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram111_run box17503_2_gram111_left_eq box17503_2_gram111_right_eq box17503_2_gram112_checked box17503_2_gram113_checked

private def box17503_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram110_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_2_gram114_run0 : Option (Grid 11) := box17503_2_gram114_run0Rows.map Grid.ofRows
private theorem box17503_2_gram114_run0_eq : (box17503_2_gram110_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_2_gram114_run0 := by decide +kernel

private theorem box17503_2_gram114_run : box17503_2_gram110_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_2_gram114_run0 :=
  box17503_2_gram114_run0_eq

private def box17503_2_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram114_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram114_left : Option (Grid 11) := box17503_2_gram114_leftRows.map Grid.ofRows
private theorem box17503_2_gram114_left_eq : splitChild? row17503Orientation.signs box17503_2_gram114_run0 0 0 1 8 (170531361739392) false = box17503_2_gram114_left := by decide +kernel

private def box17503_2_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram114_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram114_right : Option (Grid 11) := box17503_2_gram114_rightRows.map Grid.ofRows
private theorem box17503_2_gram114_right_eq : splitChild? row17503Orientation.signs box17503_2_gram114_run0 0 0 1 8 (170531361739392) true = box17503_2_gram114_right := by decide +kernel

private def box17503_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram114_left.bind (run row17503Orientation.signs 3 0xa34143818031))).map Grid.toRows)
private def box17503_2_gram115_run0 : Option (Grid 11) := box17503_2_gram115_run0Rows.map Grid.ofRows
private theorem box17503_2_gram115_run0_eq : (box17503_2_gram114_left.bind (run row17503Orientation.signs 3 0xa34143818031)) = box17503_2_gram115_run0 := by decide +kernel

private theorem box17503_2_gram115_run : box17503_2_gram114_left.bind (run row17503Orientation.signs 3 0xa34143818031) = box17503_2_gram115_run0 :=
  box17503_2_gram115_run0_eq

private def box17503_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram115_run0 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram115_left : Option (Grid 11) := box17503_2_gram115_leftRows.map Grid.ofRows
private theorem box17503_2_gram115_left_eq : splitChild? row17503Orientation.signs box17503_2_gram115_run0 0 0 8 10 (-156772880508143) false = box17503_2_gram115_left := by decide +kernel

private def box17503_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram115_run0 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram115_right : Option (Grid 11) := box17503_2_gram115_rightRows.map Grid.ofRows
private theorem box17503_2_gram115_right_eq : splitChild? row17503Orientation.signs box17503_2_gram115_run0 0 0 8 10 (-156772880508143) true = box17503_2_gram115_right := by decide +kernel

private def box17503_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram115_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1))).map Grid.toRows)
private def box17503_2_gram116_run0 : Option (Grid 11) := box17503_2_gram116_run0Rows.map Grid.ofRows
private theorem box17503_2_gram116_run0_eq : (box17503_2_gram115_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1)) = box17503_2_gram116_run0 := by decide +kernel

private theorem box17503_2_gram116_run : box17503_2_gram115_left.bind (run row17503Orientation.signs 5 0xa341a0414031438184a1) = box17503_2_gram116_run0 :=
  box17503_2_gram116_run0_eq

private def box17503_2_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram116_run0 0 0 1 10 (53481017520955) false).map Grid.toRows)
private def box17503_2_gram116_left : Option (Grid 11) := box17503_2_gram116_leftRows.map Grid.ofRows
private theorem box17503_2_gram116_left_eq : splitChild? row17503Orientation.signs box17503_2_gram116_run0 0 0 1 10 (53481017520955) false = box17503_2_gram116_left := by decide +kernel

private def box17503_2_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram116_run0 0 0 1 10 (53481017520955) true).map Grid.toRows)
private def box17503_2_gram116_right : Option (Grid 11) := box17503_2_gram116_rightRows.map Grid.ofRows
private theorem box17503_2_gram116_right_eq : splitChild? row17503Orientation.signs box17503_2_gram116_run0 0 0 1 10 (53481017520955) true = box17503_2_gram116_right := by decide +kernel

private def box17503_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram116_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a890a1a9419041512050a8918484a1a081a041))).map Grid.toRows)
private def box17503_2_gram117_run0 : Option (Grid 11) := box17503_2_gram117_run0Rows.map Grid.ofRows
private theorem box17503_2_gram117_run0_eq : (box17503_2_gram116_left.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a890a1a9419041512050a8918484a1a081a041)) = box17503_2_gram117_run0 := by decide +kernel

private def box17503_2_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram117_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a890a1))).map Grid.toRows)
private def box17503_2_gram117_run8 : Option (Grid 11) := box17503_2_gram117_run8Rows.map Grid.ofRows
private theorem box17503_2_gram117_run8_eq : (box17503_2_gram117_run0.bind (run row17503Orientation.signs 8 0xa21021a9927697a172a1a251a98051a890a1)) = box17503_2_gram117_run8 := by decide +kernel

private def box17503_2_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram117_run8.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_2_gram117_run16 : Option (Grid 11) := box17503_2_gram117_run16Rows.map Grid.ofRows
private theorem box17503_2_gram117_run16_eq : (box17503_2_gram117_run8.bind (run row17503Orientation.signs 1 0xa210)) = box17503_2_gram117_run16 := by decide +kernel

private theorem box17503_2_gram117_run : box17503_2_gram116_left.bind (run row17503Orientation.signs 17 0xa21021a9927697a172a1a251a98051a890a1a9419041512050a8918484a1a081a041) = box17503_2_gram117_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa21021a9927697a172a1a251a98051a890a1a9419041512050a8918484a1a081a041 box17503_2_gram117_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9927697a172a1a251a98051a890a1 box17503_2_gram117_run8_eq (box17503_2_gram117_run16_eq))

def box17503_2_gram117 : Tree 11 := .close 17 0xa21021a9927697a172a1a251a98051a890a1a9419041512050a8918484a1a081a041
private theorem box17503_2_gram117_checked : box17503_2_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram116_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram117_run (by decide +kernel)

private def box17503_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram116_right.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031a98071a4745375a154a190a14381a9419041512053a851a850a8918484a1a081))).map Grid.toRows)
private def box17503_2_gram118_run0 : Option (Grid 11) := box17503_2_gram118_run0Rows.map Grid.ofRows
private theorem box17503_2_gram118_run0_eq : (box17503_2_gram116_right.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031a98071a4745375a154a190a14381a9419041512053a851a850a8918484a1a081)) = box17503_2_gram118_run0 := by decide +kernel

private def box17503_2_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram118_run0.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031a98071a4745375a154a190a14381a941))).map Grid.toRows)
private def box17503_2_gram118_run8 : Option (Grid 11) := box17503_2_gram118_run8Rows.map Grid.ofRows
private theorem box17503_2_gram118_run8_eq : (box17503_2_gram118_run0.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031a98071a4745375a154a190a14381a941)) = box17503_2_gram118_run8 := by decide +kernel

private def box17503_2_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram118_run8.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031))).map Grid.toRows)
private def box17503_2_gram118_run16 : Option (Grid 11) := box17503_2_gram118_run16Rows.map Grid.ofRows
private theorem box17503_2_gram118_run16_eq : (box17503_2_gram118_run8.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031)) = box17503_2_gram118_run16 := by decide +kernel

private def box17503_2_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram118_run16.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a1))).map Grid.toRows)
private def box17503_2_gram118_run24 : Option (Grid 11) := box17503_2_gram118_run24Rows.map Grid.ofRows
private theorem box17503_2_gram118_run24_eq : (box17503_2_gram118_run16.bind (run row17503Orientation.signs 8 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a1)) = box17503_2_gram118_run24 := by decide +kernel

private def box17503_2_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram118_run24.bind (run row17503Orientation.signs 6 0xa21021a9927672a5a28575a1))).map Grid.toRows)
private def box17503_2_gram118_run32 : Option (Grid 11) := box17503_2_gram118_run32Rows.map Grid.ofRows
private theorem box17503_2_gram118_run32_eq : (box17503_2_gram118_run24.bind (run row17503Orientation.signs 6 0xa21021a9927672a5a28575a1)) = box17503_2_gram118_run32 := by decide +kernel

private theorem box17503_2_gram118_run : box17503_2_gram116_right.bind (run row17503Orientation.signs 38 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031a98071a4745375a154a190a14381a9419041512053a851a850a8918484a1a081) = box17503_2_gram118_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031a98071a4745375a154a190a14381a9419041512053a851a850a8918484a1a081 box17503_2_gram118_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031a98071a4745375a154a190a14381a941 box17503_2_gram118_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031 box17503_2_gram118_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a1 box17503_2_gram118_run24_eq (box17503_2_gram118_run32_eq))))

def box17503_2_gram118 : Tree 11 := .close 38 0xa21021a9927672a5a28575a1823121305120321021a9927697a172a121a0a98050a871a474a190a1a0414031a98071a4745375a154a190a14381a9419041512053a851a850a8918484a1a081
private theorem box17503_2_gram118_checked : box17503_2_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram116_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram118_run (by decide +kernel)

def box17503_2_gram116 : Tree 11 := .split 5 0xa341a0414031438184a1 1 10 (53481017520955) box17503_2_gram117 box17503_2_gram118
private theorem box17503_2_gram116_checked : box17503_2_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram115_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram116_run box17503_2_gram116_left_eq box17503_2_gram116_right_eq box17503_2_gram117_checked box17503_2_gram118_checked

private def box17503_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram115_right.bind (run row17503Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17503_2_gram119_run0 : Option (Grid 11) := box17503_2_gram119_run0Rows.map Grid.ofRows
private theorem box17503_2_gram119_run0_eq : (box17503_2_gram115_right.bind (run row17503Orientation.signs 1 0x4031)) = box17503_2_gram119_run0 := by decide +kernel

private theorem box17503_2_gram119_run : box17503_2_gram115_right.bind (run row17503Orientation.signs 1 0x4031) = box17503_2_gram119_run0 :=
  box17503_2_gram119_run0_eq

private def box17503_2_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram119_run0 0 0 1 10 (53481017520955) false).map Grid.toRows)
private def box17503_2_gram119_left : Option (Grid 11) := box17503_2_gram119_leftRows.map Grid.ofRows
private theorem box17503_2_gram119_left_eq : splitChild? row17503Orientation.signs box17503_2_gram119_run0 0 0 1 10 (53481017520955) false = box17503_2_gram119_left := by decide +kernel

private def box17503_2_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram119_run0 0 0 1 10 (53481017520955) true).map Grid.toRows)
private def box17503_2_gram119_right : Option (Grid 11) := box17503_2_gram119_rightRows.map Grid.ofRows
private theorem box17503_2_gram119_right_eq : splitChild? row17503Orientation.signs box17503_2_gram119_run0 0 0 1 10 (53481017520955) true = box17503_2_gram119_right := by decide +kernel

private def box17503_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram119_left.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251a98051a85187908387a175a19381512051a850a8918487a384a1a381a081a041))).map Grid.toRows)
private def box17503_2_gram120_run0 : Option (Grid 11) := box17503_2_gram120_run0Rows.map Grid.ofRows
private theorem box17503_2_gram120_run0_eq : (box17503_2_gram119_left.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251a98051a85187908387a175a19381512051a850a8918487a384a1a381a081a041)) = box17503_2_gram120_run0 := by decide +kernel

private def box17503_2_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram120_run0.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251a98051a85187908387a175a193815120))).map Grid.toRows)
private def box17503_2_gram120_run8 : Option (Grid 11) := box17503_2_gram120_run8Rows.map Grid.ofRows
private theorem box17503_2_gram120_run8_eq : (box17503_2_gram120_run0.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251a98051a85187908387a175a193815120)) = box17503_2_gram120_run8 := by decide +kernel

private def box17503_2_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram120_run8.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251))).map Grid.toRows)
private def box17503_2_gram120_run16 : Option (Grid 11) := box17503_2_gram120_run16Rows.map Grid.ofRows
private theorem box17503_2_gram120_run16_eq : (box17503_2_gram120_run8.bind (run row17503Orientation.signs 8 0x312021a99276a97497a174a172a197817481a251)) = box17503_2_gram120_run16 := by decide +kernel

private def box17503_2_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram120_run16.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_2_gram120_run24 : Option (Grid 11) := box17503_2_gram120_run24Rows.map Grid.ofRows
private theorem box17503_2_gram120_run24_eq : (box17503_2_gram120_run16.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_2_gram120_run24 := by decide +kernel

private theorem box17503_2_gram120_run : box17503_2_gram119_left.bind (run row17503Orientation.signs 26 0x312021a99276a97497a174a172a197817481a251a98051a85187908387a175a19381512051a850a8918487a384a1a381a081a041) = box17503_2_gram120_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312021a99276a97497a174a172a197817481a251a98051a85187908387a175a19381512051a850a8918487a384a1a381a081a041 box17503_2_gram120_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a99276a97497a174a172a197817481a251a98051a85187908387a175a193815120 box17503_2_gram120_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a99276a97497a174a172a197817481a251 box17503_2_gram120_run16_eq (box17503_2_gram120_run24_eq)))

def box17503_2_gram120 : Tree 11 := .close 26 0x312021a99276a97497a174a172a197817481a251a98051a85187908387a175a19381512051a850a8918487a384a1a381a081a041
private theorem box17503_2_gram120_checked : box17503_2_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram119_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram120_run (by decide +kernel)

private def box17503_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram119_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a251725151a8745375a154a1512050a8a081a04140314381a94153a851a8918484a1a381))).map Grid.toRows)
private def box17503_2_gram121_run0 : Option (Grid 11) := box17503_2_gram121_run0Rows.map Grid.ofRows
private theorem box17503_2_gram121_run0_eq : (box17503_2_gram119_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a251725151a8745375a154a1512050a8a081a04140314381a94153a851a8918484a1a381)) = box17503_2_gram121_run0 := by decide +kernel

private def box17503_2_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram121_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a251725151a8745375a154a1512050a8a081a041))).map Grid.toRows)
private def box17503_2_gram121_run8 : Option (Grid 11) := box17503_2_gram121_run8Rows.map Grid.ofRows
private theorem box17503_2_gram121_run8_eq : (box17503_2_gram121_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a251725151a8745375a154a1512050a8a081a041)) = box17503_2_gram121_run8 := by decide +kernel

private def box17503_2_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram121_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a2517251))).map Grid.toRows)
private def box17503_2_gram121_run16 : Option (Grid 11) := box17503_2_gram121_run16Rows.map Grid.ofRows
private theorem box17503_2_gram121_run16_eq : (box17503_2_gram121_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a2517251)) = box17503_2_gram121_run16 := by decide +kernel

private def box17503_2_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram121_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a974976297a192a1a371a2517251))).map Grid.toRows)
private def box17503_2_gram121_run24 : Option (Grid 11) := box17503_2_gram121_run24Rows.map Grid.ofRows
private theorem box17503_2_gram121_run24_eq : (box17503_2_gram121_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a974976297a192a1a371a2517251)) = box17503_2_gram121_run24 := by decide +kernel

private def box17503_2_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram121_run24.bind (run row17503Orientation.signs 4 0x321021a932a89276))).map Grid.toRows)
private def box17503_2_gram121_run32 : Option (Grid 11) := box17503_2_gram121_run32Rows.map Grid.ofRows
private theorem box17503_2_gram121_run32_eq : (box17503_2_gram121_run24.bind (run row17503Orientation.signs 4 0x321021a932a89276)) = box17503_2_gram121_run32 := by decide +kernel

private theorem box17503_2_gram121_run : box17503_2_gram119_right.bind (run row17503Orientation.signs 36 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a251725151a8745375a154a1512050a8a081a04140314381a94153a851a8918484a1a381) = box17503_2_gram121_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a251725151a8745375a154a1512050a8a081a04140314381a94153a851a8918484a1a381 box17503_2_gram121_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a251725151a8745375a154a1512050a8a081a041 box17503_2_gram121_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a2517251 box17503_2_gram121_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a8927682a5a974976297a192a1a371a2517251 box17503_2_gram121_run24_eq (box17503_2_gram121_run32_eq))))

def box17503_2_gram121 : Tree 11 := .close 36 0x321021a932a8927682a5a974976297a192a1a371a251725121a0927697a471a475a174a1a251725151a8745375a154a1512050a8a081a04140314381a94153a851a8918484a1a381
private theorem box17503_2_gram121_checked : box17503_2_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram119_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram121_run (by decide +kernel)

def box17503_2_gram119 : Tree 11 := .split 1 0x4031 1 10 (53481017520955) box17503_2_gram120 box17503_2_gram121
private theorem box17503_2_gram119_checked : box17503_2_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram115_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram119_run box17503_2_gram119_left_eq box17503_2_gram119_right_eq box17503_2_gram120_checked box17503_2_gram121_checked

def box17503_2_gram115 : Tree 11 := .split 3 0xa34143818031 8 10 (-156772880508143) box17503_2_gram116 box17503_2_gram119
private theorem box17503_2_gram115_checked : box17503_2_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram114_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram115_run box17503_2_gram115_left_eq box17503_2_gram115_right_eq box17503_2_gram116_checked box17503_2_gram119_checked

private def box17503_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram114_right.bind (run row17503Orientation.signs 8 0xa041403143819041403184a14381a08184318031))).map Grid.toRows)
private def box17503_2_gram122_run0 : Option (Grid 11) := box17503_2_gram122_run0Rows.map Grid.ofRows
private theorem box17503_2_gram122_run0_eq : (box17503_2_gram114_right.bind (run row17503Orientation.signs 8 0xa041403143819041403184a14381a08184318031)) = box17503_2_gram122_run0 := by decide +kernel

private def box17503_2_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram122_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_2_gram122_run8 : Option (Grid 11) := box17503_2_gram122_run8Rows.map Grid.ofRows
private theorem box17503_2_gram122_run8_eq : (box17503_2_gram122_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_2_gram122_run8 := by decide +kernel

private theorem box17503_2_gram122_run : box17503_2_gram114_right.bind (run row17503Orientation.signs 10 0xa041403143819041403184a14381a08184318031) = box17503_2_gram122_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403143819041403184a14381a08184318031 box17503_2_gram122_run0_eq (box17503_2_gram122_run8_eq)

private def box17503_2_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram122_run8 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram122_left : Option (Grid 11) := box17503_2_gram122_leftRows.map Grid.ofRows
private theorem box17503_2_gram122_left_eq : splitChild? row17503Orientation.signs box17503_2_gram122_run8 0 0 8 10 (-156772880508143) false = box17503_2_gram122_left := by decide +kernel

private def box17503_2_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram122_run8 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram122_right : Option (Grid 11) := box17503_2_gram122_rightRows.map Grid.ofRows
private theorem box17503_2_gram122_right_eq : splitChild? row17503Orientation.signs box17503_2_gram122_run8 0 0 8 10 (-156772880508143) true = box17503_2_gram122_right := by decide +kernel

private def box17503_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram122_left.bind (run row17503Orientation.signs 8 0x75a17521512021a97296927697a192a172a1a94121a091a851a850a8a081))).map Grid.toRows)
private def box17503_2_gram123_run0 : Option (Grid 11) := box17503_2_gram123_run0Rows.map Grid.ofRows
private theorem box17503_2_gram123_run0_eq : (box17503_2_gram122_left.bind (run row17503Orientation.signs 8 0x75a17521512021a97296927697a192a172a1a94121a091a851a850a8a081)) = box17503_2_gram123_run0 := by decide +kernel

private def box17503_2_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram123_run0.bind (run row17503Orientation.signs 7 0x75a17521512021a97296927697a1))).map Grid.toRows)
private def box17503_2_gram123_run8 : Option (Grid 11) := box17503_2_gram123_run8Rows.map Grid.ofRows
private theorem box17503_2_gram123_run8_eq : (box17503_2_gram123_run0.bind (run row17503Orientation.signs 7 0x75a17521512021a97296927697a1)) = box17503_2_gram123_run8 := by decide +kernel

private theorem box17503_2_gram123_run : box17503_2_gram122_left.bind (run row17503Orientation.signs 15 0x75a17521512021a97296927697a192a172a1a94121a091a851a850a8a081) = box17503_2_gram123_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x75a17521512021a97296927697a192a172a1a94121a091a851a850a8a081 box17503_2_gram123_run0_eq (box17503_2_gram123_run8_eq)

def box17503_2_gram123 : Tree 11 := .close 15 0x75a17521512021a97296927697a192a172a1a94121a091a851a850a8a081
private theorem box17503_2_gram123_checked : box17503_2_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram122_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram123_run (by decide +kernel)

private def box17503_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram122_right.bind (run row17503Orientation.signs 2 0x42a091a8))).map Grid.toRows)
private def box17503_2_gram124_run0 : Option (Grid 11) := box17503_2_gram124_run0Rows.map Grid.ofRows
private theorem box17503_2_gram124_run0_eq : (box17503_2_gram122_right.bind (run row17503Orientation.signs 2 0x42a091a8)) = box17503_2_gram124_run0 := by decide +kernel

private theorem box17503_2_gram124_run : box17503_2_gram122_right.bind (run row17503Orientation.signs 2 0x42a091a8) = box17503_2_gram124_run0 :=
  box17503_2_gram124_run0_eq

private def box17503_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram124_run0 0 0 1 10 (53481017520955) false).map Grid.toRows)
private def box17503_2_gram124_left : Option (Grid 11) := box17503_2_gram124_leftRows.map Grid.ofRows
private theorem box17503_2_gram124_left_eq : splitChild? row17503Orientation.signs box17503_2_gram124_run0 0 0 1 10 (53481017520955) false = box17503_2_gram124_left := by decide +kernel

private def box17503_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram124_run0 0 0 1 10 (53481017520955) true).map Grid.toRows)
private def box17503_2_gram124_right : Option (Grid 11) := box17503_2_gram124_rightRows.map Grid.ofRows
private theorem box17503_2_gram124_right_eq : splitChild? row17503Orientation.signs box17503_2_gram124_run0 0 0 1 10 (53481017520955) true = box17503_2_gram124_right := by decide +kernel

private def box17503_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram124_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572a1a251a94121a08240512021a951a850a842989276918497a184a172a140a1a941a04121a0))).map Grid.toRows)
private def box17503_2_gram125_run0 : Option (Grid 11) := box17503_2_gram125_run0Rows.map Grid.ofRows
private theorem box17503_2_gram125_run0_eq : (box17503_2_gram124_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572a1a251a94121a08240512021a951a850a842989276918497a184a172a140a1a941a04121a0)) = box17503_2_gram125_run0 := by decide +kernel

private def box17503_2_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram125_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572a1a251a94121a08240512021a951a850a842989276))).map Grid.toRows)
private def box17503_2_gram125_run8 : Option (Grid 11) := box17503_2_gram125_run8Rows.map Grid.ofRows
private theorem box17503_2_gram125_run8_eq : (box17503_2_gram125_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572a1a251a94121a08240512021a951a850a842989276)) = box17503_2_gram125_run8 := by decide +kernel

private def box17503_2_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram125_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28572a1a251a941))).map Grid.toRows)
private def box17503_2_gram125_run16 : Option (Grid 11) := box17503_2_gram125_run16Rows.map Grid.ofRows
private theorem box17503_2_gram125_run16_eq : (box17503_2_gram125_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a28572a1a251a941)) = box17503_2_gram125_run16 := by decide +kernel

private theorem box17503_2_gram125_run : box17503_2_gram124_left.bind (run row17503Orientation.signs 23 0xa21021a99276a28572a1a251a94121a08240512021a951a850a842989276918497a184a172a140a1a941a04121a0) = box17503_2_gram125_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a28572a1a251a94121a08240512021a951a850a842989276918497a184a172a140a1a941a04121a0 box17503_2_gram125_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a28572a1a251a94121a08240512021a951a850a842989276 box17503_2_gram125_run8_eq (box17503_2_gram125_run16_eq))

def box17503_2_gram125 : Tree 11 := .close 23 0xa21021a99276a28572a1a251a94121a08240512021a951a850a842989276918497a184a172a140a1a941a04121a0
private theorem box17503_2_gram125_checked : box17503_2_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram124_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram125_run (by decide +kernel)

private def box17503_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram124_right.bind (run row17503Orientation.signs 8 0x752121305120321021a97296927697a175a192a172a121a0a980512051a850a8908484a190a140a1a081a941))).map Grid.toRows)
private def box17503_2_gram126_run0 : Option (Grid 11) := box17503_2_gram126_run0Rows.map Grid.ofRows
private theorem box17503_2_gram126_run0_eq : (box17503_2_gram124_right.bind (run row17503Orientation.signs 8 0x752121305120321021a97296927697a175a192a172a121a0a980512051a850a8908484a190a140a1a081a941)) = box17503_2_gram126_run0 := by decide +kernel

private def box17503_2_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram126_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a97296927697a175a192a172a121a0a9805120))).map Grid.toRows)
private def box17503_2_gram126_run8 : Option (Grid 11) := box17503_2_gram126_run8Rows.map Grid.ofRows
private theorem box17503_2_gram126_run8_eq : (box17503_2_gram126_run0.bind (run row17503Orientation.signs 8 0x752121305120321021a97296927697a175a192a172a121a0a9805120)) = box17503_2_gram126_run8 := by decide +kernel

private def box17503_2_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram126_run8.bind (run row17503Orientation.signs 6 0x752121305120321021a97296))).map Grid.toRows)
private def box17503_2_gram126_run16 : Option (Grid 11) := box17503_2_gram126_run16Rows.map Grid.ofRows
private theorem box17503_2_gram126_run16_eq : (box17503_2_gram126_run8.bind (run row17503Orientation.signs 6 0x752121305120321021a97296)) = box17503_2_gram126_run16 := by decide +kernel

private theorem box17503_2_gram126_run : box17503_2_gram124_right.bind (run row17503Orientation.signs 22 0x752121305120321021a97296927697a175a192a172a121a0a980512051a850a8908484a190a140a1a081a941) = box17503_2_gram126_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x752121305120321021a97296927697a175a192a172a121a0a980512051a850a8908484a190a140a1a081a941 box17503_2_gram126_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x752121305120321021a97296927697a175a192a172a121a0a9805120 box17503_2_gram126_run8_eq (box17503_2_gram126_run16_eq))

def box17503_2_gram126 : Tree 11 := .close 22 0x752121305120321021a97296927697a175a192a172a121a0a980512051a850a8908484a190a140a1a081a941
private theorem box17503_2_gram126_checked : box17503_2_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram124_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram126_run (by decide +kernel)

def box17503_2_gram124 : Tree 11 := .split 2 0x42a091a8 1 10 (53481017520955) box17503_2_gram125 box17503_2_gram126
private theorem box17503_2_gram124_checked : box17503_2_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram122_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram124_run box17503_2_gram124_left_eq box17503_2_gram124_right_eq box17503_2_gram125_checked box17503_2_gram126_checked

def box17503_2_gram122 : Tree 11 := .split 10 0xa041403143819041403184a14381a08184318031 8 10 (-156772880508143) box17503_2_gram123 box17503_2_gram124
private theorem box17503_2_gram122_checked : box17503_2_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram114_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram122_run box17503_2_gram122_left_eq box17503_2_gram122_right_eq box17503_2_gram123_checked box17503_2_gram124_checked

def box17503_2_gram114 : Tree 11 := .split 2 0xa28582a5 1 8 (170531361739392) box17503_2_gram115 box17503_2_gram122
private theorem box17503_2_gram114_checked : box17503_2_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram110_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram114_run box17503_2_gram114_left_eq box17503_2_gram114_right_eq box17503_2_gram115_checked box17503_2_gram122_checked

def box17503_2_gram110 : Tree 11 := .split 1 0x72a1 8 10 (-169684363381541) box17503_2_gram111 box17503_2_gram114
private theorem box17503_2_gram110_checked : box17503_2_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram109_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram110_run box17503_2_gram110_left_eq box17503_2_gram110_right_eq box17503_2_gram111_checked box17503_2_gram114_checked

private theorem box17503_2_gram127_run : box17503_2_gram109_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram109_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram109_right

private def box17503_2_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram109_right 0 0 8 10 (-169684363381541) false).map Grid.toRows)
private def box17503_2_gram127_left : Option (Grid 11) := box17503_2_gram127_leftRows.map Grid.ofRows
private theorem box17503_2_gram127_left_eq : splitChild? row17503Orientation.signs box17503_2_gram109_right 0 0 8 10 (-169684363381541) false = box17503_2_gram127_left := by decide +kernel

private def box17503_2_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram109_right 0 0 8 10 (-169684363381541) true).map Grid.toRows)
private def box17503_2_gram127_right : Option (Grid 11) := box17503_2_gram127_rightRows.map Grid.ofRows
private theorem box17503_2_gram127_right_eq : splitChild? row17503Orientation.signs box17503_2_gram109_right 0 0 8 10 (-169684363381541) true = box17503_2_gram127_right := by decide +kernel

private def box17503_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram127_left.bind (run row17503Orientation.signs 3 0xa94191a884a1))).map Grid.toRows)
private def box17503_2_gram128_run0 : Option (Grid 11) := box17503_2_gram128_run0Rows.map Grid.ofRows
private theorem box17503_2_gram128_run0_eq : (box17503_2_gram127_left.bind (run row17503Orientation.signs 3 0xa94191a884a1)) = box17503_2_gram128_run0 := by decide +kernel

private theorem box17503_2_gram128_run : box17503_2_gram127_left.bind (run row17503Orientation.signs 3 0xa94191a884a1) = box17503_2_gram128_run0 :=
  box17503_2_gram128_run0_eq

private def box17503_2_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram128_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram128_left : Option (Grid 11) := box17503_2_gram128_leftRows.map Grid.ofRows
private theorem box17503_2_gram128_left_eq : splitChild? row17503Orientation.signs box17503_2_gram128_run0 0 0 1 8 (170531361739392) false = box17503_2_gram128_left := by decide +kernel

private def box17503_2_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram128_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram128_right : Option (Grid 11) := box17503_2_gram128_rightRows.map Grid.ofRows
private theorem box17503_2_gram128_right_eq : splitChild? row17503Orientation.signs box17503_2_gram128_run0 0 0 1 8 (170531361739392) true = box17503_2_gram128_right := by decide +kernel

private def box17503_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram128_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a07296718397a187a192a1a041403121a04381a041403171a47483718387a184a14381a0818031))).map Grid.toRows)
private def box17503_2_gram129_run0 : Option (Grid 11) := box17503_2_gram129_run0Rows.map Grid.ofRows
private theorem box17503_2_gram129_run0_eq : (box17503_2_gram128_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a07296718397a187a192a1a041403121a04381a041403171a47483718387a184a14381a0818031)) = box17503_2_gram129_run0 := by decide +kernel

private def box17503_2_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram129_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a07296718397a187a192a1a041403121a04381a0414031))).map Grid.toRows)
private def box17503_2_gram129_run8 : Option (Grid 11) := box17503_2_gram129_run8Rows.map Grid.ofRows
private theorem box17503_2_gram129_run8_eq : (box17503_2_gram129_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a07296718397a187a192a1a041403121a04381a0414031)) = box17503_2_gram129_run8 := by decide +kernel

private def box17503_2_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram129_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a07296718397a1))).map Grid.toRows)
private def box17503_2_gram129_run16 : Option (Grid 11) := box17503_2_gram129_run16Rows.map Grid.ofRows
private theorem box17503_2_gram129_run16_eq : (box17503_2_gram129_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321082a5a27121a07296718397a1)) = box17503_2_gram129_run16 := by decide +kernel

private def box17503_2_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram129_run16.bind (run row17503Orientation.signs 5 0x21a77296a28592a18231))).map Grid.toRows)
private def box17503_2_gram129_run24 : Option (Grid 11) := box17503_2_gram129_run24Rows.map Grid.ofRows
private theorem box17503_2_gram129_run24_eq : (box17503_2_gram129_run16.bind (run row17503Orientation.signs 5 0x21a77296a28592a18231)) = box17503_2_gram129_run24 := by decide +kernel

private theorem box17503_2_gram129_run : box17503_2_gram128_left.bind (run row17503Orientation.signs 29 0x21a77296a28592a182312180321082a5a27121a07296718397a187a192a1a041403121a04381a041403171a47483718387a184a14381a0818031) = box17503_2_gram129_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a77296a28592a182312180321082a5a27121a07296718397a187a192a1a041403121a04381a041403171a47483718387a184a14381a0818031 box17503_2_gram129_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a77296a28592a182312180321082a5a27121a07296718397a187a192a1a041403121a04381a0414031 box17503_2_gram129_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a77296a28592a182312180321082a5a27121a07296718397a1 box17503_2_gram129_run16_eq (box17503_2_gram129_run24_eq)))

def box17503_2_gram129 : Tree 11 := .close 29 0x21a77296a28592a182312180321082a5a27121a07296718397a187a192a1a041403121a04381a041403171a47483718387a184a14381a0818031
private theorem box17503_2_gram129_checked : box17503_2_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram128_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram129_run (by decide +kernel)

private def box17503_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram128_right.bind (run row17503Orientation.signs 3 0xa18484a18431))).map Grid.toRows)
private def box17503_2_gram130_run0 : Option (Grid 11) := box17503_2_gram130_run0Rows.map Grid.ofRows
private theorem box17503_2_gram130_run0_eq : (box17503_2_gram128_right.bind (run row17503Orientation.signs 3 0xa18484a18431)) = box17503_2_gram130_run0 := by decide +kernel

private theorem box17503_2_gram130_run : box17503_2_gram128_right.bind (run row17503Orientation.signs 3 0xa18484a18431) = box17503_2_gram130_run0 :=
  box17503_2_gram130_run0_eq

def box17503_2_gram130 : Tree 11 := .close 3 0xa18484a18431
private theorem box17503_2_gram130_checked : box17503_2_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram128_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram130_run (by decide +kernel)

def box17503_2_gram128 : Tree 11 := .split 3 0xa94191a884a1 1 8 (170531361739392) box17503_2_gram129 box17503_2_gram130
private theorem box17503_2_gram128_checked : box17503_2_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram127_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram128_run box17503_2_gram128_left_eq box17503_2_gram128_right_eq box17503_2_gram129_checked box17503_2_gram130_checked

private theorem box17503_2_gram131_run : box17503_2_gram127_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram127_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram127_right

private def box17503_2_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram127_right 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram131_left : Option (Grid 11) := box17503_2_gram131_leftRows.map Grid.ofRows
private theorem box17503_2_gram131_left_eq : splitChild? row17503Orientation.signs box17503_2_gram127_right 0 0 1 8 (170531361739392) false = box17503_2_gram131_left := by decide +kernel

private def box17503_2_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram127_right 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram131_right : Option (Grid 11) := box17503_2_gram131_rightRows.map Grid.ofRows
private theorem box17503_2_gram131_right_eq : splitChild? row17503Orientation.signs box17503_2_gram127_right 0 0 1 8 (170531361739392) true = box17503_2_gram131_right := by decide +kernel

private def box17503_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram131_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram132_run0 : Option (Grid 11) := box17503_2_gram132_run0Rows.map Grid.ofRows
private theorem box17503_2_gram132_run0_eq : (box17503_2_gram131_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram132_run0 := by decide +kernel

private theorem box17503_2_gram132_run : box17503_2_gram131_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram132_run0 :=
  box17503_2_gram132_run0_eq

private def box17503_2_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram132_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram132_left : Option (Grid 11) := box17503_2_gram132_leftRows.map Grid.ofRows
private theorem box17503_2_gram132_left_eq : splitChild? row17503Orientation.signs box17503_2_gram132_run0 0 0 1 10 (79303983267751) false = box17503_2_gram132_left := by decide +kernel

private def box17503_2_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram132_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram132_right : Option (Grid 11) := box17503_2_gram132_rightRows.map Grid.ofRows
private theorem box17503_2_gram132_right_eq : splitChild? row17503Orientation.signs box17503_2_gram132_run0 0 0 1 10 (79303983267751) true = box17503_2_gram132_right := by decide +kernel

private def box17503_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram132_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371))).map Grid.toRows)
private def box17503_2_gram133_run0 : Option (Grid 11) := box17503_2_gram133_run0Rows.map Grid.ofRows
private theorem box17503_2_gram133_run0_eq : (box17503_2_gram132_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371)) = box17503_2_gram133_run0 := by decide +kernel

private theorem box17503_2_gram133_run : box17503_2_gram132_left.bind (run row17503Orientation.signs 5 0xa0414031438184a1a371) = box17503_2_gram133_run0 :=
  box17503_2_gram133_run0_eq

private def box17503_2_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram133_run0 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram133_left : Option (Grid 11) := box17503_2_gram133_leftRows.map Grid.ofRows
private theorem box17503_2_gram133_left_eq : splitChild? row17503Orientation.signs box17503_2_gram133_run0 0 0 8 10 (-156772880508143) false = box17503_2_gram133_left := by decide +kernel

private def box17503_2_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram133_run0 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram133_right : Option (Grid 11) := box17503_2_gram133_rightRows.map Grid.ofRows
private theorem box17503_2_gram133_right_eq : splitChild? row17503Orientation.signs box17503_2_gram133_run0 0 0 8 10 (-156772880508143) true = box17503_2_gram133_right := by decide +kernel

private def box17503_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram133_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081))).map Grid.toRows)
private def box17503_2_gram134_run0 : Option (Grid 11) := box17503_2_gram134_run0Rows.map Grid.ofRows
private theorem box17503_2_gram134_run0_eq : (box17503_2_gram133_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081)) = box17503_2_gram134_run0 := by decide +kernel

private def box17503_2_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram134_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231218082a5))).map Grid.toRows)
private def box17503_2_gram134_run8 : Option (Grid 11) := box17503_2_gram134_run8Rows.map Grid.ofRows
private theorem box17503_2_gram134_run8_eq : (box17503_2_gram134_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a18231218082a5)) = box17503_2_gram134_run8 := by decide +kernel

private theorem box17503_2_gram134_run : box17503_2_gram133_left.bind (run row17503Orientation.signs 15 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081) = box17503_2_gram134_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081 box17503_2_gram134_run0_eq (box17503_2_gram134_run8_eq)

def box17503_2_gram134 : Tree 11 := .close 15 0x21a77296a28592a18231218082a5a271729697a192a1a94121a091a8a081
private theorem box17503_2_gram134_checked : box17503_2_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram133_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram134_run (by decide +kernel)

private def box17503_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram133_right.bind (run row17503Orientation.signs 5 0x53a8a381a341438184a1))).map Grid.toRows)
private def box17503_2_gram135_run0 : Option (Grid 11) := box17503_2_gram135_run0Rows.map Grid.ofRows
private theorem box17503_2_gram135_run0_eq : (box17503_2_gram133_right.bind (run row17503Orientation.signs 5 0x53a8a381a341438184a1)) = box17503_2_gram135_run0 := by decide +kernel

private theorem box17503_2_gram135_run : box17503_2_gram133_right.bind (run row17503Orientation.signs 5 0x53a8a381a341438184a1) = box17503_2_gram135_run0 :=
  box17503_2_gram135_run0_eq

private def box17503_2_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram135_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram135_left : Option (Grid 11) := box17503_2_gram135_leftRows.map Grid.ofRows
private theorem box17503_2_gram135_left_eq : splitChild? row17503Orientation.signs box17503_2_gram135_run0 0 0 1 8 (158043378044919) false = box17503_2_gram135_left := by decide +kernel

private def box17503_2_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram135_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram135_right : Option (Grid 11) := box17503_2_gram135_rightRows.map Grid.ofRows
private theorem box17503_2_gram135_right_eq : splitChild? row17503Orientation.signs box17503_2_gram135_run0 0 0 1 8 (158043378044919) true = box17503_2_gram135_right := by decide +kernel

private def box17503_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram135_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a891845183a981a0818031))).map Grid.toRows)
private def box17503_2_gram136_run0 : Option (Grid 11) := box17503_2_gram136_run0Rows.map Grid.ofRows
private theorem box17503_2_gram136_run0_eq : (box17503_2_gram135_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a2512180215051a850a891845183a981a0818031)) = box17503_2_gram136_run0 := by decide +kernel

private def box17503_2_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram136_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a2512180))).map Grid.toRows)
private def box17503_2_gram136_run8 : Option (Grid 11) := box17503_2_gram136_run8Rows.map Grid.ofRows
private theorem box17503_2_gram136_run8_eq : (box17503_2_gram136_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a2512180)) = box17503_2_gram136_run8 := by decide +kernel

private theorem box17503_2_gram136_run : box17503_2_gram135_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a2512180215051a850a891845183a981a0818031) = box17503_2_gram136_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a2512180215051a850a891845183a981a0818031 box17503_2_gram136_run0_eq (box17503_2_gram136_run8_eq)

def box17503_2_gram136 : Tree 11 := .close 14 0x927697a192a172a1a2512180215051a850a891845183a981a0818031
private theorem box17503_2_gram136_checked : box17503_2_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram135_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram136_run (by decide +kernel)

private def box17503_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram135_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a941823121a0512051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_2_gram137_run0 : Option (Grid 11) := box17503_2_gram137_run0Rows.map Grid.ofRows
private theorem box17503_2_gram137_run0_eq : (box17503_2_gram135_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a941823121a0512051a850a8918484a1a0818031)) = box17503_2_gram137_run0 := by decide +kernel

private def box17503_2_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram137_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a9418231))).map Grid.toRows)
private def box17503_2_gram137_run8 : Option (Grid 11) := box17503_2_gram137_run8Rows.map Grid.ofRows
private theorem box17503_2_gram137_run8_eq : (box17503_2_gram137_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a251a9418231)) = box17503_2_gram137_run8 := by decide +kernel

private theorem box17503_2_gram137_run : box17503_2_gram135_right.bind (run row17503Orientation.signs 16 0x21a77296a28597a192a1a251a941823121a0512051a850a8918484a1a0818031) = box17503_2_gram137_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1a251a941823121a0512051a850a8918484a1a0818031 box17503_2_gram137_run0_eq (box17503_2_gram137_run8_eq)

def box17503_2_gram137 : Tree 11 := .close 16 0x21a77296a28597a192a1a251a941823121a0512051a850a8918484a1a0818031
private theorem box17503_2_gram137_checked : box17503_2_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram135_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram137_run (by decide +kernel)

def box17503_2_gram135 : Tree 11 := .split 5 0x53a8a381a341438184a1 1 8 (158043378044919) box17503_2_gram136 box17503_2_gram137
private theorem box17503_2_gram135_checked : box17503_2_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram133_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram135_run box17503_2_gram135_left_eq box17503_2_gram135_right_eq box17503_2_gram136_checked box17503_2_gram137_checked

def box17503_2_gram133 : Tree 11 := .split 5 0xa0414031438184a1a371 8 10 (-156772880508143) box17503_2_gram134 box17503_2_gram135
private theorem box17503_2_gram133_checked : box17503_2_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram132_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram133_run box17503_2_gram133_left_eq box17503_2_gram133_right_eq box17503_2_gram134_checked box17503_2_gram135_checked

private def box17503_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram132_right.bind (run row17503Orientation.signs 7 0xa341a0414031438191a451a484a1))).map Grid.toRows)
private def box17503_2_gram138_run0 : Option (Grid 11) := box17503_2_gram138_run0Rows.map Grid.ofRows
private theorem box17503_2_gram138_run0_eq : (box17503_2_gram132_right.bind (run row17503Orientation.signs 7 0xa341a0414031438191a451a484a1)) = box17503_2_gram138_run0 := by decide +kernel

private theorem box17503_2_gram138_run : box17503_2_gram132_right.bind (run row17503Orientation.signs 7 0xa341a0414031438191a451a484a1) = box17503_2_gram138_run0 :=
  box17503_2_gram138_run0_eq

private def box17503_2_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram138_run0 0 0 8 10 (-156772880508143) false).map Grid.toRows)
private def box17503_2_gram138_left : Option (Grid 11) := box17503_2_gram138_leftRows.map Grid.ofRows
private theorem box17503_2_gram138_left_eq : splitChild? row17503Orientation.signs box17503_2_gram138_run0 0 0 8 10 (-156772880508143) false = box17503_2_gram138_left := by decide +kernel

private def box17503_2_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram138_run0 0 0 8 10 (-156772880508143) true).map Grid.toRows)
private def box17503_2_gram138_right : Option (Grid 11) := box17503_2_gram138_rightRows.map Grid.ofRows
private theorem box17503_2_gram138_right_eq : splitChild? row17503Orientation.signs box17503_2_gram138_run0 0 0 8 10 (-156772880508143) true = box17503_2_gram138_right := by decide +kernel

private def box17503_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram138_left.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a371a271321053a8729671a4718397a187a174a192a172a1a94121a091a871a47483718387a184a1a081))).map Grid.toRows)
private def box17503_2_gram139_run0 : Option (Grid 11) := box17503_2_gram139_run0Rows.map Grid.ofRows
private theorem box17503_2_gram139_run0_eq : (box17503_2_gram138_left.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a371a271321053a8729671a4718397a187a174a192a172a1a94121a091a871a47483718387a184a1a081)) = box17503_2_gram139_run0 := by decide +kernel

private def box17503_2_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram139_run0.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a371a271321053a8729671a4718397a187a174a192a172a1a941))).map Grid.toRows)
private def box17503_2_gram139_run8 : Option (Grid 11) := box17503_2_gram139_run8Rows.map Grid.ofRows
private theorem box17503_2_gram139_run8_eq : (box17503_2_gram139_run0.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a371a271321053a8729671a4718397a187a174a192a172a1a941)) = box17503_2_gram139_run8 := by decide +kernel

private def box17503_2_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram139_run8.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a371a271321053a87296))).map Grid.toRows)
private def box17503_2_gram139_run16 : Option (Grid 11) := box17503_2_gram139_run16Rows.map Grid.ofRows
private theorem box17503_2_gram139_run16_eq : (box17503_2_gram139_run8.bind (run row17503Orientation.signs 8 0x813232818231213032a882a5a385a371a271321053a87296)) = box17503_2_gram139_run16 := by decide +kernel

private def box17503_2_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram139_run16.bind (run row17503Orientation.signs 4 0x8132328182312130))).map Grid.toRows)
private def box17503_2_gram139_run24 : Option (Grid 11) := box17503_2_gram139_run24Rows.map Grid.ofRows
private theorem box17503_2_gram139_run24_eq : (box17503_2_gram139_run16.bind (run row17503Orientation.signs 4 0x8132328182312130)) = box17503_2_gram139_run24 := by decide +kernel

private theorem box17503_2_gram139_run : box17503_2_gram138_left.bind (run row17503Orientation.signs 28 0x813232818231213032a882a5a385a371a271321053a8729671a4718397a187a174a192a172a1a94121a091a871a47483718387a184a1a081) = box17503_2_gram139_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x813232818231213032a882a5a385a371a271321053a8729671a4718397a187a174a192a172a1a94121a091a871a47483718387a184a1a081 box17503_2_gram139_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x813232818231213032a882a5a385a371a271321053a8729671a4718397a187a174a192a172a1a941 box17503_2_gram139_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x813232818231213032a882a5a385a371a271321053a87296 box17503_2_gram139_run16_eq (box17503_2_gram139_run24_eq)))

def box17503_2_gram139 : Tree 11 := .close 28 0x813232818231213032a882a5a385a371a271321053a8729671a4718397a187a174a192a172a1a94121a091a871a47483718387a184a1a081
private theorem box17503_2_gram139_checked : box17503_2_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram138_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram139_run (by decide +kernel)

private def box17503_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram138_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8))).map Grid.toRows)
private def box17503_2_gram140_run0 : Option (Grid 11) := box17503_2_gram140_run0Rows.map Grid.ofRows
private theorem box17503_2_gram140_run0_eq : (box17503_2_gram138_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8)) = box17503_2_gram140_run0 := by decide +kernel

private theorem box17503_2_gram140_run : box17503_2_gram138_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8) = box17503_2_gram140_run0 :=
  box17503_2_gram140_run0_eq

private def box17503_2_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram140_run0 0 0 1 8 (158043378044919) false).map Grid.toRows)
private def box17503_2_gram140_left : Option (Grid 11) := box17503_2_gram140_leftRows.map Grid.ofRows
private theorem box17503_2_gram140_left_eq : splitChild? row17503Orientation.signs box17503_2_gram140_run0 0 0 1 8 (158043378044919) false = box17503_2_gram140_left := by decide +kernel

private def box17503_2_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram140_run0 0 0 1 8 (158043378044919) true).map Grid.toRows)
private def box17503_2_gram140_right : Option (Grid 11) := box17503_2_gram140_rightRows.map Grid.ofRows
private theorem box17503_2_gram140_right_eq : splitChild? row17503Orientation.signs box17503_2_gram140_run0 0 0 1 8 (158043378044919) true = box17503_2_gram140_right := by decide +kernel

private def box17503_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram140_left.bind (run row17503Orientation.signs 8 0x21a7729692a1a25121a051a851989543a081a03153a8a381938143818031))).map Grid.toRows)
private def box17503_2_gram141_run0 : Option (Grid 11) := box17503_2_gram141_run0Rows.map Grid.ofRows
private theorem box17503_2_gram141_run0_eq : (box17503_2_gram140_left.bind (run row17503Orientation.signs 8 0x21a7729692a1a25121a051a851989543a081a03153a8a381938143818031)) = box17503_2_gram141_run0 := by decide +kernel

private def box17503_2_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram141_run0.bind (run row17503Orientation.signs 7 0x21a7729692a1a25121a051a85198))).map Grid.toRows)
private def box17503_2_gram141_run8 : Option (Grid 11) := box17503_2_gram141_run8Rows.map Grid.ofRows
private theorem box17503_2_gram141_run8_eq : (box17503_2_gram141_run0.bind (run row17503Orientation.signs 7 0x21a7729692a1a25121a051a85198)) = box17503_2_gram141_run8 := by decide +kernel

private theorem box17503_2_gram141_run : box17503_2_gram140_left.bind (run row17503Orientation.signs 15 0x21a7729692a1a25121a051a851989543a081a03153a8a381938143818031) = box17503_2_gram141_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a7729692a1a25121a051a851989543a081a03153a8a381938143818031 box17503_2_gram141_run0_eq (box17503_2_gram141_run8_eq)

def box17503_2_gram141 : Tree 11 := .close 15 0x21a7729692a1a25121a051a851989543a081a03153a8a381938143818031
private theorem box17503_2_gram141_checked : box17503_2_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram140_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram141_run (by decide +kernel)

private def box17503_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram140_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_2_gram142_run0 : Option (Grid 11) := box17503_2_gram142_run0Rows.map Grid.ofRows
private theorem box17503_2_gram142_run0_eq : (box17503_2_gram140_right.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031)) = box17503_2_gram142_run0 := by decide +kernel

private def box17503_2_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram142_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a053a891a851a8519871a4918474839543))).map Grid.toRows)
private def box17503_2_gram142_run8 : Option (Grid 11) := box17503_2_gram142_run8Rows.map Grid.ofRows
private theorem box17503_2_gram142_run8_eq : (box17503_2_gram142_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a053a891a851a8519871a4918474839543)) = box17503_2_gram142_run8 := by decide +kernel

private def box17503_2_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram142_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a0))).map Grid.toRows)
private def box17503_2_gram142_run16 : Option (Grid 11) := box17503_2_gram142_run16Rows.map Grid.ofRows
private theorem box17503_2_gram142_run16_eq : (box17503_2_gram142_run8.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a0)) = box17503_2_gram142_run16 := by decide +kernel

private def box17503_2_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram142_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a1))).map Grid.toRows)
private def box17503_2_gram142_run24 : Option (Grid 11) := box17503_2_gram142_run24Rows.map Grid.ofRows
private theorem box17503_2_gram142_run24_eq : (box17503_2_gram142_run16.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a1)) = box17503_2_gram142_run24 := by decide +kernel

private def box17503_2_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram142_run24.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a0))).map Grid.toRows)
private def box17503_2_gram142_run32 : Option (Grid 11) := box17503_2_gram142_run32Rows.map Grid.ofRows
private theorem box17503_2_gram142_run32_eq : (box17503_2_gram142_run24.bind (run row17503Orientation.signs 8 0x21a77296a285824392a142a1a271a2517251425121a0)) = box17503_2_gram142_run32 := by decide +kernel

private def box17503_2_gram142_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram142_run32.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_2_gram142_run40 : Option (Grid 11) := box17503_2_gram142_run40Rows.map Grid.ofRows
private theorem box17503_2_gram142_run40_eq : (box17503_2_gram142_run32.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_2_gram142_run40 := by decide +kernel

private theorem box17503_2_gram142_run : box17503_2_gram140_right.bind (run row17503Orientation.signs 43 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031) = box17503_2_gram142_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031 box17503_2_gram142_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a053a891a851a8519871a4918474839543 box17503_2_gram142_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a0 box17503_2_gram142_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a1 box17503_2_gram142_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285824392a142a1a271a2517251425121a0 box17503_2_gram142_run32_eq (box17503_2_gram142_run40_eq)))))

def box17503_2_gram142 : Tree 11 := .close 43 0x21a77296a285824392a142a1a271a2517251425121a03210519872967183954397a187a175a154a192a193814381a941a041403121a053a891a851a8519871a491847483954387a184a1a38193814381a08184318031
private theorem box17503_2_gram142_checked : box17503_2_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram140_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram142_run (by decide +kernel)

def box17503_2_gram140 : Tree 11 := .split 6 0x97a154a1a94153a891a851a8 1 8 (158043378044919) box17503_2_gram141 box17503_2_gram142
private theorem box17503_2_gram140_checked : box17503_2_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram138_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram140_run box17503_2_gram140_left_eq box17503_2_gram140_right_eq box17503_2_gram141_checked box17503_2_gram142_checked

def box17503_2_gram138 : Tree 11 := .split 7 0xa341a0414031438191a451a484a1 8 10 (-156772880508143) box17503_2_gram139 box17503_2_gram140
private theorem box17503_2_gram138_checked : box17503_2_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram132_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram138_run box17503_2_gram138_left_eq box17503_2_gram138_right_eq box17503_2_gram139_checked box17503_2_gram140_checked

def box17503_2_gram132 : Tree 11 := .split 1 0x8031 1 10 (79303983267751) box17503_2_gram133 box17503_2_gram138
private theorem box17503_2_gram132_checked : box17503_2_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram131_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram132_run box17503_2_gram132_left_eq box17503_2_gram132_right_eq box17503_2_gram133_checked box17503_2_gram138_checked

private def box17503_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram131_right.bind (run row17503Orientation.signs 8 0x321021a0a341a0414031438191a884a1a08184318031))).map Grid.toRows)
private def box17503_2_gram143_run0 : Option (Grid 11) := box17503_2_gram143_run0Rows.map Grid.ofRows
private theorem box17503_2_gram143_run0_eq : (box17503_2_gram131_right.bind (run row17503Orientation.signs 8 0x321021a0a341a0414031438191a884a1a08184318031)) = box17503_2_gram143_run0 := by decide +kernel

private def box17503_2_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram143_run0.bind (run row17503Orientation.signs 3 0x321021a0a341))).map Grid.toRows)
private def box17503_2_gram143_run8 : Option (Grid 11) := box17503_2_gram143_run8Rows.map Grid.ofRows
private theorem box17503_2_gram143_run8_eq : (box17503_2_gram143_run0.bind (run row17503Orientation.signs 3 0x321021a0a341)) = box17503_2_gram143_run8 := by decide +kernel

private theorem box17503_2_gram143_run : box17503_2_gram131_right.bind (run row17503Orientation.signs 11 0x321021a0a341a0414031438191a884a1a08184318031) = box17503_2_gram143_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321021a0a341a0414031438191a884a1a08184318031 box17503_2_gram143_run0_eq (box17503_2_gram143_run8_eq)

private def box17503_2_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram143_run8 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram143_left : Option (Grid 11) := box17503_2_gram143_leftRows.map Grid.ofRows
private theorem box17503_2_gram143_left_eq : splitChild? row17503Orientation.signs box17503_2_gram143_run8 0 0 1 10 (79303983267751) false = box17503_2_gram143_left := by decide +kernel

private def box17503_2_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram143_run8 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram143_right : Option (Grid 11) := box17503_2_gram143_rightRows.map Grid.ofRows
private theorem box17503_2_gram143_right_eq : splitChild? row17503Orientation.signs box17503_2_gram143_run8 0 0 1 10 (79303983267751) true = box17503_2_gram143_right := by decide +kernel

private def box17503_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram143_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121a097a1a941a041))).map Grid.toRows)
private def box17503_2_gram144_run0 : Option (Grid 11) := box17503_2_gram144_run0Rows.map Grid.ofRows
private theorem box17503_2_gram144_run0_eq : (box17503_2_gram143_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1823121a097a1a941a041)) = box17503_2_gram144_run0 := by decide +kernel

private def box17503_2_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram144_run0.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_2_gram144_run8 : Option (Grid 11) := box17503_2_gram144_run8Rows.map Grid.ofRows
private theorem box17503_2_gram144_run8_eq : (box17503_2_gram144_run0.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_2_gram144_run8 := by decide +kernel

private theorem box17503_2_gram144_run : box17503_2_gram143_left.bind (run row17503Orientation.signs 9 0x21a77296a28592a1823121a097a1a941a041) = box17503_2_gram144_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a1823121a097a1a941a041 box17503_2_gram144_run0_eq (box17503_2_gram144_run8_eq)

def box17503_2_gram144 : Tree 11 := .close 9 0x21a77296a28592a1823121a097a1a941a041
private theorem box17503_2_gram144_checked : box17503_2_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram143_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram144_run (by decide +kernel)

private def box17503_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram143_right.bind (run row17503Orientation.signs 8 0x832132802130321021a932a8927682a5a28597a172a1a271a941823121a0a310a21091a8729691a471a4748397a187a184a192a1a081a941))).map Grid.toRows)
private def box17503_2_gram145_run0 : Option (Grid 11) := box17503_2_gram145_run0Rows.map Grid.ofRows
private theorem box17503_2_gram145_run0_eq : (box17503_2_gram143_right.bind (run row17503Orientation.signs 8 0x832132802130321021a932a8927682a5a28597a172a1a271a941823121a0a310a21091a8729691a471a4748397a187a184a192a1a081a941)) = box17503_2_gram145_run0 := by decide +kernel

private def box17503_2_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram145_run0.bind (run row17503Orientation.signs 8 0x832132802130321021a932a8927682a5a28597a172a1a271a941823121a0a310a21091a8729691a4))).map Grid.toRows)
private def box17503_2_gram145_run8 : Option (Grid 11) := box17503_2_gram145_run8Rows.map Grid.ofRows
private theorem box17503_2_gram145_run8_eq : (box17503_2_gram145_run0.bind (run row17503Orientation.signs 8 0x832132802130321021a932a8927682a5a28597a172a1a271a941823121a0a310a21091a8729691a4)) = box17503_2_gram145_run8 := by decide +kernel

private def box17503_2_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram145_run8.bind (run row17503Orientation.signs 8 0x832132802130321021a932a8927682a5a28597a172a1a271))).map Grid.toRows)
private def box17503_2_gram145_run16 : Option (Grid 11) := box17503_2_gram145_run16Rows.map Grid.ofRows
private theorem box17503_2_gram145_run16_eq : (box17503_2_gram145_run8.bind (run row17503Orientation.signs 8 0x832132802130321021a932a8927682a5a28597a172a1a271)) = box17503_2_gram145_run16 := by decide +kernel

private def box17503_2_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram145_run16.bind (run row17503Orientation.signs 4 0x8321328021303210))).map Grid.toRows)
private def box17503_2_gram145_run24 : Option (Grid 11) := box17503_2_gram145_run24Rows.map Grid.ofRows
private theorem box17503_2_gram145_run24_eq : (box17503_2_gram145_run16.bind (run row17503Orientation.signs 4 0x8321328021303210)) = box17503_2_gram145_run24 := by decide +kernel

private theorem box17503_2_gram145_run : box17503_2_gram143_right.bind (run row17503Orientation.signs 28 0x832132802130321021a932a8927682a5a28597a172a1a271a941823121a0a310a21091a8729691a471a4748397a187a184a192a1a081a941) = box17503_2_gram145_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x832132802130321021a932a8927682a5a28597a172a1a271a941823121a0a310a21091a8729691a471a4748397a187a184a192a1a081a941 box17503_2_gram145_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x832132802130321021a932a8927682a5a28597a172a1a271a941823121a0a310a21091a8729691a4 box17503_2_gram145_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x832132802130321021a932a8927682a5a28597a172a1a271 box17503_2_gram145_run16_eq (box17503_2_gram145_run24_eq)))

def box17503_2_gram145 : Tree 11 := .close 28 0x832132802130321021a932a8927682a5a28597a172a1a271a941823121a0a310a21091a8729691a471a4748397a187a184a192a1a081a941
private theorem box17503_2_gram145_checked : box17503_2_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram143_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram145_run (by decide +kernel)

def box17503_2_gram143 : Tree 11 := .split 11 0x321021a0a341a0414031438191a884a1a08184318031 1 10 (79303983267751) box17503_2_gram144 box17503_2_gram145
private theorem box17503_2_gram143_checked : box17503_2_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram131_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram143_run box17503_2_gram143_left_eq box17503_2_gram143_right_eq box17503_2_gram144_checked box17503_2_gram145_checked

def box17503_2_gram131 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram132 box17503_2_gram143
private theorem box17503_2_gram131_checked : box17503_2_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram127_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram131_run box17503_2_gram131_left_eq box17503_2_gram131_right_eq box17503_2_gram132_checked box17503_2_gram143_checked

def box17503_2_gram127 : Tree 11 := .split 0 0x0 8 10 (-169684363381541) box17503_2_gram128 box17503_2_gram131
private theorem box17503_2_gram127_checked : box17503_2_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram109_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram127_run box17503_2_gram127_left_eq box17503_2_gram127_right_eq box17503_2_gram128_checked box17503_2_gram131_checked

def box17503_2_gram109 : Tree 11 := .split 1 0x8431 1 10 (66392500394353) box17503_2_gram110 box17503_2_gram127
theorem box17503_2_gram109_checked : box17503_2_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram75_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram109_run box17503_2_gram109_left_eq box17503_2_gram109_right_eq box17503_2_gram110_checked box17503_2_gram127_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
