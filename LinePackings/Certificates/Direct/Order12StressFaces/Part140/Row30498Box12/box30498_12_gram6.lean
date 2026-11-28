module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram5_left.bind (run row30498Orientation.signs 5 0x65a076a250a2a082a072))).map Grid.toRows)
private def box30498_12_gram6_run0 : Option (Grid 12) := box30498_12_gram6_run0Rows.map Grid.ofRows
private theorem box30498_12_gram6_run0_eq : (box30498_12_gram5_left.bind (run row30498Orientation.signs 5 0x65a076a250a2a082a072)) = box30498_12_gram6_run0 := by decide +kernel

private theorem box30498_12_gram6_run : box30498_12_gram5_left.bind (run row30498Orientation.signs 5 0x65a076a250a2a082a072) = box30498_12_gram6_run0 :=
  box30498_12_gram6_run0_eq

private def box30498_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram6_run0 0 0 5 10 (44341538886162) false).map Grid.toRows)
private def box30498_12_gram6_left : Option (Grid 12) := box30498_12_gram6_leftRows.map Grid.ofRows
private theorem box30498_12_gram6_left_eq : splitChild? row30498Orientation.signs box30498_12_gram6_run0 0 0 5 10 (44341538886162) false = box30498_12_gram6_left := by decide +kernel

private def box30498_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram6_run0 0 0 5 10 (44341538886162) true).map Grid.toRows)
private def box30498_12_gram6_right : Option (Grid 12) := box30498_12_gram6_rightRows.map Grid.ofRows
private theorem box30498_12_gram6_right_eq : splitChild? row30498Orientation.signs box30498_12_gram6_run0 0 0 5 10 (44341538886162) true = box30498_12_gram6_right := by decide +kernel

private def box30498_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram6_left.bind (run row30498Orientation.signs 14 0x547174a5547174a55471712070a2b76275626152215050a8b2a565a2))).map Grid.toRows)
private def box30498_12_gram7_run0 : Option (Grid 12) := box30498_12_gram7_run0Rows.map Grid.ofRows
private theorem box30498_12_gram7_run0_eq : (box30498_12_gram6_left.bind (run row30498Orientation.signs 14 0x547174a5547174a55471712070a2b76275626152215050a8b2a565a2)) = box30498_12_gram7_run0 := by decide +kernel

private theorem box30498_12_gram7_run : box30498_12_gram6_left.bind (run row30498Orientation.signs 14 0x547174a5547174a55471712070a2b76275626152215050a8b2a565a2) = box30498_12_gram7_run0 :=
  box30498_12_gram7_run0_eq

private def box30498_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram7_run0 0 0 2 10 (-104065979444149) false).map Grid.toRows)
private def box30498_12_gram7_left : Option (Grid 12) := box30498_12_gram7_leftRows.map Grid.ofRows
private theorem box30498_12_gram7_left_eq : splitChild? row30498Orientation.signs box30498_12_gram7_run0 0 0 2 10 (-104065979444149) false = box30498_12_gram7_left := by decide +kernel

private def box30498_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram7_run0 0 0 2 10 (-104065979444149) true).map Grid.toRows)
private def box30498_12_gram7_right : Option (Grid 12) := box30498_12_gram7_rightRows.map Grid.ofRows
private theorem box30498_12_gram7_right_eq : splitChild? row30498Orientation.signs box30498_12_gram7_run0 0 0 2 10 (-104065979444149) true = box30498_12_gram7_right := by decide +kernel

private def box30498_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram7_left.bind (run row30498Orientation.signs 18 0x97b5b7a59574b75475625471712095b7b49774a5b475b76576a275a265a270a2a08282a0))).map Grid.toRows)
private def box30498_12_gram8_run0 : Option (Grid 12) := box30498_12_gram8_run0Rows.map Grid.ofRows
private theorem box30498_12_gram8_run0_eq : (box30498_12_gram7_left.bind (run row30498Orientation.signs 18 0x97b5b7a59574b75475625471712095b7b49774a5b475b76576a275a265a270a2a08282a0)) = box30498_12_gram8_run0 := by decide +kernel

private theorem box30498_12_gram8_run : box30498_12_gram7_left.bind (run row30498Orientation.signs 18 0x97b5b7a59574b75475625471712095b7b49774a5b475b76576a275a265a270a2a08282a0) = box30498_12_gram8_run0 :=
  box30498_12_gram8_run0_eq

def box30498_12_gram8 : Tree 12 := .close 18 0x97b5b7a59574b75475625471712095b7b49774a5b475b76576a275a265a270a2a08282a0
private theorem box30498_12_gram8_checked : box30498_12_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram8_run (by decide +kernel)

private def box30498_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram7_right.bind (run row30498Orientation.signs 27 0xa27676b5b795b79495745471b761712095b774a5b475b175b76570a2a082756261525471b76182a02150712050a876a265a270a2a072))).map Grid.toRows)
private def box30498_12_gram9_run0 : Option (Grid 12) := box30498_12_gram9_run0Rows.map Grid.ofRows
private theorem box30498_12_gram9_run0_eq : (box30498_12_gram7_right.bind (run row30498Orientation.signs 27 0xa27676b5b795b79495745471b761712095b774a5b475b175b76570a2a082756261525471b76182a02150712050a876a265a270a2a072)) = box30498_12_gram9_run0 := by decide +kernel

private theorem box30498_12_gram9_run : box30498_12_gram7_right.bind (run row30498Orientation.signs 27 0xa27676b5b795b79495745471b761712095b774a5b475b175b76570a2a082756261525471b76182a02150712050a876a265a270a2a072) = box30498_12_gram9_run0 :=
  box30498_12_gram9_run0_eq

def box30498_12_gram9 : Tree 12 := .close 27 0xa27676b5b795b79495745471b761712095b774a5b475b175b76570a2a082756261525471b76182a02150712050a876a265a270a2a072
private theorem box30498_12_gram9_checked : box30498_12_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram9_run (by decide +kernel)

def box30498_12_gram7 : Tree 12 := .split 14 0x547174a5547174a55471712070a2b76275626152215050a8b2a565a2 2 10 (-104065979444149) box30498_12_gram8 box30498_12_gram9
private theorem box30498_12_gram7_checked : box30498_12_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram7_run box30498_12_gram7_left_eq box30498_12_gram7_right_eq box30498_12_gram8_checked box30498_12_gram9_checked

private def box30498_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram6_right.bind (run row30498Orientation.signs 20 0x547174a5547174a5a382547132a0a38232a0712070a2a382a08282a07562215050a8b7a565a250a2))).map Grid.toRows)
private def box30498_12_gram10_run0 : Option (Grid 12) := box30498_12_gram10_run0Rows.map Grid.ofRows
private theorem box30498_12_gram10_run0_eq : (box30498_12_gram6_right.bind (run row30498Orientation.signs 20 0x547174a5547174a5a382547132a0a38232a0712070a2a382a08282a07562215050a8b7a565a250a2)) = box30498_12_gram10_run0 := by decide +kernel

private theorem box30498_12_gram10_run : box30498_12_gram6_right.bind (run row30498Orientation.signs 20 0x547174a5547174a5a382547132a0a38232a0712070a2a382a08282a07562215050a8b7a565a250a2) = box30498_12_gram10_run0 :=
  box30498_12_gram10_run0_eq

private def box30498_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram10_run0 0 0 2 10 (-104065979444149) false).map Grid.toRows)
private def box30498_12_gram10_left : Option (Grid 12) := box30498_12_gram10_leftRows.map Grid.ofRows
private theorem box30498_12_gram10_left_eq : splitChild? row30498Orientation.signs box30498_12_gram10_run0 0 0 2 10 (-104065979444149) false = box30498_12_gram10_left := by decide +kernel

private def box30498_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram10_run0 0 0 2 10 (-104065979444149) true).map Grid.toRows)
private def box30498_12_gram10_right : Option (Grid 12) := box30498_12_gram10_rightRows.map Grid.ofRows
private theorem box30498_12_gram10_right_eq : splitChild? row30498Orientation.signs box30498_12_gram10_run0 0 0 2 10 (-104065979444149) true = box30498_12_gram10_right := by decide +kernel

private def box30498_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram10_left.bind (run row30498Orientation.signs 11 0x732032a7a382703232a032a7a382a082a07282a032a0))).map Grid.toRows)
private def box30498_12_gram11_run0 : Option (Grid 12) := box30498_12_gram11_run0Rows.map Grid.ofRows
private theorem box30498_12_gram11_run0_eq : (box30498_12_gram10_left.bind (run row30498Orientation.signs 11 0x732032a7a382703232a032a7a382a082a07282a032a0)) = box30498_12_gram11_run0 := by decide +kernel

private theorem box30498_12_gram11_run : box30498_12_gram10_left.bind (run row30498Orientation.signs 11 0x732032a7a382703232a032a7a382a082a07282a032a0) = box30498_12_gram11_run0 :=
  box30498_12_gram11_run0_eq

def box30498_12_gram11 : Tree 12 := .close 11 0x732032a7a382703232a032a7a382a082a07282a032a0
private theorem box30498_12_gram11_checked : box30498_12_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram11_run (by decide +kernel)

private def box30498_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram10_right.bind (run row30498Orientation.signs 32 0x72a676b5b7959574547195b774a571a5b795b794a19495745471549774a5a975b4759175b7945471712095b774a5b475b76570a2a082b7627562547182a02150712050a874a5b26576a265a270a250a2a072))).map Grid.toRows)
private def box30498_12_gram12_run0 : Option (Grid 12) := box30498_12_gram12_run0Rows.map Grid.ofRows
private theorem box30498_12_gram12_run0_eq : (box30498_12_gram10_right.bind (run row30498Orientation.signs 32 0x72a676b5b7959574547195b774a571a5b795b794a19495745471549774a5a975b4759175b7945471712095b774a5b475b76570a2a082b7627562547182a02150712050a874a5b26576a265a270a250a2a072)) = box30498_12_gram12_run0 := by decide +kernel

private def box30498_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram12_run0.bind (run row30498Orientation.signs 9 0x72a676b5b7959574547195b774a571a5b795))).map Grid.toRows)
private def box30498_12_gram12_run32 : Option (Grid 12) := box30498_12_gram12_run32Rows.map Grid.ofRows
private theorem box30498_12_gram12_run32_eq : (box30498_12_gram12_run0.bind (run row30498Orientation.signs 9 0x72a676b5b7959574547195b774a571a5b795)) = box30498_12_gram12_run32 := by decide +kernel

private theorem box30498_12_gram12_run : box30498_12_gram10_right.bind (run row30498Orientation.signs 41 0x72a676b5b7959574547195b774a571a5b795b794a19495745471549774a5a975b4759175b7945471712095b774a5b475b76570a2a082b7627562547182a02150712050a874a5b26576a265a270a250a2a072) = box30498_12_gram12_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x72a676b5b7959574547195b774a571a5b795b794a19495745471549774a5a975b4759175b7945471712095b774a5b475b76570a2a082b7627562547182a02150712050a874a5b26576a265a270a250a2a072 box30498_12_gram12_run0_eq (box30498_12_gram12_run32_eq)

def box30498_12_gram12 : Tree 12 := .close 41 0x72a676b5b7959574547195b774a571a5b795b794a19495745471549774a5a975b4759175b7945471712095b774a5b475b76570a2a082b7627562547182a02150712050a874a5b26576a265a270a250a2a072
private theorem box30498_12_gram12_checked : box30498_12_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram12_run (by decide +kernel)

def box30498_12_gram10 : Tree 12 := .split 20 0x547174a5547174a5a382547132a0a38232a0712070a2a382a08282a07562215050a8b7a565a250a2 2 10 (-104065979444149) box30498_12_gram11 box30498_12_gram12
private theorem box30498_12_gram10_checked : box30498_12_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram10_run box30498_12_gram10_left_eq box30498_12_gram10_right_eq box30498_12_gram11_checked box30498_12_gram12_checked

def box30498_12_gram6 : Tree 12 := .split 5 0x65a076a250a2a082a072 5 10 (44341538886162) box30498_12_gram7 box30498_12_gram10
theorem box30498_12_gram6_checked : box30498_12_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram6_run box30498_12_gram6_left_eq box30498_12_gram6_right_eq box30498_12_gram7_checked box30498_12_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
