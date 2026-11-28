module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box03.Bounds

/-! # Gram checks for row 30498 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram11_right.bind (run row30498Orientation.signs 18 0xa27676a250a2a082a27676a265a7a27676a270a6a27676a2a082876242a7a27676a2a062))).map Grid.toRows)
private def box30498_3_gram45_run0 : Option (Grid 12) := box30498_3_gram45_run0Rows.map Grid.ofRows
private theorem box30498_3_gram45_run0_eq : (box30498_3_gram11_right.bind (run row30498Orientation.signs 18 0xa27676a250a2a082a27676a265a7a27676a270a6a27676a2a082876242a7a27676a2a062)) = box30498_3_gram45_run0 := by decide +kernel

private theorem box30498_3_gram45_run : box30498_3_gram11_right.bind (run row30498Orientation.signs 18 0xa27676a250a2a082a27676a265a7a27676a270a6a27676a2a082876242a7a27676a2a062) = box30498_3_gram45_run0 :=
  box30498_3_gram45_run0_eq

private def box30498_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram45_run0 0 0 5 10 (59063745565420) false).map Grid.toRows)
private def box30498_3_gram45_left : Option (Grid 12) := box30498_3_gram45_leftRows.map Grid.ofRows
private theorem box30498_3_gram45_left_eq : splitChild? row30498Orientation.signs box30498_3_gram45_run0 0 0 5 10 (59063745565420) false = box30498_3_gram45_left := by decide +kernel

private def box30498_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram45_run0 0 0 5 10 (59063745565420) true).map Grid.toRows)
private def box30498_3_gram45_right : Option (Grid 12) := box30498_3_gram45_rightRows.map Grid.ofRows
private theorem box30498_3_gram45_right_eq : splitChild? row30498Orientation.signs box30498_3_gram45_run0 0 0 5 10 (59063745565420) true = box30498_3_gram45_right := by decide +kernel

private def box30498_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram45_left.bind (run row30498Orientation.signs 32 0xb794b75475a254a2b7424251a541b497549774a5b475a15475625471b761712095b7b7a6b76565a270a2a082ba62b7627562a152615254a12150a276b26576a265a250a2a15265a02150))).map Grid.toRows)
private def box30498_3_gram46_run0 : Option (Grid 12) := box30498_3_gram46_run0Rows.map Grid.ofRows
private theorem box30498_3_gram46_run0_eq : (box30498_3_gram45_left.bind (run row30498Orientation.signs 32 0xb794b75475a254a2b7424251a541b497549774a5b475a15475625471b761712095b7b7a6b76565a270a2a082ba62b7627562a152615254a12150a276b26576a265a250a2a15265a02150)) = box30498_3_gram46_run0 := by decide +kernel

private def box30498_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram46_run0.bind (run row30498Orientation.signs 5 0xb794b75475a254a2b742))).map Grid.toRows)
private def box30498_3_gram46_run32 : Option (Grid 12) := box30498_3_gram46_run32Rows.map Grid.ofRows
private theorem box30498_3_gram46_run32_eq : (box30498_3_gram46_run0.bind (run row30498Orientation.signs 5 0xb794b75475a254a2b742)) = box30498_3_gram46_run32 := by decide +kernel

private theorem box30498_3_gram46_run : box30498_3_gram45_left.bind (run row30498Orientation.signs 37 0xb794b75475a254a2b7424251a541b497549774a5b475a15475625471b761712095b7b7a6b76565a270a2a082ba62b7627562a152615254a12150a276b26576a265a250a2a15265a02150) = box30498_3_gram46_run32 :=
  run_from_eq row30498Orientation.signs 32 5 0xb794b75475a254a2b7424251a541b497549774a5b475a15475625471b761712095b7b7a6b76565a270a2a082ba62b7627562a152615254a12150a276b26576a265a250a2a15265a02150 box30498_3_gram46_run0_eq (box30498_3_gram46_run32_eq)

def box30498_3_gram46 : Tree 12 := .close 37 0xb794b75475a254a2b7424251a541b497549774a5b475a15475625471b761712095b7b7a6b76565a270a2a082ba62b7627562a152615254a12150a276b26576a265a250a2a15265a02150
private theorem box30498_3_gram46_checked : box30498_3_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram46_run (by decide +kernel)

private def box30498_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram45_right.bind (run row30498Orientation.signs 32 0x2150a1207120b7a6a276807387a276a250a2a0826072ba627562506221505497a276b26576a265a270a250a2a27676a2a27676a2a27676a2a27676a2a27676a2))).map Grid.toRows)
private def box30498_3_gram47_run0 : Option (Grid 12) := box30498_3_gram47_run0Rows.map Grid.ofRows
private theorem box30498_3_gram47_run0_eq : (box30498_3_gram45_right.bind (run row30498Orientation.signs 32 0x2150a1207120b7a6a276807387a276a250a2a0826072ba627562506221505497a276b26576a265a270a250a2a27676a2a27676a2a27676a2a27676a2a27676a2)) = box30498_3_gram47_run0 := by decide +kernel

private theorem box30498_3_gram47_run : box30498_3_gram45_right.bind (run row30498Orientation.signs 32 0x2150a1207120b7a6a276807387a276a250a2a0826072ba627562506221505497a276b26576a265a270a250a2a27676a2a27676a2a27676a2a27676a2a27676a2) = box30498_3_gram47_run0 :=
  box30498_3_gram47_run0_eq

private def box30498_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram47_run0 0 0 5 10 (80181485769809) false).map Grid.toRows)
private def box30498_3_gram47_left : Option (Grid 12) := box30498_3_gram47_leftRows.map Grid.ofRows
private theorem box30498_3_gram47_left_eq : splitChild? row30498Orientation.signs box30498_3_gram47_run0 0 0 5 10 (80181485769809) false = box30498_3_gram47_left := by decide +kernel

private def box30498_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_3_gram47_run0 0 0 5 10 (80181485769809) true).map Grid.toRows)
private def box30498_3_gram47_right : Option (Grid 12) := box30498_3_gram47_rightRows.map Grid.ofRows
private theorem box30498_3_gram47_right_eq : splitChild? row30498Orientation.signs box30498_3_gram47_run0 0 0 5 10 (80181485769809) true = box30498_3_gram47_right := by decide +kernel

private def box30498_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram47_left.bind (run row30498Orientation.signs 17 0xb1a4a154b4a2ba62ba52a15254a14251a541215054b7b497b765b26565a250a2a152))).map Grid.toRows)
private def box30498_3_gram48_run0 : Option (Grid 12) := box30498_3_gram48_run0Rows.map Grid.ofRows
private theorem box30498_3_gram48_run0_eq : (box30498_3_gram47_left.bind (run row30498Orientation.signs 17 0xb1a4a154b4a2ba62ba52a15254a14251a541215054b7b497b765b26565a250a2a152)) = box30498_3_gram48_run0 := by decide +kernel

private theorem box30498_3_gram48_run : box30498_3_gram47_left.bind (run row30498Orientation.signs 17 0xb1a4a154b4a2ba62ba52a15254a14251a541215054b7b497b765b26565a250a2a152) = box30498_3_gram48_run0 :=
  box30498_3_gram48_run0_eq

def box30498_3_gram48 : Tree 12 := .close 17 0xb1a4a154b4a2ba62ba52a15254a14251a541215054b7b497b765b26565a250a2a152
private theorem box30498_3_gram48_checked : box30498_3_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box30498_3_gram48_run (by decide +kernel)

private def box30498_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_3_gram47_right.bind (run row30498Orientation.signs 28 0xa540541040ba50a8549750b6a0b4b0a4807387a2b0a270a2a082ba62b052b471405195b754b7b49782a540a54075b765b26575a265a250a2))).map Grid.toRows)
private def box30498_3_gram49_run0 : Option (Grid 12) := box30498_3_gram49_run0Rows.map Grid.ofRows
private theorem box30498_3_gram49_run0_eq : (box30498_3_gram47_right.bind (run row30498Orientation.signs 28 0xa540541040ba50a8549750b6a0b4b0a4807387a2b0a270a2a082ba62b052b471405195b754b7b49782a540a54075b765b26575a265a250a2)) = box30498_3_gram49_run0 := by decide +kernel

private theorem box30498_3_gram49_run : box30498_3_gram47_right.bind (run row30498Orientation.signs 28 0xa540541040ba50a8549750b6a0b4b0a4807387a2b0a270a2a082ba62b052b471405195b754b7b49782a540a54075b765b26575a265a250a2) = box30498_3_gram49_run0 :=
  box30498_3_gram49_run0_eq

def box30498_3_gram49 : Tree 12 := .close 28 0xa540541040ba50a8549750b6a0b4b0a4807387a2b0a270a2a082ba62b052b471405195b754b7b49782a540a54075b765b26575a265a250a2
private theorem box30498_3_gram49_checked : box30498_3_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box30498_3_gram49_run (by decide +kernel)

def box30498_3_gram47 : Tree 12 := .split 32 0x2150a1207120b7a6a276807387a276a250a2a0826072ba627562506221505497a276b26576a265a270a250a2a27676a2a27676a2a27676a2a27676a2a27676a2 5 10 (80181485769809) box30498_3_gram48 box30498_3_gram49
private theorem box30498_3_gram47_checked : box30498_3_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram45_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram47_run box30498_3_gram47_left_eq box30498_3_gram47_right_eq box30498_3_gram48_checked box30498_3_gram49_checked

def box30498_3_gram45 : Tree 12 := .split 18 0xa27676a250a2a082a27676a265a7a27676a270a6a27676a2a082876242a7a27676a2a062 5 10 (59063745565420) box30498_3_gram46 box30498_3_gram47
theorem box30498_3_gram45_checked : box30498_3_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box30498_3_gram45_run box30498_3_gram45_left_eq box30498_3_gram45_right_eq box30498_3_gram46_checked box30498_3_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
