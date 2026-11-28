module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Box00.Bounds

/-! # Gram checks for row 30251 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30251_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram0_left.bind (run row30251Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30251_0_gram1_run0 : Option (Grid 12) := box30251_0_gram1_run0Rows.map Grid.ofRows
private theorem box30251_0_gram1_run0_eq : (box30251_0_gram0_left.bind (run row30251Orientation.signs 2 0xa0512150)) = box30251_0_gram1_run0 := by decide +kernel

private theorem box30251_0_gram1_run : box30251_0_gram0_left.bind (run row30251Orientation.signs 2 0xa0512150) = box30251_0_gram1_run0 :=
  box30251_0_gram1_run0_eq

private def box30251_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram1_run0 0 0 3 5 (-108883598559678) false).map Grid.toRows)
private def box30251_0_gram1_left : Option (Grid 12) := box30251_0_gram1_leftRows.map Grid.ofRows
private theorem box30251_0_gram1_left_eq : splitChild? row30251Orientation.signs box30251_0_gram1_run0 0 0 3 5 (-108883598559678) false = box30251_0_gram1_left := by decide +kernel

private def box30251_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram1_run0 0 0 3 5 (-108883598559678) true).map Grid.toRows)
private def box30251_0_gram1_right : Option (Grid 12) := box30251_0_gram1_rightRows.map Grid.ofRows
private theorem box30251_0_gram1_right_eq : splitChild? row30251Orientation.signs box30251_0_gram1_run0 0 0 3 5 (-108883598559678) true = box30251_0_gram1_right := by decide +kernel

private theorem box30251_0_gram2_run : box30251_0_gram1_left.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram1_left :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram1_left

private def box30251_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram1_left 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box30251_0_gram2_left : Option (Grid 12) := box30251_0_gram2_leftRows.map Grid.ofRows
private theorem box30251_0_gram2_left_eq : splitChild? row30251Orientation.signs box30251_0_gram1_left 0 0 3 10 (-108883598559678) false = box30251_0_gram2_left := by decide +kernel

private def box30251_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram1_left 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box30251_0_gram2_right : Option (Grid 12) := box30251_0_gram2_rightRows.map Grid.ofRows
private theorem box30251_0_gram2_right_eq : splitChild? row30251Orientation.signs box30251_0_gram1_left 0 0 3 10 (-108883598559678) true = box30251_0_gram2_right := by decide +kernel

private theorem box30251_0_gram3_run : box30251_0_gram2_left.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram2_left :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram2_left

private def box30251_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram2_left 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box30251_0_gram3_left : Option (Grid 12) := box30251_0_gram3_leftRows.map Grid.ofRows
private theorem box30251_0_gram3_left_eq : splitChild? row30251Orientation.signs box30251_0_gram2_left 0 0 0 5 (61246738316794) false = box30251_0_gram3_left := by decide +kernel

private def box30251_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram2_left 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box30251_0_gram3_right : Option (Grid 12) := box30251_0_gram3_rightRows.map Grid.ofRows
private theorem box30251_0_gram3_right_eq : splitChild? row30251Orientation.signs box30251_0_gram2_left 0 0 0 5 (61246738316794) true = box30251_0_gram3_right := by decide +kernel

private def box30251_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram3_left.bind (run row30251Orientation.signs 32 0xa38787a5a38575838753a86187615361a651a150a18687a571a5a6737163a0627681a861a6516120a18671a5a67371638753a852a652603276815361a0515021325031502150753071306520612071a58265603250213250315021507530a186a673a852a65250217650215065306120603250213250215050212150))).map Grid.toRows)
private def box30251_0_gram4_run0 : Option (Grid 12) := box30251_0_gram4_run0Rows.map Grid.ofRows
private theorem box30251_0_gram4_run0_eq : (box30251_0_gram3_left.bind (run row30251Orientation.signs 32 0xa38787a5a38575838753a86187615361a651a150a18687a571a5a6737163a0627681a861a6516120a18671a5a67371638753a852a652603276815361a0515021325031502150753071306520612071a58265603250213250315021507530a186a673a852a65250217650215065306120603250213250215050212150)) = box30251_0_gram4_run0 := by decide +kernel

private def box30251_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram4_run0.bind (run row30251Orientation.signs 30 0xa38787a5a38575838753a86187615361a651a150a18687a571a5a6737163a0627681a861a6516120a18671a5a67371638753a852a652603276815361))).map Grid.toRows)
private def box30251_0_gram4_run32 : Option (Grid 12) := box30251_0_gram4_run32Rows.map Grid.ofRows
private theorem box30251_0_gram4_run32_eq : (box30251_0_gram4_run0.bind (run row30251Orientation.signs 30 0xa38787a5a38575838753a86187615361a651a150a18687a571a5a6737163a0627681a861a6516120a18671a5a67371638753a852a652603276815361)) = box30251_0_gram4_run32 := by decide +kernel

private theorem box30251_0_gram4_run : box30251_0_gram3_left.bind (run row30251Orientation.signs 62 0xa38787a5a38575838753a86187615361a651a150a18687a571a5a6737163a0627681a861a6516120a18671a5a67371638753a852a652603276815361a0515021325031502150753071306520612071a58265603250213250315021507530a186a673a852a65250217650215065306120603250213250215050212150) = box30251_0_gram4_run32 :=
  run_from_eq row30251Orientation.signs 32 30 0xa38787a5a38575838753a86187615361a651a150a18687a571a5a6737163a0627681a861a6516120a18671a5a67371638753a852a652603276815361a0515021325031502150753071306520612071a58265603250213250315021507530a186a673a852a65250217650215065306120603250213250215050212150 box30251_0_gram4_run0_eq (box30251_0_gram4_run32_eq)

def box30251_0_gram4 : Tree 12 := .close 62 0xa38787a5a38575838753a86187615361a651a150a18687a571a5a6737163a0627681a861a6516120a18671a5a67371638753a852a652603276815361a0515021325031502150753071306520612071a58265603250213250315021507530a186a673a852a65250217650215065306120603250213250215050212150
private theorem box30251_0_gram4_checked : box30251_0_gram4.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram4_run (by decide +kernel)

private def box30251_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram3_right.bind (run row30251Orientation.signs 13 0x6120615360535361612061536053536171306120605331507530))).map Grid.toRows)
private def box30251_0_gram5_run0 : Option (Grid 12) := box30251_0_gram5_run0Rows.map Grid.ofRows
private theorem box30251_0_gram5_run0_eq : (box30251_0_gram3_right.bind (run row30251Orientation.signs 13 0x6120615360535361612061536053536171306120605331507530)) = box30251_0_gram5_run0 := by decide +kernel

private theorem box30251_0_gram5_run : box30251_0_gram3_right.bind (run row30251Orientation.signs 13 0x6120615360535361612061536053536171306120605331507530) = box30251_0_gram5_run0 :=
  box30251_0_gram5_run0_eq

private def box30251_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram5_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box30251_0_gram5_left : Option (Grid 12) := box30251_0_gram5_leftRows.map Grid.ofRows
private theorem box30251_0_gram5_left_eq : splitChild? row30251Orientation.signs box30251_0_gram5_run0 0 0 3 10 (-156520458802562) false = box30251_0_gram5_left := by decide +kernel

private def box30251_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram5_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box30251_0_gram5_right : Option (Grid 12) := box30251_0_gram5_rightRows.map Grid.ofRows
private theorem box30251_0_gram5_right_eq : splitChild? row30251Orientation.signs box30251_0_gram5_run0 0 0 3 10 (-156520458802562) true = box30251_0_gram5_right := by decide +kernel

private def box30251_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram5_left.bind (run row30251Orientation.signs 2 0x513053a7))).map Grid.toRows)
private def box30251_0_gram6_run0 : Option (Grid 12) := box30251_0_gram6_run0Rows.map Grid.ofRows
private theorem box30251_0_gram6_run0_eq : (box30251_0_gram5_left.bind (run row30251Orientation.signs 2 0x513053a7)) = box30251_0_gram6_run0 := by decide +kernel

private theorem box30251_0_gram6_run : box30251_0_gram5_left.bind (run row30251Orientation.signs 2 0x513053a7) = box30251_0_gram6_run0 :=
  box30251_0_gram6_run0_eq

def box30251_0_gram6 : Tree 12 := .close 2 0x513053a7
private theorem box30251_0_gram6_checked : box30251_0_gram6.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram6_run (by decide +kernel)

private def box30251_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram5_right.bind (run row30251Orientation.signs 24 0xa682a86286a1a681a861a6516120a18682a58265a673a85361536053a652768153616531315053a771a587a375a3a853))).map Grid.toRows)
private def box30251_0_gram7_run0 : Option (Grid 12) := box30251_0_gram7_run0Rows.map Grid.ofRows
private theorem box30251_0_gram7_run0_eq : (box30251_0_gram5_right.bind (run row30251Orientation.signs 24 0xa682a86286a1a681a861a6516120a18682a58265a673a85361536053a652768153616531315053a771a587a375a3a853)) = box30251_0_gram7_run0 := by decide +kernel

private theorem box30251_0_gram7_run : box30251_0_gram5_right.bind (run row30251Orientation.signs 24 0xa682a86286a1a681a861a6516120a18682a58265a673a85361536053a652768153616531315053a771a587a375a3a853) = box30251_0_gram7_run0 :=
  box30251_0_gram7_run0_eq

def box30251_0_gram7 : Tree 12 := .close 24 0xa682a86286a1a681a861a6516120a18682a58265a673a85361536053a652768153616531315053a771a587a375a3a853
private theorem box30251_0_gram7_checked : box30251_0_gram7.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram7_run (by decide +kernel)

def box30251_0_gram5 : Tree 12 := .split 13 0x6120615360535361612061536053536171306120605331507530 3 10 (-156520458802562) box30251_0_gram6 box30251_0_gram7
private theorem box30251_0_gram5_checked : box30251_0_gram5.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram5_run box30251_0_gram5_left_eq box30251_0_gram5_right_eq box30251_0_gram6_checked box30251_0_gram7_checked

def box30251_0_gram3 : Tree 12 := .split 0 0x0 0 5 (61246738316794) box30251_0_gram4 box30251_0_gram5
private theorem box30251_0_gram3_checked : box30251_0_gram3.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram3_run box30251_0_gram3_left_eq box30251_0_gram3_right_eq box30251_0_gram4_checked box30251_0_gram5_checked

private def box30251_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram2_right.bind (run row30251Orientation.signs 18 0xa6516531a1863165a8536153a652536165313165536165316120615353a2603232a5a673))).map Grid.toRows)
private def box30251_0_gram8_run0 : Option (Grid 12) := box30251_0_gram8_run0Rows.map Grid.ofRows
private theorem box30251_0_gram8_run0_eq : (box30251_0_gram2_right.bind (run row30251Orientation.signs 18 0xa6516531a1863165a8536153a652536165313165536165316120615353a2603232a5a673)) = box30251_0_gram8_run0 := by decide +kernel

private theorem box30251_0_gram8_run : box30251_0_gram2_right.bind (run row30251Orientation.signs 18 0xa6516531a1863165a8536153a652536165313165536165316120615353a2603232a5a673) = box30251_0_gram8_run0 :=
  box30251_0_gram8_run0_eq

private def box30251_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram8_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box30251_0_gram8_left : Option (Grid 12) := box30251_0_gram8_leftRows.map Grid.ofRows
private theorem box30251_0_gram8_left_eq : splitChild? row30251Orientation.signs box30251_0_gram8_run0 0 0 0 5 (61246738316794) false = box30251_0_gram8_left := by decide +kernel

private def box30251_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram8_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box30251_0_gram8_right : Option (Grid 12) := box30251_0_gram8_rightRows.map Grid.ofRows
private theorem box30251_0_gram8_right_eq : splitChild? row30251Orientation.signs box30251_0_gram8_run0 0 0 0 5 (61246738316794) true = box30251_0_gram8_right := by decide +kernel

private def box30251_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram8_left.bind (run row30251Orientation.signs 8 0x70a5a083753080a58065a05250212150))).map Grid.toRows)
private def box30251_0_gram9_run0 : Option (Grid 12) := box30251_0_gram9_run0Rows.map Grid.ofRows
private theorem box30251_0_gram9_run0_eq : (box30251_0_gram8_left.bind (run row30251Orientation.signs 8 0x70a5a083753080a58065a05250212150)) = box30251_0_gram9_run0 := by decide +kernel

private theorem box30251_0_gram9_run : box30251_0_gram8_left.bind (run row30251Orientation.signs 8 0x70a5a083753080a58065a05250212150) = box30251_0_gram9_run0 :=
  box30251_0_gram9_run0_eq

def box30251_0_gram9 : Tree 12 := .close 8 0x70a5a083753080a58065a05250212150
private theorem box30251_0_gram9_checked : box30251_0_gram9.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram9_run (by decide +kernel)

private def box30251_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram8_right.bind (run row30251Orientation.signs 16 0x60a3a6737681a05171a0a350a150a12050a771a570a5a063a053a681a0517530))).map Grid.toRows)
private def box30251_0_gram10_run0 : Option (Grid 12) := box30251_0_gram10_run0Rows.map Grid.ofRows
private theorem box30251_0_gram10_run0_eq : (box30251_0_gram8_right.bind (run row30251Orientation.signs 16 0x60a3a6737681a05171a0a350a150a12050a771a570a5a063a053a681a0517530)) = box30251_0_gram10_run0 := by decide +kernel

private theorem box30251_0_gram10_run : box30251_0_gram8_right.bind (run row30251Orientation.signs 16 0x60a3a6737681a05171a0a350a150a12050a771a570a5a063a053a681a0517530) = box30251_0_gram10_run0 :=
  box30251_0_gram10_run0_eq

def box30251_0_gram10 : Tree 12 := .close 16 0x60a3a6737681a05171a0a350a150a12050a771a570a5a063a053a681a0517530
private theorem box30251_0_gram10_checked : box30251_0_gram10.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram10_run (by decide +kernel)

def box30251_0_gram8 : Tree 12 := .split 18 0xa6516531a1863165a8536153a652536165313165536165316120615353a2603232a5a673 0 5 (61246738316794) box30251_0_gram9 box30251_0_gram10
private theorem box30251_0_gram8_checked : box30251_0_gram8.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram8_run box30251_0_gram8_left_eq box30251_0_gram8_right_eq box30251_0_gram9_checked box30251_0_gram10_checked

def box30251_0_gram2 : Tree 12 := .split 0 0x0 3 10 (-108883598559678) box30251_0_gram3 box30251_0_gram8
private theorem box30251_0_gram2_checked : box30251_0_gram2.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram2_run box30251_0_gram2_left_eq box30251_0_gram2_right_eq box30251_0_gram3_checked box30251_0_gram8_checked

private theorem box30251_0_gram11_run : box30251_0_gram1_right.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram1_right :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram1_right

private def box30251_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram1_right 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box30251_0_gram11_left : Option (Grid 12) := box30251_0_gram11_leftRows.map Grid.ofRows
private theorem box30251_0_gram11_left_eq : splitChild? row30251Orientation.signs box30251_0_gram1_right 0 0 3 10 (-108883598559678) false = box30251_0_gram11_left := by decide +kernel

private def box30251_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram1_right 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box30251_0_gram11_right : Option (Grid 12) := box30251_0_gram11_rightRows.map Grid.ofRows
private theorem box30251_0_gram11_right_eq : splitChild? row30251Orientation.signs box30251_0_gram1_right 0 0 3 10 (-108883598559678) true = box30251_0_gram11_right := by decide +kernel

private theorem box30251_0_gram12_run : box30251_0_gram11_left.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram11_left :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram11_left

private def box30251_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram11_left 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box30251_0_gram12_left : Option (Grid 12) := box30251_0_gram12_leftRows.map Grid.ofRows
private theorem box30251_0_gram12_left_eq : splitChild? row30251Orientation.signs box30251_0_gram11_left 0 0 0 5 (61246738316794) false = box30251_0_gram12_left := by decide +kernel

private def box30251_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram11_left 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box30251_0_gram12_right : Option (Grid 12) := box30251_0_gram12_rightRows.map Grid.ofRows
private theorem box30251_0_gram12_right_eq : splitChild? row30251Orientation.signs box30251_0_gram11_left 0 0 0 5 (61246738316794) true = box30251_0_gram12_right := by decide +kernel

private theorem box30251_0_gram13_run : box30251_0_gram12_left.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram12_left :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram12_left

private def box30251_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram12_left 0 0 3 5 (-61246738316794) false).map Grid.toRows)
private def box30251_0_gram13_left : Option (Grid 12) := box30251_0_gram13_leftRows.map Grid.ofRows
private theorem box30251_0_gram13_left_eq : splitChild? row30251Orientation.signs box30251_0_gram12_left 0 0 3 5 (-61246738316794) false = box30251_0_gram13_left := by decide +kernel

private def box30251_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram12_left 0 0 3 5 (-61246738316794) true).map Grid.toRows)
private def box30251_0_gram13_right : Option (Grid 12) := box30251_0_gram13_rightRows.map Grid.ofRows
private theorem box30251_0_gram13_right_eq : splitChild? row30251Orientation.signs box30251_0_gram12_left 0 0 3 5 (-61246738316794) true = box30251_0_gram13_right := by decide +kernel

private def box30251_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram13_left.bind (run row30251Orientation.signs 12 0x60323210a052802150213180215080215021215050212150))).map Grid.toRows)
private def box30251_0_gram14_run0 : Option (Grid 12) := box30251_0_gram14_run0Rows.map Grid.ofRows
private theorem box30251_0_gram14_run0_eq : (box30251_0_gram13_left.bind (run row30251Orientation.signs 12 0x60323210a052802150213180215080215021215050212150)) = box30251_0_gram14_run0 := by decide +kernel

private theorem box30251_0_gram14_run : box30251_0_gram13_left.bind (run row30251Orientation.signs 12 0x60323210a052802150213180215080215021215050212150) = box30251_0_gram14_run0 :=
  box30251_0_gram14_run0_eq

private def box30251_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram14_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box30251_0_gram14_left : Option (Grid 12) := box30251_0_gram14_leftRows.map Grid.ofRows
private theorem box30251_0_gram14_left_eq : splitChild? row30251Orientation.signs box30251_0_gram14_run0 0 0 3 10 (-156520458802562) false = box30251_0_gram14_left := by decide +kernel

private def box30251_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram14_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box30251_0_gram14_right : Option (Grid 12) := box30251_0_gram14_rightRows.map Grid.ofRows
private theorem box30251_0_gram14_right_eq : splitChild? row30251Orientation.signs box30251_0_gram14_run0 0 0 3 10 (-156520458802562) true = box30251_0_gram14_right := by decide +kernel

private def box30251_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram14_left.bind (run row30251Orientation.signs 8 0xa186a67376506120807387a375a3a853))).map Grid.toRows)
private def box30251_0_gram15_run0 : Option (Grid 12) := box30251_0_gram15_run0Rows.map Grid.ofRows
private theorem box30251_0_gram15_run0_eq : (box30251_0_gram14_left.bind (run row30251Orientation.signs 8 0xa186a67376506120807387a375a3a853)) = box30251_0_gram15_run0 := by decide +kernel

private theorem box30251_0_gram15_run : box30251_0_gram14_left.bind (run row30251Orientation.signs 8 0xa186a67376506120807387a375a3a853) = box30251_0_gram15_run0 :=
  box30251_0_gram15_run0_eq

private def box30251_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram15_run0 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box30251_0_gram15_left : Option (Grid 12) := box30251_0_gram15_leftRows.map Grid.ofRows
private theorem box30251_0_gram15_left_eq : splitChild? row30251Orientation.signs box30251_0_gram15_run0 0 0 3 5 (-85065168438236) false = box30251_0_gram15_left := by decide +kernel

private def box30251_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram15_run0 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box30251_0_gram15_right : Option (Grid 12) := box30251_0_gram15_rightRows.map Grid.ofRows
private theorem box30251_0_gram15_right_eq : splitChild? row30251Orientation.signs box30251_0_gram15_run0 0 0 3 5 (-85065168438236) true = box30251_0_gram15_right := by decide +kernel

private def box30251_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram15_left.bind (run row30251Orientation.signs 23 0x70637053605360a2768175a065a071a0a620a120612071a5a083a673a85387538053a06260327650325075306530))).map Grid.toRows)
private def box30251_0_gram16_run0 : Option (Grid 12) := box30251_0_gram16_run0Rows.map Grid.ofRows
private theorem box30251_0_gram16_run0_eq : (box30251_0_gram15_left.bind (run row30251Orientation.signs 23 0x70637053605360a2768175a065a071a0a620a120612071a5a083a673a85387538053a06260327650325075306530)) = box30251_0_gram16_run0 := by decide +kernel

private theorem box30251_0_gram16_run : box30251_0_gram15_left.bind (run row30251Orientation.signs 23 0x70637053605360a2768175a065a071a0a620a120612071a5a083a673a85387538053a06260327650325075306530) = box30251_0_gram16_run0 :=
  box30251_0_gram16_run0_eq

def box30251_0_gram16 : Tree 12 := .close 23 0x70637053605360a2768175a065a071a0a620a120612071a5a083a673a85387538053a06260327650325075306530
private theorem box30251_0_gram16_checked : box30251_0_gram16.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram16_run (by decide +kernel)

private def box30251_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram15_right.bind (run row30251Orientation.signs 20 0x602161306087618531656573875360a261526052768175a071a0813071a575a3a083657387538053))).map Grid.toRows)
private def box30251_0_gram17_run0 : Option (Grid 12) := box30251_0_gram17_run0Rows.map Grid.ofRows
private theorem box30251_0_gram17_run0_eq : (box30251_0_gram15_right.bind (run row30251Orientation.signs 20 0x602161306087618531656573875360a261526052768175a071a0813071a575a3a083657387538053)) = box30251_0_gram17_run0 := by decide +kernel

private theorem box30251_0_gram17_run : box30251_0_gram15_right.bind (run row30251Orientation.signs 20 0x602161306087618531656573875360a261526052768175a071a0813071a575a3a083657387538053) = box30251_0_gram17_run0 :=
  box30251_0_gram17_run0_eq

def box30251_0_gram17 : Tree 12 := .close 20 0x602161306087618531656573875360a261526052768175a071a0813071a575a3a083657387538053
private theorem box30251_0_gram17_checked : box30251_0_gram17.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram17_run (by decide +kernel)

def box30251_0_gram15 : Tree 12 := .split 8 0xa186a67376506120807387a375a3a853 3 5 (-85065168438236) box30251_0_gram16 box30251_0_gram17
private theorem box30251_0_gram15_checked : box30251_0_gram15.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram15_run box30251_0_gram15_left_eq box30251_0_gram15_right_eq box30251_0_gram16_checked box30251_0_gram17_checked

private def box30251_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram14_right.bind (run row30251Orientation.signs 28 0x503253a032a03270a350725072a5a08380738753a062603275a0a8703210a08380738753a06275a03180a083a67380738753765075a3a853))).map Grid.toRows)
private def box30251_0_gram18_run0 : Option (Grid 12) := box30251_0_gram18_run0Rows.map Grid.ofRows
private theorem box30251_0_gram18_run0_eq : (box30251_0_gram14_right.bind (run row30251Orientation.signs 28 0x503253a032a03270a350725072a5a08380738753a062603275a0a8703210a08380738753a06275a03180a083a67380738753765075a3a853)) = box30251_0_gram18_run0 := by decide +kernel

private theorem box30251_0_gram18_run : box30251_0_gram14_right.bind (run row30251Orientation.signs 28 0x503253a032a03270a350725072a5a08380738753a062603275a0a8703210a08380738753a06275a03180a083a67380738753765075a3a853) = box30251_0_gram18_run0 :=
  box30251_0_gram18_run0_eq

def box30251_0_gram18 : Tree 12 := .close 28 0x503253a032a03270a350725072a5a08380738753a062603275a0a8703210a08380738753a06275a03180a083a67380738753765075a3a853
private theorem box30251_0_gram18_checked : box30251_0_gram18.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram18_run (by decide +kernel)

def box30251_0_gram14 : Tree 12 := .split 12 0x60323210a052802150213180215080215021215050212150 3 10 (-156520458802562) box30251_0_gram15 box30251_0_gram18
private theorem box30251_0_gram14_checked : box30251_0_gram14.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram14_run box30251_0_gram14_left_eq box30251_0_gram14_right_eq box30251_0_gram15_checked box30251_0_gram18_checked

private def box30251_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram13_right.bind (run row30251Orientation.signs 14 0x60325021215032108021502121505021215050212150a05250212150))).map Grid.toRows)
private def box30251_0_gram19_run0 : Option (Grid 12) := box30251_0_gram19_run0Rows.map Grid.ofRows
private theorem box30251_0_gram19_run0_eq : (box30251_0_gram13_right.bind (run row30251Orientation.signs 14 0x60325021215032108021502121505021215050212150a05250212150)) = box30251_0_gram19_run0 := by decide +kernel

private theorem box30251_0_gram19_run : box30251_0_gram13_right.bind (run row30251Orientation.signs 14 0x60325021215032108021502121505021215050212150a05250212150) = box30251_0_gram19_run0 :=
  box30251_0_gram19_run0_eq

private def box30251_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram19_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box30251_0_gram19_left : Option (Grid 12) := box30251_0_gram19_leftRows.map Grid.ofRows
private theorem box30251_0_gram19_left_eq : splitChild? row30251Orientation.signs box30251_0_gram19_run0 0 0 3 10 (-156520458802562) false = box30251_0_gram19_left := by decide +kernel

private def box30251_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram19_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box30251_0_gram19_right : Option (Grid 12) := box30251_0_gram19_rightRows.map Grid.ofRows
private theorem box30251_0_gram19_right_eq : splitChild? row30251Orientation.signs box30251_0_gram19_run0 0 0 3 10 (-156520458802562) true = box30251_0_gram19_right := by decide +kernel

private def box30251_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram19_left.bind (run row30251Orientation.signs 10 0x5310315053a775a031807583a083807387a3a853))).map Grid.toRows)
private def box30251_0_gram20_run0 : Option (Grid 12) := box30251_0_gram20_run0Rows.map Grid.ofRows
private theorem box30251_0_gram20_run0_eq : (box30251_0_gram19_left.bind (run row30251Orientation.signs 10 0x5310315053a775a031807583a083807387a3a853)) = box30251_0_gram20_run0 := by decide +kernel

private theorem box30251_0_gram20_run : box30251_0_gram19_left.bind (run row30251Orientation.signs 10 0x5310315053a775a031807583a083807387a3a853) = box30251_0_gram20_run0 :=
  box30251_0_gram20_run0_eq

def box30251_0_gram20 : Tree 12 := .close 10 0x5310315053a775a031807583a083807387a3a853
private theorem box30251_0_gram20_checked : box30251_0_gram20.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram20_run (by decide +kernel)

private def box30251_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram19_right.bind (run row30251Orientation.signs 18 0xa053a06260323260a350a083806360a2a06280626052a67365737650a68575a3a083a853))).map Grid.toRows)
private def box30251_0_gram21_run0 : Option (Grid 12) := box30251_0_gram21_run0Rows.map Grid.ofRows
private theorem box30251_0_gram21_run0_eq : (box30251_0_gram19_right.bind (run row30251Orientation.signs 18 0xa053a06260323260a350a083806360a2a06280626052a67365737650a68575a3a083a853)) = box30251_0_gram21_run0 := by decide +kernel

private theorem box30251_0_gram21_run : box30251_0_gram19_right.bind (run row30251Orientation.signs 18 0xa053a06260323260a350a083806360a2a06280626052a67365737650a68575a3a083a853) = box30251_0_gram21_run0 :=
  box30251_0_gram21_run0_eq

def box30251_0_gram21 : Tree 12 := .close 18 0xa053a06260323260a350a083806360a2a06280626052a67365737650a68575a3a083a853
private theorem box30251_0_gram21_checked : box30251_0_gram21.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram21_run (by decide +kernel)

def box30251_0_gram19 : Tree 12 := .split 14 0x60325021215032108021502121505021215050212150a05250212150 3 10 (-156520458802562) box30251_0_gram20 box30251_0_gram21
private theorem box30251_0_gram19_checked : box30251_0_gram19.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram19_run box30251_0_gram19_left_eq box30251_0_gram19_right_eq box30251_0_gram20_checked box30251_0_gram21_checked

def box30251_0_gram13 : Tree 12 := .split 0 0x0 3 5 (-61246738316794) box30251_0_gram14 box30251_0_gram19
private theorem box30251_0_gram13_checked : box30251_0_gram13.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram13_run box30251_0_gram13_left_eq box30251_0_gram13_right_eq box30251_0_gram14_checked box30251_0_gram19_checked

private theorem box30251_0_gram22_run : box30251_0_gram12_right.bind (run row30251Orientation.signs 0 0x0) = box30251_0_gram12_right :=
  run_from_zero row30251Orientation.signs 0 box30251_0_gram12_right

private def box30251_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram12_right 0 0 3 5 (-61246738316794) false).map Grid.toRows)
private def box30251_0_gram22_left : Option (Grid 12) := box30251_0_gram22_leftRows.map Grid.ofRows
private theorem box30251_0_gram22_left_eq : splitChild? row30251Orientation.signs box30251_0_gram12_right 0 0 3 5 (-61246738316794) false = box30251_0_gram22_left := by decide +kernel

private def box30251_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram12_right 0 0 3 5 (-61246738316794) true).map Grid.toRows)
private def box30251_0_gram22_right : Option (Grid 12) := box30251_0_gram22_rightRows.map Grid.ofRows
private theorem box30251_0_gram22_right_eq : splitChild? row30251Orientation.signs box30251_0_gram12_right 0 0 3 5 (-61246738316794) true = box30251_0_gram22_right := by decide +kernel

private def box30251_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram22_left.bind (run row30251Orientation.signs 1 0x8053))).map Grid.toRows)
private def box30251_0_gram23_run0 : Option (Grid 12) := box30251_0_gram23_run0Rows.map Grid.ofRows
private theorem box30251_0_gram23_run0_eq : (box30251_0_gram22_left.bind (run row30251Orientation.signs 1 0x8053)) = box30251_0_gram23_run0 := by decide +kernel

private theorem box30251_0_gram23_run : box30251_0_gram22_left.bind (run row30251Orientation.signs 1 0x8053) = box30251_0_gram23_run0 :=
  box30251_0_gram23_run0_eq

private def box30251_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram23_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box30251_0_gram23_left : Option (Grid 12) := box30251_0_gram23_leftRows.map Grid.ofRows
private theorem box30251_0_gram23_left_eq : splitChild? row30251Orientation.signs box30251_0_gram23_run0 0 0 3 10 (-156520458802562) false = box30251_0_gram23_left := by decide +kernel

private def box30251_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram23_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box30251_0_gram23_right : Option (Grid 12) := box30251_0_gram23_rightRows.map Grid.ofRows
private theorem box30251_0_gram23_right_eq : splitChild? row30251Orientation.signs box30251_0_gram23_run0 0 0 3 10 (-156520458802562) true = box30251_0_gram23_right := by decide +kernel

private def box30251_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram23_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853))).map Grid.toRows)
private def box30251_0_gram24_run0 : Option (Grid 12) := box30251_0_gram24_run0Rows.map Grid.ofRows
private theorem box30251_0_gram24_run0_eq : (box30251_0_gram23_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853)) = box30251_0_gram24_run0 := by decide +kernel

private theorem box30251_0_gram24_run : box30251_0_gram23_left.bind (run row30251Orientation.signs 6 0x71303180807387a375a3a853) = box30251_0_gram24_run0 :=
  box30251_0_gram24_run0_eq

private def box30251_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram24_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box30251_0_gram24_left : Option (Grid 12) := box30251_0_gram24_leftRows.map Grid.ofRows
private theorem box30251_0_gram24_left_eq : splitChild? row30251Orientation.signs box30251_0_gram24_run0 0 0 0 5 (85065168438236) false = box30251_0_gram24_left := by decide +kernel

private def box30251_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram24_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box30251_0_gram24_right : Option (Grid 12) := box30251_0_gram24_rightRows.map Grid.ofRows
private theorem box30251_0_gram24_right_eq : splitChild? row30251Orientation.signs box30251_0_gram24_run0 0 0 0 5 (85065168438236) true = box30251_0_gram24_right := by decide +kernel

private def box30251_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram24_left.bind (run row30251Orientation.signs 6 0xa67376506120603232102150))).map Grid.toRows)
private def box30251_0_gram25_run0 : Option (Grid 12) := box30251_0_gram25_run0Rows.map Grid.ofRows
private theorem box30251_0_gram25_run0_eq : (box30251_0_gram24_left.bind (run row30251Orientation.signs 6 0xa67376506120603232102150)) = box30251_0_gram25_run0 := by decide +kernel

private theorem box30251_0_gram25_run : box30251_0_gram24_left.bind (run row30251Orientation.signs 6 0xa67376506120603232102150) = box30251_0_gram25_run0 :=
  box30251_0_gram25_run0_eq

private def box30251_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram25_run0 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box30251_0_gram25_left : Option (Grid 12) := box30251_0_gram25_leftRows.map Grid.ofRows
private theorem box30251_0_gram25_left_eq : splitChild? row30251Orientation.signs box30251_0_gram25_run0 0 0 3 5 (-85065168438236) false = box30251_0_gram25_left := by decide +kernel

private def box30251_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram25_run0 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box30251_0_gram25_right : Option (Grid 12) := box30251_0_gram25_rightRows.map Grid.ofRows
private theorem box30251_0_gram25_right_eq : splitChild? row30251Orientation.signs box30251_0_gram25_run0 0 0 3 5 (-85065168438236) true = box30251_0_gram25_right := by decide +kernel

private def box30251_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram25_left.bind (run row30251Orientation.signs 23 0x5073706360536052768171a0a18671a5a083a6736573807387537681a0516120a18671a575a3a853875360537530))).map Grid.toRows)
private def box30251_0_gram26_run0 : Option (Grid 12) := box30251_0_gram26_run0Rows.map Grid.ofRows
private theorem box30251_0_gram26_run0_eq : (box30251_0_gram25_left.bind (run row30251Orientation.signs 23 0x5073706360536052768171a0a18671a5a083a6736573807387537681a0516120a18671a575a3a853875360537530)) = box30251_0_gram26_run0 := by decide +kernel

private theorem box30251_0_gram26_run : box30251_0_gram25_left.bind (run row30251Orientation.signs 23 0x5073706360536052768171a0a18671a5a083a6736573807387537681a0516120a18671a575a3a853875360537530) = box30251_0_gram26_run0 :=
  box30251_0_gram26_run0_eq

def box30251_0_gram26 : Tree 12 := .close 23 0x5073706360536052768171a0a18671a5a083a6736573807387537681a0516120a18671a575a3a853875360537530
private theorem box30251_0_gram26_checked : box30251_0_gram26.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram26_run (by decide +kernel)

private def box30251_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram25_right.bind (run row30251Orientation.signs 25 0x817671a5716387536153615275607650653071303165657360536152605276816573875376816120a18671a575a387536053))).map Grid.toRows)
private def box30251_0_gram27_run0 : Option (Grid 12) := box30251_0_gram27_run0Rows.map Grid.ofRows
private theorem box30251_0_gram27_run0_eq : (box30251_0_gram25_right.bind (run row30251Orientation.signs 25 0x817671a5716387536153615275607650653071303165657360536152605276816573875376816120a18671a575a387536053)) = box30251_0_gram27_run0 := by decide +kernel

private theorem box30251_0_gram27_run : box30251_0_gram25_right.bind (run row30251Orientation.signs 25 0x817671a5716387536153615275607650653071303165657360536152605276816573875376816120a18671a575a387536053) = box30251_0_gram27_run0 :=
  box30251_0_gram27_run0_eq

def box30251_0_gram27 : Tree 12 := .close 25 0x817671a5716387536153615275607650653071303165657360536152605276816573875376816120a18671a575a387536053
private theorem box30251_0_gram27_checked : box30251_0_gram27.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram27_run (by decide +kernel)

def box30251_0_gram25 : Tree 12 := .split 6 0xa67376506120603232102150 3 5 (-85065168438236) box30251_0_gram26 box30251_0_gram27
private theorem box30251_0_gram25_checked : box30251_0_gram25.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram25_run box30251_0_gram25_left_eq box30251_0_gram25_right_eq box30251_0_gram26_checked box30251_0_gram27_checked

private def box30251_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram24_right.bind (run row30251Orientation.signs 27 0x817686a571a561a57681a861a65171a0756065206120a18661536053a06261526052a051a186a67365737681612071a5605321507530))).map Grid.toRows)
private def box30251_0_gram28_run0 : Option (Grid 12) := box30251_0_gram28_run0Rows.map Grid.ofRows
private theorem box30251_0_gram28_run0_eq : (box30251_0_gram24_right.bind (run row30251Orientation.signs 27 0x817686a571a561a57681a861a65171a0756065206120a18661536053a06261526052a051a186a67365737681612071a5605321507530)) = box30251_0_gram28_run0 := by decide +kernel

private theorem box30251_0_gram28_run : box30251_0_gram24_right.bind (run row30251Orientation.signs 27 0x817686a571a561a57681a861a65171a0756065206120a18661536053a06261526052a051a186a67365737681612071a5605321507530) = box30251_0_gram28_run0 :=
  box30251_0_gram28_run0_eq

def box30251_0_gram28 : Tree 12 := .close 27 0x817686a571a561a57681a861a65171a0756065206120a18661536053a06261526052a051a186a67365737681612071a5605321507530
private theorem box30251_0_gram28_checked : box30251_0_gram28.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram28_run (by decide +kernel)

def box30251_0_gram24 : Tree 12 := .split 6 0x71303180807387a375a3a853 0 5 (85065168438236) box30251_0_gram25 box30251_0_gram28
private theorem box30251_0_gram24_checked : box30251_0_gram24.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram23_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram24_run box30251_0_gram24_left_eq box30251_0_gram24_right_eq box30251_0_gram25_checked box30251_0_gram28_checked

private def box30251_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram23_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853))).map Grid.toRows)
private def box30251_0_gram29_run0 : Option (Grid 12) := box30251_0_gram29_run0Rows.map Grid.ofRows
private theorem box30251_0_gram29_run0_eq : (box30251_0_gram23_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853)) = box30251_0_gram29_run0 := by decide +kernel

private theorem box30251_0_gram29_run : box30251_0_gram23_right.bind (run row30251Orientation.signs 8 0xa67371307683a0838073875375a3a853) = box30251_0_gram29_run0 :=
  box30251_0_gram29_run0_eq

private def box30251_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram29_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box30251_0_gram29_left : Option (Grid 12) := box30251_0_gram29_leftRows.map Grid.ofRows
private theorem box30251_0_gram29_left_eq : splitChild? row30251Orientation.signs box30251_0_gram29_run0 0 0 0 5 (85065168438236) false = box30251_0_gram29_left := by decide +kernel

private def box30251_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram29_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box30251_0_gram29_right : Option (Grid 12) := box30251_0_gram29_rightRows.map Grid.ofRows
private theorem box30251_0_gram29_right_eq : splitChild? row30251Orientation.signs box30251_0_gram29_run0 0 0 0 5 (85065168438236) true = box30251_0_gram29_right := by decide +kernel

private def box30251_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram29_left.bind (run row30251Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30251_0_gram30_run0 : Option (Grid 12) := box30251_0_gram30_run0Rows.map Grid.ofRows
private theorem box30251_0_gram30_run0_eq : (box30251_0_gram29_left.bind (run row30251Orientation.signs 1 0xa052)) = box30251_0_gram30_run0 := by decide +kernel

private theorem box30251_0_gram30_run : box30251_0_gram29_left.bind (run row30251Orientation.signs 1 0xa052) = box30251_0_gram30_run0 :=
  box30251_0_gram30_run0_eq

private def box30251_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram30_run0 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box30251_0_gram30_left : Option (Grid 12) := box30251_0_gram30_leftRows.map Grid.ofRows
private theorem box30251_0_gram30_left_eq : splitChild? row30251Orientation.signs box30251_0_gram30_run0 0 0 3 5 (-85065168438236) false = box30251_0_gram30_left := by decide +kernel

private def box30251_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram30_run0 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box30251_0_gram30_right : Option (Grid 12) := box30251_0_gram30_rightRows.map Grid.ofRows
private theorem box30251_0_gram30_right_eq : splitChild? row30251Orientation.signs box30251_0_gram30_run0 0 0 3 5 (-85065168438236) true = box30251_0_gram30_right := by decide +kernel

private def box30251_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram30_left.bind (run row30251Orientation.signs 9 0xa062608780a57683a0838073a85387537530))).map Grid.toRows)
private def box30251_0_gram31_run0 : Option (Grid 12) := box30251_0_gram31_run0Rows.map Grid.ofRows
private theorem box30251_0_gram31_run0_eq : (box30251_0_gram30_left.bind (run row30251Orientation.signs 9 0xa062608780a57683a0838073a85387537530)) = box30251_0_gram31_run0 := by decide +kernel

private theorem box30251_0_gram31_run : box30251_0_gram30_left.bind (run row30251Orientation.signs 9 0xa062608780a57683a0838073a85387537530) = box30251_0_gram31_run0 :=
  box30251_0_gram31_run0_eq

def box30251_0_gram31 : Tree 12 := .close 9 0xa062608780a57683a0838073a85387537530
private theorem box30251_0_gram31_checked : box30251_0_gram31.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram31_run (by decide +kernel)

private def box30251_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram30_right.bind (run row30251Orientation.signs 18 0xa620608780a5a083a67387538053a062a05175a07650a12075a3a0838073a85387536053))).map Grid.toRows)
private def box30251_0_gram32_run0 : Option (Grid 12) := box30251_0_gram32_run0Rows.map Grid.ofRows
private theorem box30251_0_gram32_run0_eq : (box30251_0_gram30_right.bind (run row30251Orientation.signs 18 0xa620608780a5a083a67387538053a062a05175a07650a12075a3a0838073a85387536053)) = box30251_0_gram32_run0 := by decide +kernel

private theorem box30251_0_gram32_run : box30251_0_gram30_right.bind (run row30251Orientation.signs 18 0xa620608780a5a083a67387538053a062a05175a07650a12075a3a0838073a85387536053) = box30251_0_gram32_run0 :=
  box30251_0_gram32_run0_eq

def box30251_0_gram32 : Tree 12 := .close 18 0xa620608780a5a083a67387538053a062a05175a07650a12075a3a0838073a85387536053
private theorem box30251_0_gram32_checked : box30251_0_gram32.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram32_run (by decide +kernel)

def box30251_0_gram30 : Tree 12 := .split 1 0xa052 3 5 (-85065168438236) box30251_0_gram31 box30251_0_gram32
private theorem box30251_0_gram30_checked : box30251_0_gram30.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram30_run box30251_0_gram30_left_eq box30251_0_gram30_right_eq box30251_0_gram31_checked box30251_0_gram32_checked

private def box30251_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram29_right.bind (run row30251Orientation.signs 18 0xa083806360a2a0626052a870a85080a5a6736573a0627681a051612071a56053a1822150))).map Grid.toRows)
private def box30251_0_gram33_run0 : Option (Grid 12) := box30251_0_gram33_run0Rows.map Grid.ofRows
private theorem box30251_0_gram33_run0_eq : (box30251_0_gram29_right.bind (run row30251Orientation.signs 18 0xa083806360a2a0626052a870a85080a5a6736573a0627681a051612071a56053a1822150)) = box30251_0_gram33_run0 := by decide +kernel

private theorem box30251_0_gram33_run : box30251_0_gram29_right.bind (run row30251Orientation.signs 18 0xa083806360a2a0626052a870a85080a5a6736573a0627681a051612071a56053a1822150) = box30251_0_gram33_run0 :=
  box30251_0_gram33_run0_eq

def box30251_0_gram33 : Tree 12 := .close 18 0xa083806360a2a0626052a870a85080a5a6736573a0627681a051612071a56053a1822150
private theorem box30251_0_gram33_checked : box30251_0_gram33.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram33_run (by decide +kernel)

def box30251_0_gram29 : Tree 12 := .split 8 0xa67371307683a0838073875375a3a853 0 5 (85065168438236) box30251_0_gram30 box30251_0_gram33
private theorem box30251_0_gram29_checked : box30251_0_gram29.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram29_run box30251_0_gram29_left_eq box30251_0_gram29_right_eq box30251_0_gram30_checked box30251_0_gram33_checked

def box30251_0_gram23 : Tree 12 := .split 1 0x8053 3 10 (-156520458802562) box30251_0_gram24 box30251_0_gram29
private theorem box30251_0_gram23_checked : box30251_0_gram23.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram23_run box30251_0_gram23_left_eq box30251_0_gram23_right_eq box30251_0_gram24_checked box30251_0_gram29_checked

private def box30251_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram22_right.bind (run row30251Orientation.signs 1 0x6053))).map Grid.toRows)
private def box30251_0_gram34_run0 : Option (Grid 12) := box30251_0_gram34_run0Rows.map Grid.ofRows
private theorem box30251_0_gram34_run0_eq : (box30251_0_gram22_right.bind (run row30251Orientation.signs 1 0x6053)) = box30251_0_gram34_run0 := by decide +kernel

private theorem box30251_0_gram34_run : box30251_0_gram22_right.bind (run row30251Orientation.signs 1 0x6053) = box30251_0_gram34_run0 :=
  box30251_0_gram34_run0_eq

private def box30251_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram34_run0 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box30251_0_gram34_left : Option (Grid 12) := box30251_0_gram34_leftRows.map Grid.ofRows
private theorem box30251_0_gram34_left_eq : splitChild? row30251Orientation.signs box30251_0_gram34_run0 0 0 3 10 (-156520458802562) false = box30251_0_gram34_left := by decide +kernel

private def box30251_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram34_run0 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box30251_0_gram34_right : Option (Grid 12) := box30251_0_gram34_rightRows.map Grid.ofRows
private theorem box30251_0_gram34_right_eq : splitChild? row30251Orientation.signs box30251_0_gram34_run0 0 0 3 10 (-156520458802562) true = box30251_0_gram34_right := by decide +kernel

private def box30251_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram34_left.bind (run row30251Orientation.signs 9 0x71308753805353a776837583807387a3a853))).map Grid.toRows)
private def box30251_0_gram35_run0 : Option (Grid 12) := box30251_0_gram35_run0Rows.map Grid.ofRows
private theorem box30251_0_gram35_run0_eq : (box30251_0_gram34_left.bind (run row30251Orientation.signs 9 0x71308753805353a776837583807387a3a853)) = box30251_0_gram35_run0 := by decide +kernel

private theorem box30251_0_gram35_run : box30251_0_gram34_left.bind (run row30251Orientation.signs 9 0x71308753805353a776837583807387a3a853) = box30251_0_gram35_run0 :=
  box30251_0_gram35_run0_eq

private def box30251_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram35_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box30251_0_gram35_left : Option (Grid 12) := box30251_0_gram35_leftRows.map Grid.ofRows
private theorem box30251_0_gram35_left_eq : splitChild? row30251Orientation.signs box30251_0_gram35_run0 0 0 0 5 (85065168438236) false = box30251_0_gram35_left := by decide +kernel

private def box30251_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram35_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box30251_0_gram35_right : Option (Grid 12) := box30251_0_gram35_rightRows.map Grid.ofRows
private theorem box30251_0_gram35_right_eq : splitChild? row30251Orientation.signs box30251_0_gram35_run0 0 0 0 5 (85065168438236) true = box30251_0_gram35_right := by decide +kernel

private def box30251_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram35_left.bind (run row30251Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30251_0_gram36_run0 : Option (Grid 12) := box30251_0_gram36_run0Rows.map Grid.ofRows
private theorem box30251_0_gram36_run0_eq : (box30251_0_gram35_left.bind (run row30251Orientation.signs 2 0x32102150)) = box30251_0_gram36_run0 := by decide +kernel

private theorem box30251_0_gram36_run : box30251_0_gram35_left.bind (run row30251Orientation.signs 2 0x32102150) = box30251_0_gram36_run0 :=
  box30251_0_gram36_run0_eq

private def box30251_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram36_run0 0 0 3 10 (-180338888924004) false).map Grid.toRows)
private def box30251_0_gram36_left : Option (Grid 12) := box30251_0_gram36_leftRows.map Grid.ofRows
private theorem box30251_0_gram36_left_eq : splitChild? row30251Orientation.signs box30251_0_gram36_run0 0 0 3 10 (-180338888924004) false = box30251_0_gram36_left := by decide +kernel

private def box30251_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram36_run0 0 0 3 10 (-180338888924004) true).map Grid.toRows)
private def box30251_0_gram36_right : Option (Grid 12) := box30251_0_gram36_rightRows.map Grid.ofRows
private theorem box30251_0_gram36_right_eq : splitChild? row30251Orientation.signs box30251_0_gram36_run0 0 0 3 10 (-180338888924004) true = box30251_0_gram36_right := by decide +kernel

private def box30251_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram36_left.bind (run row30251Orientation.signs 32 0x8073876380637063765386a260a2a68265828652768171a0a62053a7608782a6a18671a5826575a3a083a673657380738053a0627681a051612075a853a7608771a5a18487a375a3a673a853))).map Grid.toRows)
private def box30251_0_gram37_run0 : Option (Grid 12) := box30251_0_gram37_run0Rows.map Grid.ofRows
private theorem box30251_0_gram37_run0_eq : (box30251_0_gram36_left.bind (run row30251Orientation.signs 32 0x8073876380637063765386a260a2a68265828652768171a0a62053a7608782a6a18671a5826575a3a083a673657380738053a0627681a051612075a853a7608771a5a18487a375a3a673a853)) = box30251_0_gram37_run0 := by decide +kernel

private def box30251_0_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram37_run0.bind (run row30251Orientation.signs 6 0x8073876380637063765386a2))).map Grid.toRows)
private def box30251_0_gram37_run32 : Option (Grid 12) := box30251_0_gram37_run32Rows.map Grid.ofRows
private theorem box30251_0_gram37_run32_eq : (box30251_0_gram37_run0.bind (run row30251Orientation.signs 6 0x8073876380637063765386a2)) = box30251_0_gram37_run32 := by decide +kernel

private theorem box30251_0_gram37_run : box30251_0_gram36_left.bind (run row30251Orientation.signs 38 0x8073876380637063765386a260a2a68265828652768171a0a62053a7608782a6a18671a5826575a3a083a673657380738053a0627681a051612075a853a7608771a5a18487a375a3a673a853) = box30251_0_gram37_run32 :=
  run_from_eq row30251Orientation.signs 32 6 0x8073876380637063765386a260a2a68265828652768171a0a62053a7608782a6a18671a5826575a3a083a673657380738053a0627681a051612075a853a7608771a5a18487a375a3a673a853 box30251_0_gram37_run0_eq (box30251_0_gram37_run32_eq)

def box30251_0_gram37 : Tree 12 := .close 38 0x8073876380637063765386a260a2a68265828652768171a0a62053a7608782a6a18671a5826575a3a083a673657380738053a0627681a051612075a853a7608771a5a18487a375a3a673a853
private theorem box30251_0_gram37_checked : box30251_0_gram37.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram37_run (by decide +kernel)

private def box30251_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram36_right.bind (run row30251Orientation.signs 17 0x605260325021213032a765737263768132707250612053a7608771a5728587a375a3))).map Grid.toRows)
private def box30251_0_gram38_run0 : Option (Grid 12) := box30251_0_gram38_run0Rows.map Grid.ofRows
private theorem box30251_0_gram38_run0_eq : (box30251_0_gram36_right.bind (run row30251Orientation.signs 17 0x605260325021213032a765737263768132707250612053a7608771a5728587a375a3)) = box30251_0_gram38_run0 := by decide +kernel

private theorem box30251_0_gram38_run : box30251_0_gram36_right.bind (run row30251Orientation.signs 17 0x605260325021213032a765737263768132707250612053a7608771a5728587a375a3) = box30251_0_gram38_run0 :=
  box30251_0_gram38_run0_eq

def box30251_0_gram38 : Tree 12 := .close 17 0x605260325021213032a765737263768132707250612053a7608771a5728587a375a3
private theorem box30251_0_gram38_checked : box30251_0_gram38.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram38_run (by decide +kernel)

def box30251_0_gram36 : Tree 12 := .split 2 0x32102150 3 10 (-180338888924004) box30251_0_gram37 box30251_0_gram38
private theorem box30251_0_gram36_checked : box30251_0_gram36.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram36_run box30251_0_gram36_left_eq box30251_0_gram36_right_eq box30251_0_gram37_checked box30251_0_gram38_checked

private def box30251_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram35_right.bind (run row30251Orientation.signs 9 0xa0517130a186a67331806120608780532150))).map Grid.toRows)
private def box30251_0_gram39_run0 : Option (Grid 12) := box30251_0_gram39_run0Rows.map Grid.ofRows
private theorem box30251_0_gram39_run0_eq : (box30251_0_gram35_right.bind (run row30251Orientation.signs 9 0xa0517130a186a67331806120608780532150)) = box30251_0_gram39_run0 := by decide +kernel

private theorem box30251_0_gram39_run : box30251_0_gram35_right.bind (run row30251Orientation.signs 9 0xa0517130a186a67331806120608780532150) = box30251_0_gram39_run0 :=
  box30251_0_gram39_run0_eq

private def box30251_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram39_run0 0 0 3 10 (-180338888924004) false).map Grid.toRows)
private def box30251_0_gram39_left : Option (Grid 12) := box30251_0_gram39_leftRows.map Grid.ofRows
private theorem box30251_0_gram39_left_eq : splitChild? row30251Orientation.signs box30251_0_gram39_run0 0 0 3 10 (-180338888924004) false = box30251_0_gram39_left := by decide +kernel

private def box30251_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram39_run0 0 0 3 10 (-180338888924004) true).map Grid.toRows)
private def box30251_0_gram39_right : Option (Grid 12) := box30251_0_gram39_rightRows.map Grid.ofRows
private theorem box30251_0_gram39_right_eq : splitChild? row30251Orientation.signs box30251_0_gram39_run0 0 0 3 10 (-180338888924004) true = box30251_0_gram39_right := by decide +kernel

private def box30251_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram39_left.bind (run row30251Orientation.signs 10 0xa37575a3756376816520612053a7608771a587a3))).map Grid.toRows)
private def box30251_0_gram40_run0 : Option (Grid 12) := box30251_0_gram40_run0Rows.map Grid.ofRows
private theorem box30251_0_gram40_run0_eq : (box30251_0_gram39_left.bind (run row30251Orientation.signs 10 0xa37575a3756376816520612053a7608771a587a3)) = box30251_0_gram40_run0 := by decide +kernel

private theorem box30251_0_gram40_run : box30251_0_gram39_left.bind (run row30251Orientation.signs 10 0xa37575a3756376816520612053a7608771a587a3) = box30251_0_gram40_run0 :=
  box30251_0_gram40_run0_eq

def box30251_0_gram40 : Tree 12 := .close 10 0xa37575a3756376816520612053a7608771a587a3
private theorem box30251_0_gram40_checked : box30251_0_gram40.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram40_run (by decide +kernel)

private def box30251_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram39_right.bind (run row30251Orientation.signs 23 0xa086807660a5a083a673657380737063805360a2a0627681a6206520612053a7608771a5a68587a375a3a083a673))).map Grid.toRows)
private def box30251_0_gram41_run0 : Option (Grid 12) := box30251_0_gram41_run0Rows.map Grid.ofRows
private theorem box30251_0_gram41_run0_eq : (box30251_0_gram39_right.bind (run row30251Orientation.signs 23 0xa086807660a5a083a673657380737063805360a2a0627681a6206520612053a7608771a5a68587a375a3a083a673)) = box30251_0_gram41_run0 := by decide +kernel

private theorem box30251_0_gram41_run : box30251_0_gram39_right.bind (run row30251Orientation.signs 23 0xa086807660a5a083a673657380737063805360a2a0627681a6206520612053a7608771a5a68587a375a3a083a673) = box30251_0_gram41_run0 :=
  box30251_0_gram41_run0_eq

def box30251_0_gram41 : Tree 12 := .close 23 0xa086807660a5a083a673657380737063805360a2a0627681a6206520612053a7608771a5a68587a375a3a083a673
private theorem box30251_0_gram41_checked : box30251_0_gram41.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram41_run (by decide +kernel)

def box30251_0_gram39 : Tree 12 := .split 9 0xa0517130a186a67331806120608780532150 3 10 (-180338888924004) box30251_0_gram40 box30251_0_gram41
private theorem box30251_0_gram39_checked : box30251_0_gram39.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram39_run box30251_0_gram39_left_eq box30251_0_gram39_right_eq box30251_0_gram40_checked box30251_0_gram41_checked

def box30251_0_gram35 : Tree 12 := .split 9 0x71308753805353a776837583807387a3a853 0 5 (85065168438236) box30251_0_gram36 box30251_0_gram39
private theorem box30251_0_gram35_checked : box30251_0_gram35.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram35_run box30251_0_gram35_left_eq box30251_0_gram35_right_eq box30251_0_gram36_checked box30251_0_gram39_checked

private def box30251_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram34_right.bind (run row30251Orientation.signs 2 0x75a3a853))).map Grid.toRows)
private def box30251_0_gram42_run0 : Option (Grid 12) := box30251_0_gram42_run0Rows.map Grid.ofRows
private theorem box30251_0_gram42_run0_eq : (box30251_0_gram34_right.bind (run row30251Orientation.signs 2 0x75a3a853)) = box30251_0_gram42_run0 := by decide +kernel

private theorem box30251_0_gram42_run : box30251_0_gram34_right.bind (run row30251Orientation.signs 2 0x75a3a853) = box30251_0_gram42_run0 :=
  box30251_0_gram42_run0_eq

private def box30251_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram42_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box30251_0_gram42_left : Option (Grid 12) := box30251_0_gram42_leftRows.map Grid.ofRows
private theorem box30251_0_gram42_left_eq : splitChild? row30251Orientation.signs box30251_0_gram42_run0 0 0 0 5 (85065168438236) false = box30251_0_gram42_left := by decide +kernel

private def box30251_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram42_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box30251_0_gram42_right : Option (Grid 12) := box30251_0_gram42_rightRows.map Grid.ofRows
private theorem box30251_0_gram42_right_eq : splitChild? row30251Orientation.signs box30251_0_gram42_run0 0 0 0 5 (85065168438236) true = box30251_0_gram42_right := by decide +kernel

private def box30251_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram42_left.bind (run row30251Orientation.signs 17 0x206360a2a685a083a673806380626052a05165737650605260323210657376502150))).map Grid.toRows)
private def box30251_0_gram43_run0 : Option (Grid 12) := box30251_0_gram43_run0Rows.map Grid.ofRows
private theorem box30251_0_gram43_run0_eq : (box30251_0_gram42_left.bind (run row30251Orientation.signs 17 0x206360a2a685a083a673806380626052a05165737650605260323210657376502150)) = box30251_0_gram43_run0 := by decide +kernel

private theorem box30251_0_gram43_run : box30251_0_gram42_left.bind (run row30251Orientation.signs 17 0x206360a2a685a083a673806380626052a05165737650605260323210657376502150) = box30251_0_gram43_run0 :=
  box30251_0_gram43_run0_eq

def box30251_0_gram43 : Tree 12 := .close 17 0x206360a2a685a083a673806380626052a05165737650605260323210657376502150
private theorem box30251_0_gram43_checked : box30251_0_gram43.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram43_run (by decide +kernel)

private def box30251_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram42_right.bind (run row30251Orientation.signs 27 0x3062605265a0a083a6736573806360a2a0517650a120a685a083806360536052a6736573a05176506052657376503210805360532150))).map Grid.toRows)
private def box30251_0_gram44_run0 : Option (Grid 12) := box30251_0_gram44_run0Rows.map Grid.ofRows
private theorem box30251_0_gram44_run0_eq : (box30251_0_gram42_right.bind (run row30251Orientation.signs 27 0x3062605265a0a083a6736573806360a2a0517650a120a685a083806360536052a6736573a05176506052657376503210805360532150)) = box30251_0_gram44_run0 := by decide +kernel

private theorem box30251_0_gram44_run : box30251_0_gram42_right.bind (run row30251Orientation.signs 27 0x3062605265a0a083a6736573806360a2a0517650a120a685a083806360536052a6736573a05176506052657376503210805360532150) = box30251_0_gram44_run0 :=
  box30251_0_gram44_run0_eq

def box30251_0_gram44 : Tree 12 := .close 27 0x3062605265a0a083a6736573806360a2a0517650a120a685a083806360536052a6736573a05176506052657376503210805360532150
private theorem box30251_0_gram44_checked : box30251_0_gram44.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram44_run (by decide +kernel)

def box30251_0_gram42 : Tree 12 := .split 2 0x75a3a853 0 5 (85065168438236) box30251_0_gram43 box30251_0_gram44
private theorem box30251_0_gram42_checked : box30251_0_gram42.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram42_run box30251_0_gram42_left_eq box30251_0_gram42_right_eq box30251_0_gram43_checked box30251_0_gram44_checked

def box30251_0_gram34 : Tree 12 := .split 1 0x6053 3 10 (-156520458802562) box30251_0_gram35 box30251_0_gram42
private theorem box30251_0_gram34_checked : box30251_0_gram34.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram34_run box30251_0_gram34_left_eq box30251_0_gram34_right_eq box30251_0_gram35_checked box30251_0_gram42_checked

def box30251_0_gram22 : Tree 12 := .split 0 0x0 3 5 (-61246738316794) box30251_0_gram23 box30251_0_gram34
private theorem box30251_0_gram22_checked : box30251_0_gram22.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram22_run box30251_0_gram22_left_eq box30251_0_gram22_right_eq box30251_0_gram23_checked box30251_0_gram34_checked

def box30251_0_gram12 : Tree 12 := .split 0 0x0 0 5 (61246738316794) box30251_0_gram13 box30251_0_gram22
private theorem box30251_0_gram12_checked : box30251_0_gram12.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram12_run box30251_0_gram12_left_eq box30251_0_gram12_right_eq box30251_0_gram13_checked box30251_0_gram22_checked

private def box30251_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram11_right.bind (run row30251Orientation.signs 2 0xa673a073))).map Grid.toRows)
private def box30251_0_gram45_run0 : Option (Grid 12) := box30251_0_gram45_run0Rows.map Grid.ofRows
private theorem box30251_0_gram45_run0_eq : (box30251_0_gram11_right.bind (run row30251Orientation.signs 2 0xa673a073)) = box30251_0_gram45_run0 := by decide +kernel

private theorem box30251_0_gram45_run : box30251_0_gram11_right.bind (run row30251Orientation.signs 2 0xa673a073) = box30251_0_gram45_run0 :=
  box30251_0_gram45_run0_eq

private def box30251_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram45_run0 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box30251_0_gram45_left : Option (Grid 12) := box30251_0_gram45_leftRows.map Grid.ofRows
private theorem box30251_0_gram45_left_eq : splitChild? row30251Orientation.signs box30251_0_gram45_run0 0 0 0 5 (61246738316794) false = box30251_0_gram45_left := by decide +kernel

private def box30251_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram45_run0 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box30251_0_gram45_right : Option (Grid 12) := box30251_0_gram45_rightRows.map Grid.ofRows
private theorem box30251_0_gram45_right_eq : splitChild? row30251Orientation.signs box30251_0_gram45_run0 0 0 0 5 (61246738316794) true = box30251_0_gram45_right := by decide +kernel

private def box30251_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram45_left.bind (run row30251Orientation.signs 12 0x82655021215065206032502132a021503210a05250212150))).map Grid.toRows)
private def box30251_0_gram46_run0 : Option (Grid 12) := box30251_0_gram46_run0Rows.map Grid.ofRows
private theorem box30251_0_gram46_run0_eq : (box30251_0_gram45_left.bind (run row30251Orientation.signs 12 0x82655021215065206032502132a021503210a05250212150)) = box30251_0_gram46_run0 := by decide +kernel

private theorem box30251_0_gram46_run : box30251_0_gram45_left.bind (run row30251Orientation.signs 12 0x82655021215065206032502132a021503210a05250212150) = box30251_0_gram46_run0 :=
  box30251_0_gram46_run0_eq

private def box30251_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram46_run0 0 0 3 5 (-61246738316794) false).map Grid.toRows)
private def box30251_0_gram46_left : Option (Grid 12) := box30251_0_gram46_leftRows.map Grid.ofRows
private theorem box30251_0_gram46_left_eq : splitChild? row30251Orientation.signs box30251_0_gram46_run0 0 0 3 5 (-61246738316794) false = box30251_0_gram46_left := by decide +kernel

private def box30251_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram46_run0 0 0 3 5 (-61246738316794) true).map Grid.toRows)
private def box30251_0_gram46_right : Option (Grid 12) := box30251_0_gram46_rightRows.map Grid.ofRows
private theorem box30251_0_gram46_right_eq : splitChild? row30251Orientation.signs box30251_0_gram46_run0 0 0 3 5 (-61246738316794) true = box30251_0_gram46_right := by decide +kernel

private def box30251_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram46_left.bind (run row30251Orientation.signs 13 0x813080a731a5875375a0a186a083a853a852a652802121506120))).map Grid.toRows)
private def box30251_0_gram47_run0 : Option (Grid 12) := box30251_0_gram47_run0Rows.map Grid.ofRows
private theorem box30251_0_gram47_run0_eq : (box30251_0_gram46_left.bind (run row30251Orientation.signs 13 0x813080a731a5875375a0a186a083a853a852a652802121506120)) = box30251_0_gram47_run0 := by decide +kernel

private theorem box30251_0_gram47_run : box30251_0_gram46_left.bind (run row30251Orientation.signs 13 0x813080a731a5875375a0a186a083a853a852a652802121506120) = box30251_0_gram47_run0 :=
  box30251_0_gram47_run0_eq

def box30251_0_gram47 : Tree 12 := .close 13 0x813080a731a5875375a0a186a083a853a852a652802121506120
private theorem box30251_0_gram47_checked : box30251_0_gram47.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram46_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram47_run (by decide +kernel)

private def box30251_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram46_right.bind (run row30251Orientation.signs 4 0x5321325031503120))).map Grid.toRows)
private def box30251_0_gram48_run0 : Option (Grid 12) := box30251_0_gram48_run0Rows.map Grid.ofRows
private theorem box30251_0_gram48_run0_eq : (box30251_0_gram46_right.bind (run row30251Orientation.signs 4 0x5321325031503120)) = box30251_0_gram48_run0 := by decide +kernel

private theorem box30251_0_gram48_run : box30251_0_gram46_right.bind (run row30251Orientation.signs 4 0x5321325031503120) = box30251_0_gram48_run0 :=
  box30251_0_gram48_run0_eq

def box30251_0_gram48 : Tree 12 := .close 4 0x5321325031503120
private theorem box30251_0_gram48_checked : box30251_0_gram48.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram46_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram48_run (by decide +kernel)

def box30251_0_gram46 : Tree 12 := .split 12 0x82655021215065206032502132a021503210a05250212150 3 5 (-61246738316794) box30251_0_gram47 box30251_0_gram48
private theorem box30251_0_gram46_checked : box30251_0_gram46.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram45_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram46_run box30251_0_gram46_left_eq box30251_0_gram46_right_eq box30251_0_gram47_checked box30251_0_gram48_checked

private def box30251_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram45_right.bind (run row30251Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30251_0_gram49_run0 : Option (Grid 12) := box30251_0_gram49_run0Rows.map Grid.ofRows
private theorem box30251_0_gram49_run0_eq : (box30251_0_gram45_right.bind (run row30251Orientation.signs 1 0x2150)) = box30251_0_gram49_run0 := by decide +kernel

private theorem box30251_0_gram49_run : box30251_0_gram45_right.bind (run row30251Orientation.signs 1 0x2150) = box30251_0_gram49_run0 :=
  box30251_0_gram49_run0_eq

private def box30251_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram49_run0 0 0 3 5 (-61246738316794) false).map Grid.toRows)
private def box30251_0_gram49_left : Option (Grid 12) := box30251_0_gram49_leftRows.map Grid.ofRows
private theorem box30251_0_gram49_left_eq : splitChild? row30251Orientation.signs box30251_0_gram49_run0 0 0 3 5 (-61246738316794) false = box30251_0_gram49_left := by decide +kernel

private def box30251_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram49_run0 0 0 3 5 (-61246738316794) true).map Grid.toRows)
private def box30251_0_gram49_right : Option (Grid 12) := box30251_0_gram49_rightRows.map Grid.ofRows
private theorem box30251_0_gram49_right_eq : splitChild? row30251Orientation.signs box30251_0_gram49_run0 0 0 3 5 (-61246738316794) true = box30251_0_gram49_right := by decide +kernel

private def box30251_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram49_left.bind (run row30251Orientation.signs 11 0xa051a6526582a182a852612082a5a853615380536053))).map Grid.toRows)
private def box30251_0_gram50_run0 : Option (Grid 12) := box30251_0_gram50_run0Rows.map Grid.ofRows
private theorem box30251_0_gram50_run0_eq : (box30251_0_gram49_left.bind (run row30251Orientation.signs 11 0xa051a6526582a182a852612082a5a853615380536053)) = box30251_0_gram50_run0 := by decide +kernel

private theorem box30251_0_gram50_run : box30251_0_gram49_left.bind (run row30251Orientation.signs 11 0xa051a6526582a182a852612082a5a853615380536053) = box30251_0_gram50_run0 :=
  box30251_0_gram50_run0_eq

private def box30251_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram50_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box30251_0_gram50_left : Option (Grid 12) := box30251_0_gram50_leftRows.map Grid.ofRows
private theorem box30251_0_gram50_left_eq : splitChild? row30251Orientation.signs box30251_0_gram50_run0 0 0 3 10 (-61246738316794) false = box30251_0_gram50_left := by decide +kernel

private def box30251_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram50_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box30251_0_gram50_right : Option (Grid 12) := box30251_0_gram50_rightRows.map Grid.ofRows
private theorem box30251_0_gram50_right_eq : splitChild? row30251Orientation.signs box30251_0_gram50_run0 0 0 3 10 (-61246738316794) true = box30251_0_gram50_right := by decide +kernel

private def box30251_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram50_left.bind (run row30251Orientation.signs 16 0xa083a062603280a7a67376808730321031a580a3a051a18680a587a3a673a853))).map Grid.toRows)
private def box30251_0_gram51_run0 : Option (Grid 12) := box30251_0_gram51_run0Rows.map Grid.ofRows
private theorem box30251_0_gram51_run0_eq : (box30251_0_gram50_left.bind (run row30251Orientation.signs 16 0xa083a062603280a7a67376808730321031a580a3a051a18680a587a3a673a853)) = box30251_0_gram51_run0 := by decide +kernel

private theorem box30251_0_gram51_run : box30251_0_gram50_left.bind (run row30251Orientation.signs 16 0xa083a062603280a7a67376808730321031a580a3a051a18680a587a3a673a853) = box30251_0_gram51_run0 :=
  box30251_0_gram51_run0_eq

def box30251_0_gram51 : Tree 12 := .close 16 0xa083a062603280a7a67376808730321031a580a3a051a18680a587a3a673a853
private theorem box30251_0_gram51_checked : box30251_0_gram51.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram51_run (by decide +kernel)

private def box30251_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram50_right.bind (run row30251Orientation.signs 15 0xa86186a0a6806180a8708730a120612060a870a575a380a3a673a073a853))).map Grid.toRows)
private def box30251_0_gram52_run0 : Option (Grid 12) := box30251_0_gram52_run0Rows.map Grid.ofRows
private theorem box30251_0_gram52_run0_eq : (box30251_0_gram50_right.bind (run row30251Orientation.signs 15 0xa86186a0a6806180a8708730a120612060a870a575a380a3a673a073a853)) = box30251_0_gram52_run0 := by decide +kernel

private theorem box30251_0_gram52_run : box30251_0_gram50_right.bind (run row30251Orientation.signs 15 0xa86186a0a6806180a8708730a120612060a870a575a380a3a673a073a853) = box30251_0_gram52_run0 :=
  box30251_0_gram52_run0_eq

def box30251_0_gram52 : Tree 12 := .close 15 0xa86186a0a6806180a8708730a120612060a870a575a380a3a673a073a853
private theorem box30251_0_gram52_checked : box30251_0_gram52.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram52_run (by decide +kernel)

def box30251_0_gram50 : Tree 12 := .split 11 0xa051a6526582a182a852612082a5a853615380536053 3 10 (-61246738316794) box30251_0_gram51 box30251_0_gram52
private theorem box30251_0_gram50_checked : box30251_0_gram50.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram49_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram50_run box30251_0_gram50_left_eq box30251_0_gram50_right_eq box30251_0_gram51_checked box30251_0_gram52_checked

private def box30251_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram49_right.bind (run row30251Orientation.signs 2 0x31808053))).map Grid.toRows)
private def box30251_0_gram53_run0 : Option (Grid 12) := box30251_0_gram53_run0Rows.map Grid.ofRows
private theorem box30251_0_gram53_run0_eq : (box30251_0_gram49_right.bind (run row30251Orientation.signs 2 0x31808053)) = box30251_0_gram53_run0 := by decide +kernel

private theorem box30251_0_gram53_run : box30251_0_gram49_right.bind (run row30251Orientation.signs 2 0x31808053) = box30251_0_gram53_run0 :=
  box30251_0_gram53_run0_eq

private def box30251_0_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram53_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box30251_0_gram53_left : Option (Grid 12) := box30251_0_gram53_leftRows.map Grid.ofRows
private theorem box30251_0_gram53_left_eq : splitChild? row30251Orientation.signs box30251_0_gram53_run0 0 0 3 10 (-61246738316794) false = box30251_0_gram53_left := by decide +kernel

private def box30251_0_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram53_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box30251_0_gram53_right : Option (Grid 12) := box30251_0_gram53_rightRows.map Grid.ofRows
private theorem box30251_0_gram53_right_eq : splitChild? row30251Orientation.signs box30251_0_gram53_run0 0 0 3 10 (-61246738316794) true = box30251_0_gram53_right := by decide +kernel

private def box30251_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram53_left.bind (run row30251Orientation.signs 2 0x75a3a853))).map Grid.toRows)
private def box30251_0_gram54_run0 : Option (Grid 12) := box30251_0_gram54_run0Rows.map Grid.ofRows
private theorem box30251_0_gram54_run0_eq : (box30251_0_gram53_left.bind (run row30251Orientation.signs 2 0x75a3a853)) = box30251_0_gram54_run0 := by decide +kernel

private theorem box30251_0_gram54_run : box30251_0_gram53_left.bind (run row30251Orientation.signs 2 0x75a3a853) = box30251_0_gram54_run0 :=
  box30251_0_gram54_run0_eq

private def box30251_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram54_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box30251_0_gram54_left : Option (Grid 12) := box30251_0_gram54_leftRows.map Grid.ofRows
private theorem box30251_0_gram54_left_eq : splitChild? row30251Orientation.signs box30251_0_gram54_run0 0 0 0 5 (85065168438236) false = box30251_0_gram54_left := by decide +kernel

private def box30251_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram54_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box30251_0_gram54_right : Option (Grid 12) := box30251_0_gram54_rightRows.map Grid.ofRows
private theorem box30251_0_gram54_right_eq : splitChild? row30251Orientation.signs box30251_0_gram54_run0 0 0 0 5 (85065168438236) true = box30251_0_gram54_right := by decide +kernel

private def box30251_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram54_left.bind (run row30251Orientation.signs 3 0x3210a0522150))).map Grid.toRows)
private def box30251_0_gram55_run0 : Option (Grid 12) := box30251_0_gram55_run0Rows.map Grid.ofRows
private theorem box30251_0_gram55_run0_eq : (box30251_0_gram54_left.bind (run row30251Orientation.signs 3 0x3210a0522150)) = box30251_0_gram55_run0 := by decide +kernel

private theorem box30251_0_gram55_run : box30251_0_gram54_left.bind (run row30251Orientation.signs 3 0x3210a0522150) = box30251_0_gram55_run0 :=
  box30251_0_gram55_run0_eq

private def box30251_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram55_run0 0 0 3 5 (-37428308195352) false).map Grid.toRows)
private def box30251_0_gram55_left : Option (Grid 12) := box30251_0_gram55_leftRows.map Grid.ofRows
private theorem box30251_0_gram55_left_eq : splitChild? row30251Orientation.signs box30251_0_gram55_run0 0 0 3 5 (-37428308195352) false = box30251_0_gram55_left := by decide +kernel

private def box30251_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram55_run0 0 0 3 5 (-37428308195352) true).map Grid.toRows)
private def box30251_0_gram55_right : Option (Grid 12) := box30251_0_gram55_rightRows.map Grid.ofRows
private theorem box30251_0_gram55_right_eq : splitChild? row30251Orientation.signs box30251_0_gram55_run0 0 0 3 5 (-37428308195352) true = box30251_0_gram55_right := by decide +kernel

private def box30251_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram55_left.bind (run row30251Orientation.signs 8 0xa08780a3a0838073a8538753a0538053))).map Grid.toRows)
private def box30251_0_gram56_run0 : Option (Grid 12) := box30251_0_gram56_run0Rows.map Grid.ofRows
private theorem box30251_0_gram56_run0_eq : (box30251_0_gram55_left.bind (run row30251Orientation.signs 8 0xa08780a3a0838073a8538753a0538053)) = box30251_0_gram56_run0 := by decide +kernel

private theorem box30251_0_gram56_run : box30251_0_gram55_left.bind (run row30251Orientation.signs 8 0xa08780a3a0838073a8538753a0538053) = box30251_0_gram56_run0 :=
  box30251_0_gram56_run0_eq

def box30251_0_gram56 : Tree 12 := .close 8 0xa08780a3a0838073a8538753a0538053
private theorem box30251_0_gram56_checked : box30251_0_gram56.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram55_left = true :=
  Tree.checkToFrom_close_eq box30251_0_gram56_run (by decide +kernel)

private def box30251_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram55_right.bind (run row30251Orientation.signs 3 0x215332513150))).map Grid.toRows)
private def box30251_0_gram57_run0 : Option (Grid 12) := box30251_0_gram57_run0Rows.map Grid.ofRows
private theorem box30251_0_gram57_run0_eq : (box30251_0_gram55_right.bind (run row30251Orientation.signs 3 0x215332513150)) = box30251_0_gram57_run0 := by decide +kernel

private theorem box30251_0_gram57_run : box30251_0_gram55_right.bind (run row30251Orientation.signs 3 0x215332513150) = box30251_0_gram57_run0 :=
  box30251_0_gram57_run0_eq

def box30251_0_gram57 : Tree 12 := .close 3 0x215332513150
private theorem box30251_0_gram57_checked : box30251_0_gram57.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram55_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram57_run (by decide +kernel)

def box30251_0_gram55 : Tree 12 := .split 3 0x3210a0522150 3 5 (-37428308195352) box30251_0_gram56 box30251_0_gram57
private theorem box30251_0_gram55_checked : box30251_0_gram55.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram55_run box30251_0_gram55_left_eq box30251_0_gram55_right_eq box30251_0_gram56_checked box30251_0_gram57_checked

private def box30251_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram54_right.bind (run row30251Orientation.signs 11 0x63203210315260323250321031a5a120a08380532150))).map Grid.toRows)
private def box30251_0_gram58_run0 : Option (Grid 12) := box30251_0_gram58_run0Rows.map Grid.ofRows
private theorem box30251_0_gram58_run0_eq : (box30251_0_gram54_right.bind (run row30251Orientation.signs 11 0x63203210315260323250321031a5a120a08380532150)) = box30251_0_gram58_run0 := by decide +kernel

private theorem box30251_0_gram58_run : box30251_0_gram54_right.bind (run row30251Orientation.signs 11 0x63203210315260323250321031a5a120a08380532150) = box30251_0_gram58_run0 :=
  box30251_0_gram58_run0_eq

def box30251_0_gram58 : Tree 12 := .close 11 0x63203210315260323250321031a5a120a08380532150
private theorem box30251_0_gram58_checked : box30251_0_gram58.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram54_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram58_run (by decide +kernel)

def box30251_0_gram54 : Tree 12 := .split 2 0x75a3a853 0 5 (85065168438236) box30251_0_gram55 box30251_0_gram58
private theorem box30251_0_gram54_checked : box30251_0_gram54.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram53_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram54_run box30251_0_gram54_left_eq box30251_0_gram54_right_eq box30251_0_gram55_checked box30251_0_gram58_checked

private def box30251_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_gram53_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073))).map Grid.toRows)
private def box30251_0_gram59_run0 : Option (Grid 12) := box30251_0_gram59_run0Rows.map Grid.ofRows
private theorem box30251_0_gram59_run0_eq : (box30251_0_gram53_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073)) = box30251_0_gram59_run0 := by decide +kernel

private theorem box30251_0_gram59_run : box30251_0_gram53_right.bind (run row30251Orientation.signs 5 0x6320321031a5a120a073) = box30251_0_gram59_run0 :=
  box30251_0_gram59_run0_eq

def box30251_0_gram59 : Tree 12 := .close 5 0x6320321031a5a120a073
private theorem box30251_0_gram59_checked : box30251_0_gram59.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram53_right = true :=
  Tree.checkToFrom_close_eq box30251_0_gram59_run (by decide +kernel)

def box30251_0_gram53 : Tree 12 := .split 2 0x31808053 3 10 (-61246738316794) box30251_0_gram54 box30251_0_gram59
private theorem box30251_0_gram53_checked : box30251_0_gram53.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram49_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram53_run box30251_0_gram53_left_eq box30251_0_gram53_right_eq box30251_0_gram54_checked box30251_0_gram59_checked

def box30251_0_gram49 : Tree 12 := .split 1 0x2150 3 5 (-61246738316794) box30251_0_gram50 box30251_0_gram53
private theorem box30251_0_gram49_checked : box30251_0_gram49.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram45_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram49_run box30251_0_gram49_left_eq box30251_0_gram49_right_eq box30251_0_gram50_checked box30251_0_gram53_checked

def box30251_0_gram45 : Tree 12 := .split 2 0xa673a073 0 5 (61246738316794) box30251_0_gram46 box30251_0_gram49
private theorem box30251_0_gram45_checked : box30251_0_gram45.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram45_run box30251_0_gram45_left_eq box30251_0_gram45_right_eq box30251_0_gram46_checked box30251_0_gram49_checked

def box30251_0_gram11 : Tree 12 := .split 0 0x0 3 10 (-108883598559678) box30251_0_gram12 box30251_0_gram45
private theorem box30251_0_gram11_checked : box30251_0_gram11.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30251_0_gram11_run box30251_0_gram11_left_eq box30251_0_gram11_right_eq box30251_0_gram12_checked box30251_0_gram45_checked

def box30251_0_gram1 : Tree 12 := .split 2 0xa0512150 3 5 (-108883598559678) box30251_0_gram2 box30251_0_gram11
theorem box30251_0_gram1_checked : box30251_0_gram1.checkToFrom row30251Orientation.signs (fun _ => false) box30251_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30251_0_gram1_run box30251_0_gram1_left_eq box30251_0_gram1_right_eq box30251_0_gram2_checked box30251_0_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
