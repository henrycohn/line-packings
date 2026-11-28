module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_4_gram2_run : box36653_4_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram1_left

private def box36653_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram1_left 0 0 5 8 (-93839636603959) false).map Grid.toRows)
private def box36653_4_gram2_left : Option (Grid 11) := box36653_4_gram2_leftRows.map Grid.ofRows
private theorem box36653_4_gram2_left_eq : splitChild? row36653Orientation.signs box36653_4_gram1_left 0 0 5 8 (-93839636603959) false = box36653_4_gram2_left := by decide +kernel

private def box36653_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram1_left 0 0 5 8 (-93839636603959) true).map Grid.toRows)
private def box36653_4_gram2_right : Option (Grid 11) := box36653_4_gram2_rightRows.map Grid.ofRows
private theorem box36653_4_gram2_right_eq : splitChild? row36653Orientation.signs box36653_4_gram1_left 0 0 5 8 (-93839636603959) true = box36653_4_gram2_right := by decide +kernel

private theorem box36653_4_gram3_run : box36653_4_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram2_left

private def box36653_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram2_left 0 0 0 5 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram3_left : Option (Grid 11) := box36653_4_gram3_leftRows.map Grid.ofRows
private theorem box36653_4_gram3_left_eq : splitChild? row36653Orientation.signs box36653_4_gram2_left 0 0 0 5 (42575925275774) false = box36653_4_gram3_left := by decide +kernel

private def box36653_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram2_left 0 0 0 5 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram3_right : Option (Grid 11) := box36653_4_gram3_rightRows.map Grid.ofRows
private theorem box36653_4_gram3_right_eq : splitChild? row36653Orientation.signs box36653_4_gram2_left 0 0 0 5 (42575925275774) true = box36653_4_gram3_right := by decide +kernel

private def box36653_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150))).map Grid.toRows)
private def box36653_4_gram4_run0 : Option (Grid 11) := box36653_4_gram4_run0Rows.map Grid.ofRows
private theorem box36653_4_gram4_run0_eq : (box36653_4_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150)) = box36653_4_gram4_run0 := by decide +kernel

private theorem box36653_4_gram4_run : box36653_4_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150) = box36653_4_gram4_run0 :=
  box36653_4_gram4_run0_eq

private def box36653_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram4_run0 0 0 0 8 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram4_left : Option (Grid 11) := box36653_4_gram4_leftRows.map Grid.ofRows
private theorem box36653_4_gram4_left_eq : splitChild? row36653Orientation.signs box36653_4_gram4_run0 0 0 0 8 (42575925275774) false = box36653_4_gram4_left := by decide +kernel

private def box36653_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram4_run0 0 0 0 8 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram4_right : Option (Grid 11) := box36653_4_gram4_rightRows.map Grid.ofRows
private theorem box36653_4_gram4_right_eq : splitChild? row36653Orientation.signs box36653_4_gram4_run0 0 0 0 8 (42575925275774) true = box36653_4_gram4_right := by decide +kernel

private def box36653_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram4_left.bind (run row36653Orientation.signs 3 0x50a880a5a083))).map Grid.toRows)
private def box36653_4_gram5_run0 : Option (Grid 11) := box36653_4_gram5_run0Rows.map Grid.ofRows
private theorem box36653_4_gram5_run0_eq : (box36653_4_gram4_left.bind (run row36653Orientation.signs 3 0x50a880a5a083)) = box36653_4_gram5_run0 := by decide +kernel

private theorem box36653_4_gram5_run : box36653_4_gram4_left.bind (run row36653Orientation.signs 3 0x50a880a5a083) = box36653_4_gram5_run0 :=
  box36653_4_gram5_run0_eq

def box36653_4_gram5 : Tree 11 := .close 3 0x50a880a5a083
private theorem box36653_4_gram5_checked : box36653_4_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram5_run (by decide +kernel)

private def box36653_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150))).map Grid.toRows)
private def box36653_4_gram6_run0 : Option (Grid 11) := box36653_4_gram6_run0Rows.map Grid.ofRows
private theorem box36653_4_gram6_run0_eq : (box36653_4_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150)) = box36653_4_gram6_run0 := by decide +kernel

private theorem box36653_4_gram6_run : box36653_4_gram4_right.bind (run row36653Orientation.signs 3 0x8210a0838150) = box36653_4_gram6_run0 :=
  box36653_4_gram6_run0_eq

private def box36653_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram6_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram6_left : Option (Grid 11) := box36653_4_gram6_leftRows.map Grid.ofRows
private theorem box36653_4_gram6_left_eq : splitChild? row36653Orientation.signs box36653_4_gram6_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram6_left := by decide +kernel

private def box36653_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram6_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram6_right : Option (Grid 11) := box36653_4_gram6_rightRows.map Grid.ofRows
private theorem box36653_4_gram6_right_eq : splitChild? row36653Orientation.signs box36653_4_gram6_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram6_right := by decide +kernel

private def box36653_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285))).map Grid.toRows)
private def box36653_4_gram7_run0 : Option (Grid 11) := box36653_4_gram7_run0Rows.map Grid.ofRows
private theorem box36653_4_gram7_run0_eq : (box36653_4_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285)) = box36653_4_gram7_run0 := by decide +kernel

private theorem box36653_4_gram7_run : box36653_4_gram6_left.bind (run row36653Orientation.signs 3 0x80a5a052a285) = box36653_4_gram7_run0 :=
  box36653_4_gram7_run0_eq

def box36653_4_gram7 : Tree 11 := .close 3 0x80a5a052a285
private theorem box36653_4_gram7_checked : box36653_4_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram7_run (by decide +kernel)

private def box36653_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram6_right.bind (run row36653Orientation.signs 4 0x50a880a5a08585a0))).map Grid.toRows)
private def box36653_4_gram8_run0 : Option (Grid 11) := box36653_4_gram8_run0Rows.map Grid.ofRows
private theorem box36653_4_gram8_run0_eq : (box36653_4_gram6_right.bind (run row36653Orientation.signs 4 0x50a880a5a08585a0)) = box36653_4_gram8_run0 := by decide +kernel

private theorem box36653_4_gram8_run : box36653_4_gram6_right.bind (run row36653Orientation.signs 4 0x50a880a5a08585a0) = box36653_4_gram8_run0 :=
  box36653_4_gram8_run0_eq

def box36653_4_gram8 : Tree 11 := .close 4 0x50a880a5a08585a0
private theorem box36653_4_gram8_checked : box36653_4_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram8_run (by decide +kernel)

def box36653_4_gram6 : Tree 11 := .split 3 0x8210a0838150 5 8 (-145103347932144) box36653_4_gram7 box36653_4_gram8
private theorem box36653_4_gram6_checked : box36653_4_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram6_run box36653_4_gram6_left_eq box36653_4_gram6_right_eq box36653_4_gram7_checked box36653_4_gram8_checked

def box36653_4_gram4 : Tree 11 := .split 5 0x50212150a05150212150 0 8 (42575925275774) box36653_4_gram5 box36653_4_gram6
private theorem box36653_4_gram4_checked : box36653_4_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram4_run box36653_4_gram4_left_eq box36653_4_gram4_right_eq box36653_4_gram5_checked box36653_4_gram6_checked

private def box36653_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram3_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_4_gram9_run0 : Option (Grid 11) := box36653_4_gram9_run0Rows.map Grid.ofRows
private theorem box36653_4_gram9_run0_eq : (box36653_4_gram3_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_4_gram9_run0 := by decide +kernel

private theorem box36653_4_gram9_run : box36653_4_gram3_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_4_gram9_run0 :=
  box36653_4_gram9_run0_eq

private def box36653_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram9_run0 0 0 0 8 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram9_left : Option (Grid 11) := box36653_4_gram9_leftRows.map Grid.ofRows
private theorem box36653_4_gram9_left_eq : splitChild? row36653Orientation.signs box36653_4_gram9_run0 0 0 0 8 (42575925275774) false = box36653_4_gram9_left := by decide +kernel

private def box36653_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram9_run0 0 0 0 8 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram9_right : Option (Grid 11) := box36653_4_gram9_rightRows.map Grid.ofRows
private theorem box36653_4_gram9_right_eq : splitChild? row36653Orientation.signs box36653_4_gram9_run0 0 0 0 8 (42575925275774) true = box36653_4_gram9_right := by decide +kernel

private def box36653_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram9_left.bind (run row36653Orientation.signs 5 0x823053203210a0833180))).map Grid.toRows)
private def box36653_4_gram10_run0 : Option (Grid 11) := box36653_4_gram10_run0Rows.map Grid.ofRows
private theorem box36653_4_gram10_run0_eq : (box36653_4_gram9_left.bind (run row36653Orientation.signs 5 0x823053203210a0833180)) = box36653_4_gram10_run0 := by decide +kernel

private theorem box36653_4_gram10_run : box36653_4_gram9_left.bind (run row36653Orientation.signs 5 0x823053203210a0833180) = box36653_4_gram10_run0 :=
  box36653_4_gram10_run0_eq

private def box36653_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram10_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram10_left : Option (Grid 11) := box36653_4_gram10_leftRows.map Grid.ofRows
private theorem box36653_4_gram10_left_eq : splitChild? row36653Orientation.signs box36653_4_gram10_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram10_left := by decide +kernel

private def box36653_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram10_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram10_right : Option (Grid 11) := box36653_4_gram10_rightRows.map Grid.ofRows
private theorem box36653_4_gram10_right_eq : splitChild? row36653Orientation.signs box36653_4_gram10_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram10_right := by decide +kernel

private def box36653_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram10_left.bind (run row36653Orientation.signs 5 0x80a5a08585a0a052a285))).map Grid.toRows)
private def box36653_4_gram11_run0 : Option (Grid 11) := box36653_4_gram11_run0Rows.map Grid.ofRows
private theorem box36653_4_gram11_run0_eq : (box36653_4_gram10_left.bind (run row36653Orientation.signs 5 0x80a5a08585a0a052a285)) = box36653_4_gram11_run0 := by decide +kernel

private theorem box36653_4_gram11_run : box36653_4_gram10_left.bind (run row36653Orientation.signs 5 0x80a5a08585a0a052a285) = box36653_4_gram11_run0 :=
  box36653_4_gram11_run0_eq

def box36653_4_gram11 : Tree 11 := .close 5 0x80a5a08585a0a052a285
private theorem box36653_4_gram11_checked : box36653_4_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram11_run (by decide +kernel)

private def box36653_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram10_right.bind (run row36653Orientation.signs 8 0x605360326350653053a850a86085a36585a06580a685a085a0526532652053a8a285608585a0a052a285))).map Grid.toRows)
private def box36653_4_gram12_run0 : Option (Grid 11) := box36653_4_gram12_run0Rows.map Grid.ofRows
private theorem box36653_4_gram12_run0_eq : (box36653_4_gram10_right.bind (run row36653Orientation.signs 8 0x605360326350653053a850a86085a36585a06580a685a085a0526532652053a8a285608585a0a052a285)) = box36653_4_gram12_run0 := by decide +kernel

private def box36653_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram12_run0.bind (run row36653Orientation.signs 8 0x605360326350653053a850a86085a36585a06580a685a085a052))).map Grid.toRows)
private def box36653_4_gram12_run8 : Option (Grid 11) := box36653_4_gram12_run8Rows.map Grid.ofRows
private theorem box36653_4_gram12_run8_eq : (box36653_4_gram12_run0.bind (run row36653Orientation.signs 8 0x605360326350653053a850a86085a36585a06580a685a085a052)) = box36653_4_gram12_run8 := by decide +kernel

private def box36653_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram12_run8.bind (run row36653Orientation.signs 5 0x605360326350653053a8))).map Grid.toRows)
private def box36653_4_gram12_run16 : Option (Grid 11) := box36653_4_gram12_run16Rows.map Grid.ofRows
private theorem box36653_4_gram12_run16_eq : (box36653_4_gram12_run8.bind (run row36653Orientation.signs 5 0x605360326350653053a8)) = box36653_4_gram12_run16 := by decide +kernel

private theorem box36653_4_gram12_run : box36653_4_gram10_right.bind (run row36653Orientation.signs 21 0x605360326350653053a850a86085a36585a06580a685a085a0526532652053a8a285608585a0a052a285) = box36653_4_gram12_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x605360326350653053a850a86085a36585a06580a685a085a0526532652053a8a285608585a0a052a285 box36653_4_gram12_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x605360326350653053a850a86085a36585a06580a685a085a052 box36653_4_gram12_run8_eq (box36653_4_gram12_run16_eq))

def box36653_4_gram12 : Tree 11 := .close 21 0x605360326350653053a850a86085a36585a06580a685a085a0526532652053a8a285608585a0a052a285
private theorem box36653_4_gram12_checked : box36653_4_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram12_run (by decide +kernel)

def box36653_4_gram10 : Tree 11 := .split 5 0x823053203210a0833180 5 8 (-145103347932144) box36653_4_gram11 box36653_4_gram12
private theorem box36653_4_gram10_checked : box36653_4_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram10_run box36653_4_gram10_left_eq box36653_4_gram10_right_eq box36653_4_gram11_checked box36653_4_gram12_checked

private def box36653_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram13_run0 : Option (Grid 11) := box36653_4_gram13_run0Rows.map Grid.ofRows
private theorem box36653_4_gram13_run0_eq : (box36653_4_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram13_run0 := by decide +kernel

private theorem box36653_4_gram13_run : box36653_4_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_4_gram13_run0 :=
  box36653_4_gram13_run0_eq

private def box36653_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram13_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram13_left : Option (Grid 11) := box36653_4_gram13_leftRows.map Grid.ofRows
private theorem box36653_4_gram13_left_eq : splitChild? row36653Orientation.signs box36653_4_gram13_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram13_left := by decide +kernel

private def box36653_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram13_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram13_right : Option (Grid 11) := box36653_4_gram13_rightRows.map Grid.ofRows
private theorem box36653_4_gram13_right_eq : splitChild? row36653Orientation.signs box36653_4_gram13_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram13_right := by decide +kernel

private def box36653_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150))).map Grid.toRows)
private def box36653_4_gram14_run0 : Option (Grid 11) := box36653_4_gram14_run0Rows.map Grid.ofRows
private theorem box36653_4_gram14_run0_eq : (box36653_4_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150)) = box36653_4_gram14_run0 := by decide +kernel

private theorem box36653_4_gram14_run : box36653_4_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150) = box36653_4_gram14_run0 :=
  box36653_4_gram14_run0_eq

private def box36653_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram14_run0 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram14_left : Option (Grid 11) := box36653_4_gram14_leftRows.map Grid.ofRows
private theorem box36653_4_gram14_left_eq : splitChild? row36653Orientation.signs box36653_4_gram14_run0 0 0 0 5 (68207780939866) false = box36653_4_gram14_left := by decide +kernel

private def box36653_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram14_run0 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram14_right : Option (Grid 11) := box36653_4_gram14_rightRows.map Grid.ofRows
private theorem box36653_4_gram14_right_eq : splitChild? row36653Orientation.signs box36653_4_gram14_run0 0 0 0 5 (68207780939866) true = box36653_4_gram14_right := by decide +kernel

private def box36653_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052))).map Grid.toRows)
private def box36653_4_gram15_run0 : Option (Grid 11) := box36653_4_gram15_run0Rows.map Grid.ofRows
private theorem box36653_4_gram15_run0_eq : (box36653_4_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052)) = box36653_4_gram15_run0 := by decide +kernel

private theorem box36653_4_gram15_run : box36653_4_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052) = box36653_4_gram15_run0 :=
  box36653_4_gram15_run0_eq

def box36653_4_gram15 : Tree 11 := .close 3 0x80a5a085a052
private theorem box36653_4_gram15_checked : box36653_4_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram15_run (by decide +kernel)

private def box36653_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram14_right.bind (run row36653Orientation.signs 8 0xa680a630a085605285a065a0a68080a5a085a054a052a285821060522150))).map Grid.toRows)
private def box36653_4_gram16_run0 : Option (Grid 11) := box36653_4_gram16_run0Rows.map Grid.ofRows
private theorem box36653_4_gram16_run0_eq : (box36653_4_gram14_right.bind (run row36653Orientation.signs 8 0xa680a630a085605285a065a0a68080a5a085a054a052a285821060522150)) = box36653_4_gram16_run0 := by decide +kernel

private def box36653_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram16_run0.bind (run row36653Orientation.signs 7 0xa680a630a085605285a065a0a680))).map Grid.toRows)
private def box36653_4_gram16_run8 : Option (Grid 11) := box36653_4_gram16_run8Rows.map Grid.ofRows
private theorem box36653_4_gram16_run8_eq : (box36653_4_gram16_run0.bind (run row36653Orientation.signs 7 0xa680a630a085605285a065a0a680)) = box36653_4_gram16_run8 := by decide +kernel

private theorem box36653_4_gram16_run : box36653_4_gram14_right.bind (run row36653Orientation.signs 15 0xa680a630a085605285a065a0a68080a5a085a054a052a285821060522150) = box36653_4_gram16_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa680a630a085605285a065a0a68080a5a085a054a052a285821060522150 box36653_4_gram16_run0_eq (box36653_4_gram16_run8_eq)

def box36653_4_gram16 : Tree 11 := .close 15 0xa680a630a085605285a065a0a68080a5a085a054a052a285821060522150
private theorem box36653_4_gram16_checked : box36653_4_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram16_run (by decide +kernel)

def box36653_4_gram14 : Tree 11 := .split 6 0xa685a285821065a854a88150 0 5 (68207780939866) box36653_4_gram15 box36653_4_gram16
private theorem box36653_4_gram14_checked : box36653_4_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram14_run box36653_4_gram14_left_eq box36653_4_gram14_right_eq box36653_4_gram15_checked box36653_4_gram16_checked

private def box36653_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram13_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_4_gram17_run0 : Option (Grid 11) := box36653_4_gram17_run0Rows.map Grid.ofRows
private theorem box36653_4_gram17_run0_eq : (box36653_4_gram13_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_4_gram17_run0 := by decide +kernel

private theorem box36653_4_gram17_run : box36653_4_gram13_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_4_gram17_run0 :=
  box36653_4_gram17_run0_eq

private def box36653_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram17_run0 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram17_left : Option (Grid 11) := box36653_4_gram17_leftRows.map Grid.ofRows
private theorem box36653_4_gram17_left_eq : splitChild? row36653Orientation.signs box36653_4_gram17_run0 0 0 0 5 (68207780939866) false = box36653_4_gram17_left := by decide +kernel

private def box36653_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram17_run0 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram17_right : Option (Grid 11) := box36653_4_gram17_rightRows.map Grid.ofRows
private theorem box36653_4_gram17_right_eq : splitChild? row36653Orientation.signs box36653_4_gram17_run0 0 0 0 5 (68207780939866) true = box36653_4_gram17_right := by decide +kernel

private def box36653_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram17_left.bind (run row36653Orientation.signs 5 0xa08585a0a08380a5a052))).map Grid.toRows)
private def box36653_4_gram18_run0 : Option (Grid 11) := box36653_4_gram18_run0Rows.map Grid.ofRows
private theorem box36653_4_gram18_run0_eq : (box36653_4_gram17_left.bind (run row36653Orientation.signs 5 0xa08585a0a08380a5a052)) = box36653_4_gram18_run0 := by decide +kernel

private theorem box36653_4_gram18_run : box36653_4_gram17_left.bind (run row36653Orientation.signs 5 0xa08585a0a08380a5a052) = box36653_4_gram18_run0 :=
  box36653_4_gram18_run0_eq

def box36653_4_gram18 : Tree 11 := .close 5 0xa08585a0a08380a5a052
private theorem box36653_4_gram18_checked : box36653_4_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram18_run (by decide +kernel)

private def box36653_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram17_right.bind (run row36653Orientation.signs 4 0xa052a28582108150))).map Grid.toRows)
private def box36653_4_gram19_run0 : Option (Grid 11) := box36653_4_gram19_run0Rows.map Grid.ofRows
private theorem box36653_4_gram19_run0_eq : (box36653_4_gram17_right.bind (run row36653Orientation.signs 4 0xa052a28582108150)) = box36653_4_gram19_run0 := by decide +kernel

private theorem box36653_4_gram19_run : box36653_4_gram17_right.bind (run row36653Orientation.signs 4 0xa052a28582108150) = box36653_4_gram19_run0 :=
  box36653_4_gram19_run0_eq

private def box36653_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram19_run0 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram19_left : Option (Grid 11) := box36653_4_gram19_leftRows.map Grid.ofRows
private theorem box36653_4_gram19_left_eq : splitChild? row36653Orientation.signs box36653_4_gram19_run0 0 0 0 8 (68207780939866) false = box36653_4_gram19_left := by decide +kernel

private def box36653_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram19_run0 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram19_right : Option (Grid 11) := box36653_4_gram19_rightRows.map Grid.ofRows
private theorem box36653_4_gram19_right_eq : splitChild? row36653Orientation.signs box36653_4_gram19_run0 0 0 0 8 (68207780939866) true = box36653_4_gram19_right := by decide +kernel

private def box36653_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram19_left.bind (run row36653Orientation.signs 3 0xa08585a0a083))).map Grid.toRows)
private def box36653_4_gram20_run0 : Option (Grid 11) := box36653_4_gram20_run0Rows.map Grid.ofRows
private theorem box36653_4_gram20_run0_eq : (box36653_4_gram19_left.bind (run row36653Orientation.signs 3 0xa08585a0a083)) = box36653_4_gram20_run0 := by decide +kernel

private theorem box36653_4_gram20_run : box36653_4_gram19_left.bind (run row36653Orientation.signs 3 0xa08585a0a083) = box36653_4_gram20_run0 :=
  box36653_4_gram20_run0_eq

def box36653_4_gram20 : Tree 11 := .close 3 0xa08585a0a083
private theorem box36653_4_gram20_checked : box36653_4_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram20_run (by decide +kernel)

private def box36653_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram19_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150))).map Grid.toRows)
private def box36653_4_gram21_run0 : Option (Grid 11) := box36653_4_gram21_run0Rows.map Grid.ofRows
private theorem box36653_4_gram21_run0_eq : (box36653_4_gram19_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150)) = box36653_4_gram21_run0 := by decide +kernel

private theorem box36653_4_gram21_run : box36653_4_gram19_right.bind (run row36653Orientation.signs 5 0xa052a2858210a0838150) = box36653_4_gram21_run0 :=
  box36653_4_gram21_run0_eq

private def box36653_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram21_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram21_left : Option (Grid 11) := box36653_4_gram21_leftRows.map Grid.ofRows
private theorem box36653_4_gram21_left_eq : splitChild? row36653Orientation.signs box36653_4_gram21_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram21_left := by decide +kernel

private def box36653_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram21_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram21_right : Option (Grid 11) := box36653_4_gram21_rightRows.map Grid.ofRows
private theorem box36653_4_gram21_right_eq : splitChild? row36653Orientation.signs box36653_4_gram21_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram21_right := by decide +kernel

private def box36653_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram21_left.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_4_gram22_run0 : Option (Grid 11) := box36653_4_gram22_run0Rows.map Grid.ofRows
private theorem box36653_4_gram22_run0_eq : (box36653_4_gram21_left.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_4_gram22_run0 := by decide +kernel

private theorem box36653_4_gram22_run : box36653_4_gram21_left.bind (run row36653Orientation.signs 2 0xa08585a0) = box36653_4_gram22_run0 :=
  box36653_4_gram22_run0_eq

def box36653_4_gram22 : Tree 11 := .close 2 0xa08585a0
private theorem box36653_4_gram22_checked : box36653_4_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram22_run (by decide +kernel)

private def box36653_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram21_right.bind (run row36653Orientation.signs 2 0xa08585a0))).map Grid.toRows)
private def box36653_4_gram23_run0 : Option (Grid 11) := box36653_4_gram23_run0Rows.map Grid.ofRows
private theorem box36653_4_gram23_run0_eq : (box36653_4_gram21_right.bind (run row36653Orientation.signs 2 0xa08585a0)) = box36653_4_gram23_run0 := by decide +kernel

private theorem box36653_4_gram23_run : box36653_4_gram21_right.bind (run row36653Orientation.signs 2 0xa08585a0) = box36653_4_gram23_run0 :=
  box36653_4_gram23_run0_eq

def box36653_4_gram23 : Tree 11 := .close 2 0xa08585a0
private theorem box36653_4_gram23_checked : box36653_4_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram23_run (by decide +kernel)

def box36653_4_gram21 : Tree 11 := .split 5 0xa052a2858210a0838150 5 8 (-119471492268052) box36653_4_gram22 box36653_4_gram23
private theorem box36653_4_gram21_checked : box36653_4_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram21_run box36653_4_gram21_left_eq box36653_4_gram21_right_eq box36653_4_gram22_checked box36653_4_gram23_checked

def box36653_4_gram19 : Tree 11 := .split 4 0xa052a28582108150 0 8 (68207780939866) box36653_4_gram20 box36653_4_gram21
private theorem box36653_4_gram19_checked : box36653_4_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram19_run box36653_4_gram19_left_eq box36653_4_gram19_right_eq box36653_4_gram20_checked box36653_4_gram21_checked

def box36653_4_gram17 : Tree 11 := .split 1 0xa285 0 5 (68207780939866) box36653_4_gram18 box36653_4_gram19
private theorem box36653_4_gram17_checked : box36653_4_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram17_run box36653_4_gram17_left_eq box36653_4_gram17_right_eq box36653_4_gram18_checked box36653_4_gram19_checked

def box36653_4_gram13 : Tree 11 := .split 1 0xa083 5 8 (-145103347932144) box36653_4_gram14 box36653_4_gram17
private theorem box36653_4_gram13_checked : box36653_4_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram13_run box36653_4_gram13_left_eq box36653_4_gram13_right_eq box36653_4_gram14_checked box36653_4_gram17_checked

def box36653_4_gram9 : Tree 11 := .split 2 0x31202150 0 8 (42575925275774) box36653_4_gram10 box36653_4_gram13
private theorem box36653_4_gram9_checked : box36653_4_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram9_run box36653_4_gram9_left_eq box36653_4_gram9_right_eq box36653_4_gram10_checked box36653_4_gram13_checked

def box36653_4_gram3 : Tree 11 := .split 0 0x0 0 5 (42575925275774) box36653_4_gram4 box36653_4_gram9
private theorem box36653_4_gram3_checked : box36653_4_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram3_run box36653_4_gram3_left_eq box36653_4_gram3_right_eq box36653_4_gram4_checked box36653_4_gram9_checked

private theorem box36653_4_gram24_run : box36653_4_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram2_right

private def box36653_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram2_right 0 0 0 5 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram24_left : Option (Grid 11) := box36653_4_gram24_leftRows.map Grid.ofRows
private theorem box36653_4_gram24_left_eq : splitChild? row36653Orientation.signs box36653_4_gram2_right 0 0 0 5 (42575925275774) false = box36653_4_gram24_left := by decide +kernel

private def box36653_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram2_right 0 0 0 5 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram24_right : Option (Grid 11) := box36653_4_gram24_rightRows.map Grid.ofRows
private theorem box36653_4_gram24_right_eq : splitChild? row36653Orientation.signs box36653_4_gram2_right 0 0 0 5 (42575925275774) true = box36653_4_gram24_right := by decide +kernel

private def box36653_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram24_left.bind (run row36653Orientation.signs 8 0x5320312032105021215031203210405150212150312050212150))).map Grid.toRows)
private def box36653_4_gram25_run0 : Option (Grid 11) := box36653_4_gram25_run0Rows.map Grid.ofRows
private theorem box36653_4_gram25_run0_eq : (box36653_4_gram24_left.bind (run row36653Orientation.signs 8 0x5320312032105021215031203210405150212150312050212150)) = box36653_4_gram25_run0 := by decide +kernel

private def box36653_4_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram25_run0.bind (run row36653Orientation.signs 5 0x53203120321050212150))).map Grid.toRows)
private def box36653_4_gram25_run8 : Option (Grid 11) := box36653_4_gram25_run8Rows.map Grid.ofRows
private theorem box36653_4_gram25_run8_eq : (box36653_4_gram25_run0.bind (run row36653Orientation.signs 5 0x53203120321050212150)) = box36653_4_gram25_run8 := by decide +kernel

private theorem box36653_4_gram25_run : box36653_4_gram24_left.bind (run row36653Orientation.signs 13 0x5320312032105021215031203210405150212150312050212150) = box36653_4_gram25_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5320312032105021215031203210405150212150312050212150 box36653_4_gram25_run0_eq (box36653_4_gram25_run8_eq)

private def box36653_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram25_run8 0 0 0 8 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram25_left : Option (Grid 11) := box36653_4_gram25_leftRows.map Grid.ofRows
private theorem box36653_4_gram25_left_eq : splitChild? row36653Orientation.signs box36653_4_gram25_run8 0 0 0 8 (42575925275774) false = box36653_4_gram25_left := by decide +kernel

private def box36653_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram25_run8 0 0 0 8 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram25_right : Option (Grid 11) := box36653_4_gram25_rightRows.map Grid.ofRows
private theorem box36653_4_gram25_right_eq : splitChild? row36653Orientation.signs box36653_4_gram25_run8 0 0 0 8 (42575925275774) true = box36653_4_gram25_right := by decide +kernel

private def box36653_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram25_left.bind (run row36653Orientation.signs 8 0x21a5a285a183a34243814251548082308130312032104081318081508130))).map Grid.toRows)
private def box36653_4_gram26_run0 : Option (Grid 11) := box36653_4_gram26_run0Rows.map Grid.ofRows
private theorem box36653_4_gram26_run0_eq : (box36653_4_gram25_left.bind (run row36653Orientation.signs 8 0x21a5a285a183a34243814251548082308130312032104081318081508130)) = box36653_4_gram26_run0 := by decide +kernel

private def box36653_4_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram26_run0.bind (run row36653Orientation.signs 7 0x21a5a285a183a342438142515480))).map Grid.toRows)
private def box36653_4_gram26_run8 : Option (Grid 11) := box36653_4_gram26_run8Rows.map Grid.ofRows
private theorem box36653_4_gram26_run8_eq : (box36653_4_gram26_run0.bind (run row36653Orientation.signs 7 0x21a5a285a183a342438142515480)) = box36653_4_gram26_run8 := by decide +kernel

private theorem box36653_4_gram26_run : box36653_4_gram25_left.bind (run row36653Orientation.signs 15 0x21a5a285a183a34243814251548082308130312032104081318081508130) = box36653_4_gram26_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x21a5a285a183a34243814251548082308130312032104081318081508130 box36653_4_gram26_run0_eq (box36653_4_gram26_run8_eq)

def box36653_4_gram26 : Tree 11 := .close 15 0x21a5a285a183a34243814251548082308130312032104081318081508130
private theorem box36653_4_gram26_checked : box36653_4_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram26_run (by decide +kernel)

private theorem box36653_4_gram27_run : box36653_4_gram25_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram25_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram25_right

private def box36653_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram25_right 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram27_left : Option (Grid 11) := box36653_4_gram27_leftRows.map Grid.ofRows
private theorem box36653_4_gram27_left_eq : splitChild? row36653Orientation.signs box36653_4_gram25_right 0 0 5 8 (-42575925275775) false = box36653_4_gram27_left := by decide +kernel

private def box36653_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram25_right 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram27_right : Option (Grid 11) := box36653_4_gram27_rightRows.map Grid.ofRows
private theorem box36653_4_gram27_right_eq : splitChild? row36653Orientation.signs box36653_4_gram25_right 0 0 5 8 (-42575925275775) true = box36653_4_gram27_right := by decide +kernel

private def box36653_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram27_left.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_4_gram28_run0 : Option (Grid 11) := box36653_4_gram28_run0Rows.map Grid.ofRows
private theorem box36653_4_gram28_run0_eq : (box36653_4_gram27_left.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_4_gram28_run0 := by decide +kernel

private theorem box36653_4_gram28_run : box36653_4_gram27_left.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_4_gram28_run0 :=
  box36653_4_gram28_run0_eq

def box36653_4_gram28 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_4_gram28_checked : box36653_4_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram28_run (by decide +kernel)

private def box36653_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram27_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210408131808150))).map Grid.toRows)
private def box36653_4_gram29_run0 : Option (Grid 11) := box36653_4_gram29_run0Rows.map Grid.ofRows
private theorem box36653_4_gram29_run0_eq : (box36653_4_gram27_right.bind (run row36653Orientation.signs 8 0xa054a083a342a0424251a051405154803210408131808150)) = box36653_4_gram29_run0 := by decide +kernel

private def box36653_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram29_run0.bind (run row36653Orientation.signs 4 0xa054a083a342a042))).map Grid.toRows)
private def box36653_4_gram29_run8 : Option (Grid 11) := box36653_4_gram29_run8Rows.map Grid.ofRows
private theorem box36653_4_gram29_run8_eq : (box36653_4_gram29_run0.bind (run row36653Orientation.signs 4 0xa054a083a342a042)) = box36653_4_gram29_run8 := by decide +kernel

private theorem box36653_4_gram29_run : box36653_4_gram27_right.bind (run row36653Orientation.signs 12 0xa054a083a342a0424251a051405154803210408131808150) = box36653_4_gram29_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a083a342a0424251a051405154803210408131808150 box36653_4_gram29_run0_eq (box36653_4_gram29_run8_eq)

def box36653_4_gram29 : Tree 11 := .close 12 0xa054a083a342a0424251a051405154803210408131808150
private theorem box36653_4_gram29_checked : box36653_4_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram29_run (by decide +kernel)

def box36653_4_gram27 : Tree 11 := .split 0 0x0 5 8 (-42575925275775) box36653_4_gram28 box36653_4_gram29
private theorem box36653_4_gram27_checked : box36653_4_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram27_run box36653_4_gram27_left_eq box36653_4_gram27_right_eq box36653_4_gram28_checked box36653_4_gram29_checked

def box36653_4_gram25 : Tree 11 := .split 13 0x5320312032105021215031203210405150212150312050212150 0 8 (42575925275774) box36653_4_gram26 box36653_4_gram27
private theorem box36653_4_gram25_checked : box36653_4_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram25_run box36653_4_gram25_left_eq box36653_4_gram25_right_eq box36653_4_gram26_checked box36653_4_gram27_checked

private def box36653_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram24_right.bind (run row36653Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box36653_4_gram30_run0 : Option (Grid 11) := box36653_4_gram30_run0Rows.map Grid.ofRows
private theorem box36653_4_gram30_run0_eq : (box36653_4_gram24_right.bind (run row36653Orientation.signs 2 0x31202150)) = box36653_4_gram30_run0 := by decide +kernel

private theorem box36653_4_gram30_run : box36653_4_gram24_right.bind (run row36653Orientation.signs 2 0x31202150) = box36653_4_gram30_run0 :=
  box36653_4_gram30_run0_eq

private def box36653_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram30_run0 0 0 0 8 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram30_left : Option (Grid 11) := box36653_4_gram30_leftRows.map Grid.ofRows
private theorem box36653_4_gram30_left_eq : splitChild? row36653Orientation.signs box36653_4_gram30_run0 0 0 0 8 (42575925275774) false = box36653_4_gram30_left := by decide +kernel

private def box36653_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram30_run0 0 0 0 8 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram30_right : Option (Grid 11) := box36653_4_gram30_rightRows.map Grid.ofRows
private theorem box36653_4_gram30_right_eq : splitChild? row36653Orientation.signs box36653_4_gram30_run0 0 0 0 8 (42575925275774) true = box36653_4_gram30_right := by decide +kernel

private def box36653_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram30_left.bind (run row36653Orientation.signs 8 0xa052a2856032823053103210318081508130))).map Grid.toRows)
private def box36653_4_gram31_run0 : Option (Grid 11) := box36653_4_gram31_run0Rows.map Grid.ofRows
private theorem box36653_4_gram31_run0_eq : (box36653_4_gram30_left.bind (run row36653Orientation.signs 8 0xa052a2856032823053103210318081508130)) = box36653_4_gram31_run0 := by decide +kernel

private def box36653_4_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram31_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_4_gram31_run8 : Option (Grid 11) := box36653_4_gram31_run8Rows.map Grid.ofRows
private theorem box36653_4_gram31_run8_eq : (box36653_4_gram31_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_4_gram31_run8 := by decide +kernel

private theorem box36653_4_gram31_run : box36653_4_gram30_left.bind (run row36653Orientation.signs 9 0xa052a2856032823053103210318081508130) = box36653_4_gram31_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052a2856032823053103210318081508130 box36653_4_gram31_run0_eq (box36653_4_gram31_run8_eq)

private def box36653_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram31_run8 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram31_left : Option (Grid 11) := box36653_4_gram31_leftRows.map Grid.ofRows
private theorem box36653_4_gram31_left_eq : splitChild? row36653Orientation.signs box36653_4_gram31_run8 0 0 5 8 (-42575925275775) false = box36653_4_gram31_left := by decide +kernel

private def box36653_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram31_run8 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram31_right : Option (Grid 11) := box36653_4_gram31_rightRows.map Grid.ofRows
private theorem box36653_4_gram31_right_eq : splitChild? row36653Orientation.signs box36653_4_gram31_run8 0 0 5 8 (-42575925275775) true = box36653_4_gram31_right := by decide +kernel

private def box36653_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram31_left.bind (run row36653Orientation.signs 8 0x21a5a164a263a65364536153653263505320321053a8a685a36531656580612053a8a386a6856085653253a8))).map Grid.toRows)
private def box36653_4_gram32_run0 : Option (Grid 11) := box36653_4_gram32_run0Rows.map Grid.ofRows
private theorem box36653_4_gram32_run0_eq : (box36653_4_gram31_left.bind (run row36653Orientation.signs 8 0x21a5a164a263a65364536153653263505320321053a8a685a36531656580612053a8a386a6856085653253a8)) = box36653_4_gram32_run0 := by decide +kernel

private def box36653_4_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram32_run0.bind (run row36653Orientation.signs 8 0x21a5a164a263a65364536153653263505320321053a8a685a3653165))).map Grid.toRows)
private def box36653_4_gram32_run8 : Option (Grid 11) := box36653_4_gram32_run8Rows.map Grid.ofRows
private theorem box36653_4_gram32_run8_eq : (box36653_4_gram32_run0.bind (run row36653Orientation.signs 8 0x21a5a164a263a65364536153653263505320321053a8a685a3653165)) = box36653_4_gram32_run8 := by decide +kernel

private def box36653_4_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram32_run8.bind (run row36653Orientation.signs 6 0x21a5a164a263a65364536153))).map Grid.toRows)
private def box36653_4_gram32_run16 : Option (Grid 11) := box36653_4_gram32_run16Rows.map Grid.ofRows
private theorem box36653_4_gram32_run16_eq : (box36653_4_gram32_run8.bind (run row36653Orientation.signs 6 0x21a5a164a263a65364536153)) = box36653_4_gram32_run16 := by decide +kernel

private theorem box36653_4_gram32_run : box36653_4_gram31_left.bind (run row36653Orientation.signs 22 0x21a5a164a263a65364536153653263505320321053a8a685a36531656580612053a8a386a6856085653253a8) = box36653_4_gram32_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x21a5a164a263a65364536153653263505320321053a8a685a36531656580612053a8a386a6856085653253a8 box36653_4_gram32_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x21a5a164a263a65364536153653263505320321053a8a685a3653165 box36653_4_gram32_run8_eq (box36653_4_gram32_run16_eq))

def box36653_4_gram32 : Tree 11 := .close 22 0x21a5a164a263a65364536153653263505320321053a8a685a36531656580612053a8a386a6856085653253a8
private theorem box36653_4_gram32_checked : box36653_4_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram32_run (by decide +kernel)

private def box36653_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram31_right.bind (run row36653Orientation.signs 8 0xa054a083a34254a1a4515480438040858065a1546532425140515480321053a854a14081a18031808150))).map Grid.toRows)
private def box36653_4_gram33_run0 : Option (Grid 11) := box36653_4_gram33_run0Rows.map Grid.ofRows
private theorem box36653_4_gram33_run0_eq : (box36653_4_gram31_right.bind (run row36653Orientation.signs 8 0xa054a083a34254a1a4515480438040858065a1546532425140515480321053a854a14081a18031808150)) = box36653_4_gram33_run0 := by decide +kernel

private def box36653_4_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram33_run0.bind (run row36653Orientation.signs 8 0xa054a083a34254a1a4515480438040858065a154653242514051))).map Grid.toRows)
private def box36653_4_gram33_run8 : Option (Grid 11) := box36653_4_gram33_run8Rows.map Grid.ofRows
private theorem box36653_4_gram33_run8_eq : (box36653_4_gram33_run0.bind (run row36653Orientation.signs 8 0xa054a083a34254a1a4515480438040858065a154653242514051)) = box36653_4_gram33_run8 := by decide +kernel

private def box36653_4_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram33_run8.bind (run row36653Orientation.signs 5 0xa054a083a34254a1a451))).map Grid.toRows)
private def box36653_4_gram33_run16 : Option (Grid 11) := box36653_4_gram33_run16Rows.map Grid.ofRows
private theorem box36653_4_gram33_run16_eq : (box36653_4_gram33_run8.bind (run row36653Orientation.signs 5 0xa054a083a34254a1a451)) = box36653_4_gram33_run16 := by decide +kernel

private theorem box36653_4_gram33_run : box36653_4_gram31_right.bind (run row36653Orientation.signs 21 0xa054a083a34254a1a4515480438040858065a1546532425140515480321053a854a14081a18031808150) = box36653_4_gram33_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa054a083a34254a1a4515480438040858065a1546532425140515480321053a854a14081a18031808150 box36653_4_gram33_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa054a083a34254a1a4515480438040858065a154653242514051 box36653_4_gram33_run8_eq (box36653_4_gram33_run16_eq))

def box36653_4_gram33 : Tree 11 := .close 21 0xa054a083a34254a1a4515480438040858065a1546532425140515480321053a854a14081a18031808150
private theorem box36653_4_gram33_checked : box36653_4_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram33_run (by decide +kernel)

def box36653_4_gram31 : Tree 11 := .split 9 0xa052a2856032823053103210318081508130 5 8 (-42575925275775) box36653_4_gram32 box36653_4_gram33
private theorem box36653_4_gram31_checked : box36653_4_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram31_run box36653_4_gram31_left_eq box36653_4_gram31_right_eq box36653_4_gram32_checked box36653_4_gram33_checked

private theorem box36653_4_gram34_run : box36653_4_gram30_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram30_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram30_right

private def box36653_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram30_right 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram34_left : Option (Grid 11) := box36653_4_gram34_leftRows.map Grid.ofRows
private theorem box36653_4_gram34_left_eq : splitChild? row36653Orientation.signs box36653_4_gram30_right 0 0 5 8 (-42575925275775) false = box36653_4_gram34_left := by decide +kernel

private def box36653_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram30_right 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram34_right : Option (Grid 11) := box36653_4_gram34_rightRows.map Grid.ofRows
private theorem box36653_4_gram34_right_eq : splitChild? row36653Orientation.signs box36653_4_gram30_right 0 0 5 8 (-42575925275775) true = box36653_4_gram34_right := by decide +kernel

private def box36653_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram34_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_4_gram35_run0 : Option (Grid 11) := box36653_4_gram35_run0Rows.map Grid.ofRows
private theorem box36653_4_gram35_run0_eq : (box36653_4_gram34_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_4_gram35_run0 := by decide +kernel

private theorem box36653_4_gram35_run : box36653_4_gram34_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_4_gram35_run0 :=
  box36653_4_gram35_run0_eq

private def box36653_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram35_run0 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram35_left : Option (Grid 11) := box36653_4_gram35_leftRows.map Grid.ofRows
private theorem box36653_4_gram35_left_eq : splitChild? row36653Orientation.signs box36653_4_gram35_run0 0 0 0 5 (68207780939866) false = box36653_4_gram35_left := by decide +kernel

private def box36653_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram35_run0 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram35_right : Option (Grid 11) := box36653_4_gram35_rightRows.map Grid.ofRows
private theorem box36653_4_gram35_right_eq : splitChild? row36653Orientation.signs box36653_4_gram35_run0 0 0 0 5 (68207780939866) true = box36653_4_gram35_right := by decide +kernel

private def box36653_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram35_left.bind (run row36653Orientation.signs 8 0xa085a08350838053853053a880a5a385a0838053a052538053203210a285318082508150))).map Grid.toRows)
private def box36653_4_gram36_run0 : Option (Grid 11) := box36653_4_gram36_run0Rows.map Grid.ofRows
private theorem box36653_4_gram36_run0_eq : (box36653_4_gram35_left.bind (run row36653Orientation.signs 8 0xa085a08350838053853053a880a5a385a0838053a052538053203210a285318082508150)) = box36653_4_gram36_run0 := by decide +kernel

private def box36653_4_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram36_run0.bind (run row36653Orientation.signs 8 0xa085a08350838053853053a880a5a385a0838053))).map Grid.toRows)
private def box36653_4_gram36_run8 : Option (Grid 11) := box36653_4_gram36_run8Rows.map Grid.ofRows
private theorem box36653_4_gram36_run8_eq : (box36653_4_gram36_run0.bind (run row36653Orientation.signs 8 0xa085a08350838053853053a880a5a385a0838053)) = box36653_4_gram36_run8 := by decide +kernel

private def box36653_4_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram36_run8.bind (run row36653Orientation.signs 2 0xa085a083))).map Grid.toRows)
private def box36653_4_gram36_run16 : Option (Grid 11) := box36653_4_gram36_run16Rows.map Grid.ofRows
private theorem box36653_4_gram36_run16_eq : (box36653_4_gram36_run8.bind (run row36653Orientation.signs 2 0xa085a083)) = box36653_4_gram36_run16 := by decide +kernel

private theorem box36653_4_gram36_run : box36653_4_gram35_left.bind (run row36653Orientation.signs 18 0xa085a08350838053853053a880a5a385a0838053a052538053203210a285318082508150) = box36653_4_gram36_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa085a08350838053853053a880a5a385a0838053a052538053203210a285318082508150 box36653_4_gram36_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa085a08350838053853053a880a5a385a0838053 box36653_4_gram36_run8_eq (box36653_4_gram36_run16_eq))

def box36653_4_gram36 : Tree 11 := .close 18 0xa085a08350838053853053a880a5a385a0838053a052538053203210a285318082508150
private theorem box36653_4_gram36_checked : box36653_4_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram36_run (by decide +kernel)

private def box36653_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram35_right.bind (run row36653Orientation.signs 8 0xa05253805310a2853180825081502150))).map Grid.toRows)
private def box36653_4_gram37_run0 : Option (Grid 11) := box36653_4_gram37_run0Rows.map Grid.ofRows
private theorem box36653_4_gram37_run0_eq : (box36653_4_gram35_right.bind (run row36653Orientation.signs 8 0xa05253805310a2853180825081502150)) = box36653_4_gram37_run0 := by decide +kernel

private theorem box36653_4_gram37_run : box36653_4_gram35_right.bind (run row36653Orientation.signs 8 0xa05253805310a2853180825081502150) = box36653_4_gram37_run0 :=
  box36653_4_gram37_run0_eq

private def box36653_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram37_run0 0 0 0 8 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram37_left : Option (Grid 11) := box36653_4_gram37_leftRows.map Grid.ofRows
private theorem box36653_4_gram37_left_eq : splitChild? row36653Orientation.signs box36653_4_gram37_run0 0 0 0 8 (68207780939866) false = box36653_4_gram37_left := by decide +kernel

private def box36653_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram37_run0 0 0 0 8 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram37_right : Option (Grid 11) := box36653_4_gram37_rightRows.map Grid.ofRows
private theorem box36653_4_gram37_right_eq : splitChild? row36653Orientation.signs box36653_4_gram37_run0 0 0 0 8 (68207780939866) true = box36653_4_gram37_right := by decide +kernel

private def box36653_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram37_left.bind (run row36653Orientation.signs 8 0xa083a342425154a043803210a085a083408131808150))).map Grid.toRows)
private def box36653_4_gram38_run0 : Option (Grid 11) := box36653_4_gram38_run0Rows.map Grid.ofRows
private theorem box36653_4_gram38_run0_eq : (box36653_4_gram37_left.bind (run row36653Orientation.signs 8 0xa083a342425154a043803210a085a083408131808150)) = box36653_4_gram38_run0 := by decide +kernel

private def box36653_4_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram38_run0.bind (run row36653Orientation.signs 3 0xa083a3424251))).map Grid.toRows)
private def box36653_4_gram38_run8 : Option (Grid 11) := box36653_4_gram38_run8Rows.map Grid.ofRows
private theorem box36653_4_gram38_run8_eq : (box36653_4_gram38_run0.bind (run row36653Orientation.signs 3 0xa083a3424251)) = box36653_4_gram38_run8 := by decide +kernel

private theorem box36653_4_gram38_run : box36653_4_gram37_left.bind (run row36653Orientation.signs 11 0xa083a342425154a043803210a085a083408131808150) = box36653_4_gram38_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa083a342425154a043803210a085a083408131808150 box36653_4_gram38_run0_eq (box36653_4_gram38_run8_eq)

def box36653_4_gram38 : Tree 11 := .close 11 0xa083a342425154a043803210a085a083408131808150
private theorem box36653_4_gram38_checked : box36653_4_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram38_run (by decide +kernel)

private def box36653_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram37_right.bind (run row36653Orientation.signs 5 0x853053a8a38553808530))).map Grid.toRows)
private def box36653_4_gram39_run0 : Option (Grid 11) := box36653_4_gram39_run0Rows.map Grid.ofRows
private theorem box36653_4_gram39_run0_eq : (box36653_4_gram37_right.bind (run row36653Orientation.signs 5 0x853053a8a38553808530)) = box36653_4_gram39_run0 := by decide +kernel

private theorem box36653_4_gram39_run : box36653_4_gram37_right.bind (run row36653Orientation.signs 5 0x853053a8a38553808530) = box36653_4_gram39_run0 :=
  box36653_4_gram39_run0_eq

def box36653_4_gram39 : Tree 11 := .close 5 0x853053a8a38553808530
private theorem box36653_4_gram39_checked : box36653_4_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram39_run (by decide +kernel)

def box36653_4_gram37 : Tree 11 := .split 8 0xa05253805310a2853180825081502150 0 8 (68207780939866) box36653_4_gram38 box36653_4_gram39
private theorem box36653_4_gram37_checked : box36653_4_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram35_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram37_run box36653_4_gram37_left_eq box36653_4_gram37_right_eq box36653_4_gram38_checked box36653_4_gram39_checked

def box36653_4_gram35 : Tree 11 := .split 1 0x53a8 0 5 (68207780939866) box36653_4_gram36 box36653_4_gram37
private theorem box36653_4_gram35_checked : box36653_4_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram35_run box36653_4_gram35_left_eq box36653_4_gram35_right_eq box36653_4_gram36_checked box36653_4_gram37_checked

private def box36653_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram34_right.bind (run row36653Orientation.signs 8 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150))).map Grid.toRows)
private def box36653_4_gram40_run0 : Option (Grid 11) := box36653_4_gram40_run0Rows.map Grid.ofRows
private theorem box36653_4_gram40_run0_eq : (box36653_4_gram34_right.bind (run row36653Orientation.signs 8 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150)) = box36653_4_gram40_run0 := by decide +kernel

private def box36653_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram40_run0.bind (run row36653Orientation.signs 8 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a05240515480))).map Grid.toRows)
private def box36653_4_gram40_run8 : Option (Grid 11) := box36653_4_gram40_run8Rows.map Grid.ofRows
private theorem box36653_4_gram40_run8_eq : (box36653_4_gram40_run0.bind (run row36653Orientation.signs 8 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a05240515480)) = box36653_4_gram40_run8 := by decide +kernel

private def box36653_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram40_run8.bind (run row36653Orientation.signs 8 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1))).map Grid.toRows)
private def box36653_4_gram40_run16 : Option (Grid 11) := box36653_4_gram40_run16Rows.map Grid.ofRows
private theorem box36653_4_gram40_run16_eq : (box36653_4_gram40_run8.bind (run row36653Orientation.signs 8 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1)) = box36653_4_gram40_run16 := by decide +kernel

private def box36653_4_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram40_run16.bind (run row36653Orientation.signs 5 0xa480a45040a550a4a054))).map Grid.toRows)
private def box36653_4_gram40_run24 : Option (Grid 11) := box36653_4_gram40_run24Rows.map Grid.ofRows
private theorem box36653_4_gram40_run24_eq : (box36653_4_gram40_run16.bind (run row36653Orientation.signs 5 0xa480a45040a550a4a054)) = box36653_4_gram40_run24 := by decide +kernel

private theorem box36653_4_gram40_run : box36653_4_gram34_right.bind (run row36653Orientation.signs 29 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150) = box36653_4_gram40_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150 box36653_4_gram40_run0_eq (run_from_eq row36653Orientation.signs 8 13 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a05240515480 box36653_4_gram40_run8_eq (run_from_eq row36653Orientation.signs 8 5 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1 box36653_4_gram40_run16_eq (box36653_4_gram40_run24_eq)))

def box36653_4_gram40 : Tree 11 := .close 29 0xa480a45040a550a4a054a08354a1a450a340a154a054a08354a1405154804380a385a154a052405154805380531053a8a2854051548031808150
private theorem box36653_4_gram40_checked : box36653_4_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram40_run (by decide +kernel)

def box36653_4_gram34 : Tree 11 := .split 0 0x0 5 8 (-42575925275775) box36653_4_gram35 box36653_4_gram40
private theorem box36653_4_gram34_checked : box36653_4_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram34_run box36653_4_gram34_left_eq box36653_4_gram34_right_eq box36653_4_gram35_checked box36653_4_gram40_checked

def box36653_4_gram30 : Tree 11 := .split 2 0x31202150 0 8 (42575925275774) box36653_4_gram31 box36653_4_gram34
private theorem box36653_4_gram30_checked : box36653_4_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram30_run box36653_4_gram30_left_eq box36653_4_gram30_right_eq box36653_4_gram31_checked box36653_4_gram34_checked

def box36653_4_gram24 : Tree 11 := .split 0 0x0 0 5 (42575925275774) box36653_4_gram25 box36653_4_gram30
private theorem box36653_4_gram24_checked : box36653_4_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram24_run box36653_4_gram24_left_eq box36653_4_gram24_right_eq box36653_4_gram25_checked box36653_4_gram30_checked

def box36653_4_gram2 : Tree 11 := .split 0 0x0 5 8 (-93839636603959) box36653_4_gram3 box36653_4_gram24
theorem box36653_4_gram2_checked : box36653_4_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram2_run box36653_4_gram2_left_eq box36653_4_gram2_right_eq box36653_4_gram3_checked box36653_4_gram24_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
