module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box10.Bounds

/-! # Gram checks for row 11434 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram0_right.bind (run row11434Orientation.signs 6 0x97b6b2768695976576545062))).map Grid.toRows)
private def box11434_10_gram38_run0 : Option (Grid 12) := box11434_10_gram38_run0Rows.map Grid.ofRows
private theorem box11434_10_gram38_run0_eq : (box11434_10_gram0_right.bind (run row11434Orientation.signs 6 0x97b6b2768695976576545062)) = box11434_10_gram38_run0 := by decide +kernel

private theorem box11434_10_gram38_run : box11434_10_gram0_right.bind (run row11434Orientation.signs 6 0x97b6b2768695976576545062) = box11434_10_gram38_run0 :=
  box11434_10_gram38_run0_eq

private def box11434_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram38_run0 0 0 5 9 (79317299013131) false).map Grid.toRows)
private def box11434_10_gram38_left : Option (Grid 12) := box11434_10_gram38_leftRows.map Grid.ofRows
private theorem box11434_10_gram38_left_eq : splitChild? row11434Orientation.signs box11434_10_gram38_run0 0 0 5 9 (79317299013131) false = box11434_10_gram38_left := by decide +kernel

private def box11434_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram38_run0 0 0 5 9 (79317299013131) true).map Grid.toRows)
private def box11434_10_gram38_right : Option (Grid 12) := box11434_10_gram38_rightRows.map Grid.ofRows
private theorem box11434_10_gram38_right_eq : splitChild? row11434Orientation.signs box11434_10_gram38_run0 0 0 5 9 (79317299013131) true = box11434_10_gram38_right := by decide +kernel

private theorem box11434_10_gram39_run : box11434_10_gram38_left.bind (run row11434Orientation.signs 0 0x0) = box11434_10_gram38_left :=
  run_from_zero row11434Orientation.signs 0 box11434_10_gram38_left

private def box11434_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram38_left 0 0 5 6 (141465505872715) false).map Grid.toRows)
private def box11434_10_gram39_left : Option (Grid 12) := box11434_10_gram39_leftRows.map Grid.ofRows
private theorem box11434_10_gram39_left_eq : splitChild? row11434Orientation.signs box11434_10_gram38_left 0 0 5 6 (141465505872715) false = box11434_10_gram39_left := by decide +kernel

private def box11434_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram38_left 0 0 5 6 (141465505872715) true).map Grid.toRows)
private def box11434_10_gram39_right : Option (Grid 12) := box11434_10_gram39_rightRows.map Grid.ofRows
private theorem box11434_10_gram39_right_eq : splitChild? row11434Orientation.signs box11434_10_gram38_left 0 0 5 6 (141465505872715) true = box11434_10_gram39_right := by decide +kernel

private def box11434_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram39_left.bind (run row11434Orientation.signs 5 0x8792b07285a682a6a265))).map Grid.toRows)
private def box11434_10_gram40_run0 : Option (Grid 12) := box11434_10_gram40_run0Rows.map Grid.ofRows
private theorem box11434_10_gram40_run0_eq : (box11434_10_gram39_left.bind (run row11434Orientation.signs 5 0x8792b07285a682a6a265)) = box11434_10_gram40_run0 := by decide +kernel

private theorem box11434_10_gram40_run : box11434_10_gram39_left.bind (run row11434Orientation.signs 5 0x8792b07285a682a6a265) = box11434_10_gram40_run0 :=
  box11434_10_gram40_run0_eq

private def box11434_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram40_run0 0 0 5 9 (51861508938690) false).map Grid.toRows)
private def box11434_10_gram40_left : Option (Grid 12) := box11434_10_gram40_leftRows.map Grid.ofRows
private theorem box11434_10_gram40_left_eq : splitChild? row11434Orientation.signs box11434_10_gram40_run0 0 0 5 9 (51861508938690) false = box11434_10_gram40_left := by decide +kernel

private def box11434_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram40_run0 0 0 5 9 (51861508938690) true).map Grid.toRows)
private def box11434_10_gram40_right : Option (Grid 12) := box11434_10_gram40_rightRows.map Grid.ofRows
private theorem box11434_10_gram40_right_eq : splitChild? row11434Orientation.signs box11434_10_gram40_run0 0 0 5 9 (51861508938690) true = box11434_10_gram40_right := by decide +kernel

private def box11434_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram40_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295))).map Grid.toRows)
private def box11434_10_gram41_run0 : Option (Grid 12) := box11434_10_gram41_run0Rows.map Grid.ofRows
private theorem box11434_10_gram41_run0_eq : (box11434_10_gram40_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295)) = box11434_10_gram41_run0 := by decide +kernel

private theorem box11434_10_gram41_run : box11434_10_gram40_left.bind (run row11434Orientation.signs 4 0xb08585bab5968295) = box11434_10_gram41_run0 :=
  box11434_10_gram41_run0_eq

private def box11434_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram41_run0 0 0 5 6 (127517965267959) false).map Grid.toRows)
private def box11434_10_gram41_left : Option (Grid 12) := box11434_10_gram41_leftRows.map Grid.ofRows
private theorem box11434_10_gram41_left_eq : splitChild? row11434Orientation.signs box11434_10_gram41_run0 0 0 5 6 (127517965267959) false = box11434_10_gram41_left := by decide +kernel

private def box11434_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_10_gram41_run0 0 0 5 6 (127517965267959) true).map Grid.toRows)
private def box11434_10_gram41_right : Option (Grid 12) := box11434_10_gram41_rightRows.map Grid.ofRows
private theorem box11434_10_gram41_right_eq : splitChild? row11434Orientation.signs box11434_10_gram41_run0 0 0 5 6 (127517965267959) true = box11434_10_gram41_right := by decide +kernel

private def box11434_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram41_left.bind (run row11434Orientation.signs 26 0x3182813282718231872132802130321082ba2187ba96729597b287928172a952b28082ba92a6ba96a965b082a95282bab2a6a265))).map Grid.toRows)
private def box11434_10_gram42_run0 : Option (Grid 12) := box11434_10_gram42_run0Rows.map Grid.ofRows
private theorem box11434_10_gram42_run0_eq : (box11434_10_gram41_left.bind (run row11434Orientation.signs 26 0x3182813282718231872132802130321082ba2187ba96729597b287928172a952b28082ba92a6ba96a965b082a95282bab2a6a265)) = box11434_10_gram42_run0 := by decide +kernel

private theorem box11434_10_gram42_run : box11434_10_gram41_left.bind (run row11434Orientation.signs 26 0x3182813282718231872132802130321082ba2187ba96729597b287928172a952b28082ba92a6ba96a965b082a95282bab2a6a265) = box11434_10_gram42_run0 :=
  box11434_10_gram42_run0_eq

def box11434_10_gram42 : Tree 12 := .close 26 0x3182813282718231872132802130321082ba2187ba96729597b287928172a952b28082ba92a6ba96a965b082a95282bab2a6a265
private theorem box11434_10_gram42_checked : box11434_10_gram42.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box11434_10_gram42_run (by decide +kernel)

private def box11434_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram41_right.bind (run row11434Orientation.signs 10 0x3120218787928721328082bab2769765a2657654))).map Grid.toRows)
private def box11434_10_gram43_run0 : Option (Grid 12) := box11434_10_gram43_run0Rows.map Grid.ofRows
private theorem box11434_10_gram43_run0_eq : (box11434_10_gram41_right.bind (run row11434Orientation.signs 10 0x3120218787928721328082bab2769765a2657654)) = box11434_10_gram43_run0 := by decide +kernel

private theorem box11434_10_gram43_run : box11434_10_gram41_right.bind (run row11434Orientation.signs 10 0x3120218787928721328082bab2769765a2657654) = box11434_10_gram43_run0 :=
  box11434_10_gram43_run0_eq

def box11434_10_gram43 : Tree 12 := .close 10 0x3120218787928721328082bab2769765a2657654
private theorem box11434_10_gram43_checked : box11434_10_gram43.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram43_run (by decide +kernel)

def box11434_10_gram41 : Tree 12 := .split 4 0xb08585bab5968295 5 6 (127517965267959) box11434_10_gram42 box11434_10_gram43
private theorem box11434_10_gram41_checked : box11434_10_gram41.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram41_run box11434_10_gram41_left_eq box11434_10_gram41_right_eq box11434_10_gram42_checked box11434_10_gram43_checked

private def box11434_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram40_right.bind (run row11434Orientation.signs 23 0x87628652765272818231872182302130321082ba2187b2768792817285ba82ba76b997b6b596b276769582959765))).map Grid.toRows)
private def box11434_10_gram44_run0 : Option (Grid 12) := box11434_10_gram44_run0Rows.map Grid.ofRows
private theorem box11434_10_gram44_run0_eq : (box11434_10_gram40_right.bind (run row11434Orientation.signs 23 0x87628652765272818231872182302130321082ba2187b2768792817285ba82ba76b997b6b596b276769582959765)) = box11434_10_gram44_run0 := by decide +kernel

private theorem box11434_10_gram44_run : box11434_10_gram40_right.bind (run row11434Orientation.signs 23 0x87628652765272818231872182302130321082ba2187b2768792817285ba82ba76b997b6b596b276769582959765) = box11434_10_gram44_run0 :=
  box11434_10_gram44_run0_eq

def box11434_10_gram44 : Tree 12 := .close 23 0x87628652765272818231872182302130321082ba2187b2768792817285ba82ba76b997b6b596b276769582959765
private theorem box11434_10_gram44_checked : box11434_10_gram44.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram44_run (by decide +kernel)

def box11434_10_gram40 : Tree 12 := .split 5 0x8792b07285a682a6a265 5 9 (51861508938690) box11434_10_gram41 box11434_10_gram44
private theorem box11434_10_gram40_checked : box11434_10_gram40.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram40_run box11434_10_gram40_left_eq box11434_10_gram40_right_eq box11434_10_gram41_checked box11434_10_gram44_checked

private def box11434_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram39_right.bind (run row11434Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box11434_10_gram45_run0 : Option (Grid 12) := box11434_10_gram45_run0Rows.map Grid.ofRows
private theorem box11434_10_gram45_run0_eq : (box11434_10_gram39_right.bind (run row11434Orientation.signs 2 0x70417465)) = box11434_10_gram45_run0 := by decide +kernel

private theorem box11434_10_gram45_run : box11434_10_gram39_right.bind (run row11434Orientation.signs 2 0x70417465) = box11434_10_gram45_run0 :=
  box11434_10_gram45_run0_eq

def box11434_10_gram45 : Tree 12 := .close 2 0x70417465
private theorem box11434_10_gram45_checked : box11434_10_gram45.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram45_run (by decide +kernel)

def box11434_10_gram39 : Tree 12 := .split 0 0x0 5 6 (141465505872715) box11434_10_gram40 box11434_10_gram45
private theorem box11434_10_gram39_checked : box11434_10_gram39.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box11434_10_gram39_run box11434_10_gram39_left_eq box11434_10_gram39_right_eq box11434_10_gram40_checked box11434_10_gram45_checked

private def box11434_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_10_gram38_right.bind (run row11434Orientation.signs 3 0x97b676b99765))).map Grid.toRows)
private def box11434_10_gram46_run0 : Option (Grid 12) := box11434_10_gram46_run0Rows.map Grid.ofRows
private theorem box11434_10_gram46_run0_eq : (box11434_10_gram38_right.bind (run row11434Orientation.signs 3 0x97b676b99765)) = box11434_10_gram46_run0 := by decide +kernel

private theorem box11434_10_gram46_run : box11434_10_gram38_right.bind (run row11434Orientation.signs 3 0x97b676b99765) = box11434_10_gram46_run0 :=
  box11434_10_gram46_run0_eq

def box11434_10_gram46 : Tree 12 := .close 3 0x97b676b99765
private theorem box11434_10_gram46_checked : box11434_10_gram46.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box11434_10_gram46_run (by decide +kernel)

def box11434_10_gram38 : Tree 12 := .split 6 0x97b6b2768695976576545062 5 9 (79317299013131) box11434_10_gram39 box11434_10_gram46
theorem box11434_10_gram38_checked : box11434_10_gram38.checkToFrom row11434Orientation.signs (fun _ => false) box11434_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_10_gram38_run box11434_10_gram38_left_eq box11434_10_gram38_right_eq box11434_10_gram39_checked box11434_10_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
