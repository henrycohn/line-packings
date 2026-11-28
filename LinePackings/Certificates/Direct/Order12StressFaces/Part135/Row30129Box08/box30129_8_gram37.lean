module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box08.Bounds

/-! # Gram checks for row 30129 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_8_gram37_run : box30129_8_gram3_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram3_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram3_right

private def box30129_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram3_right 0 0 4 5 (71693881273668) false).map Grid.toRows)
private def box30129_8_gram37_left : Option (Grid 12) := box30129_8_gram37_leftRows.map Grid.ofRows
private theorem box30129_8_gram37_left_eq : splitChild? row30129Orientation.signs box30129_8_gram3_right 0 0 4 5 (71693881273668) false = box30129_8_gram37_left := by decide +kernel

private def box30129_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram3_right 0 0 4 5 (71693881273668) true).map Grid.toRows)
private def box30129_8_gram37_right : Option (Grid 12) := box30129_8_gram37_rightRows.map Grid.ofRows
private theorem box30129_8_gram37_right_eq : splitChild? row30129Orientation.signs box30129_8_gram3_right 0 0 4 5 (71693881273668) true = box30129_8_gram37_right := by decide +kernel

private def box30129_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram37_left.bind (run row30129Orientation.signs 14 0x8574875487b974b9b48798b475b4b784b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_8_gram38_run0 : Option (Grid 12) := box30129_8_gram38_run0Rows.map Grid.ofRows
private theorem box30129_8_gram38_run0_eq : (box30129_8_gram37_left.bind (run row30129Orientation.signs 14 0x8574875487b974b9b48798b475b4b784b754875454b9b495b4857594)) = box30129_8_gram38_run0 := by decide +kernel

private theorem box30129_8_gram38_run : box30129_8_gram37_left.bind (run row30129Orientation.signs 14 0x8574875487b974b9b48798b475b4b784b754875454b9b495b4857594) = box30129_8_gram38_run0 :=
  box30129_8_gram38_run0_eq

def box30129_8_gram38 : Tree 12 := .close 14 0x8574875487b974b9b48798b475b4b784b754875454b9b495b4857594
private theorem box30129_8_gram38_checked : box30129_8_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram38_run (by decide +kernel)

private theorem box30129_8_gram39_run : box30129_8_gram37_right.bind (run row30129Orientation.signs 0 0x0) = box30129_8_gram37_right :=
  run_from_zero row30129Orientation.signs 0 box30129_8_gram37_right

private def box30129_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram37_right 0 0 2 8 (-170618141446817) false).map Grid.toRows)
private def box30129_8_gram39_left : Option (Grid 12) := box30129_8_gram39_leftRows.map Grid.ofRows
private theorem box30129_8_gram39_left_eq : splitChild? row30129Orientation.signs box30129_8_gram37_right 0 0 2 8 (-170618141446817) false = box30129_8_gram39_left := by decide +kernel

private def box30129_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram37_right 0 0 2 8 (-170618141446817) true).map Grid.toRows)
private def box30129_8_gram39_right : Option (Grid 12) := box30129_8_gram39_rightRows.map Grid.ofRows
private theorem box30129_8_gram39_right_eq : splitChild? row30129Orientation.signs box30129_8_gram37_right 0 0 2 8 (-170618141446817) true = box30129_8_gram39_right := by decide +kernel

private def box30129_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram39_left.bind (run row30129Orientation.signs 13 0x856265b88562865265b88562865265b865828652658285628652))).map Grid.toRows)
private def box30129_8_gram40_run0 : Option (Grid 12) := box30129_8_gram40_run0Rows.map Grid.ofRows
private theorem box30129_8_gram40_run0_eq : (box30129_8_gram39_left.bind (run row30129Orientation.signs 13 0x856265b88562865265b88562865265b865828652658285628652)) = box30129_8_gram40_run0 := by decide +kernel

private theorem box30129_8_gram40_run : box30129_8_gram39_left.bind (run row30129Orientation.signs 13 0x856265b88562865265b88562865265b865828652658285628652) = box30129_8_gram40_run0 :=
  box30129_8_gram40_run0_eq

def box30129_8_gram40 : Tree 12 := .close 13 0x856265b88562865265b88562865265b865828652658285628652
private theorem box30129_8_gram40_checked : box30129_8_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram40_run (by decide +kernel)

private def box30129_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram39_right.bind (run row30129Orientation.signs 2 0x65828652))).map Grid.toRows)
private def box30129_8_gram41_run0 : Option (Grid 12) := box30129_8_gram41_run0Rows.map Grid.ofRows
private theorem box30129_8_gram41_run0_eq : (box30129_8_gram39_right.bind (run row30129Orientation.signs 2 0x65828652)) = box30129_8_gram41_run0 := by decide +kernel

private theorem box30129_8_gram41_run : box30129_8_gram39_right.bind (run row30129Orientation.signs 2 0x65828652) = box30129_8_gram41_run0 :=
  box30129_8_gram41_run0_eq

private def box30129_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram41_run0 0 0 5 8 (-56225258668982) false).map Grid.toRows)
private def box30129_8_gram41_left : Option (Grid 12) := box30129_8_gram41_leftRows.map Grid.ofRows
private theorem box30129_8_gram41_left_eq : splitChild? row30129Orientation.signs box30129_8_gram41_run0 0 0 5 8 (-56225258668982) false = box30129_8_gram41_left := by decide +kernel

private def box30129_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram41_run0 0 0 5 8 (-56225258668982) true).map Grid.toRows)
private def box30129_8_gram41_right : Option (Grid 12) := box30129_8_gram41_rightRows.map Grid.ofRows
private theorem box30129_8_gram41_right_eq : splitChild? row30129Orientation.signs box30129_8_gram41_run0 0 0 5 8 (-56225258668982) true = box30129_8_gram41_right := by decide +kernel

private def box30129_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram41_left.bind (run row30129Orientation.signs 21 0x615286b56582865286b5658286b56582865242b886b5b265a6826582a65286b5ba85b485b285a2856582))).map Grid.toRows)
private def box30129_8_gram42_run0 : Option (Grid 12) := box30129_8_gram42_run0Rows.map Grid.ofRows
private theorem box30129_8_gram42_run0_eq : (box30129_8_gram41_left.bind (run row30129Orientation.signs 21 0x615286b56582865286b5658286b56582865242b886b5b265a6826582a65286b5ba85b485b285a2856582)) = box30129_8_gram42_run0 := by decide +kernel

private theorem box30129_8_gram42_run : box30129_8_gram41_left.bind (run row30129Orientation.signs 21 0x615286b56582865286b5658286b56582865242b886b5b265a6826582a65286b5ba85b485b285a2856582) = box30129_8_gram42_run0 :=
  box30129_8_gram42_run0_eq

private def box30129_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram42_run0 0 0 4 5 (94263702111541) false).map Grid.toRows)
private def box30129_8_gram42_left : Option (Grid 12) := box30129_8_gram42_leftRows.map Grid.ofRows
private theorem box30129_8_gram42_left_eq : splitChild? row30129Orientation.signs box30129_8_gram42_run0 0 0 4 5 (94263702111541) false = box30129_8_gram42_left := by decide +kernel

private def box30129_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram42_run0 0 0 4 5 (94263702111541) true).map Grid.toRows)
private def box30129_8_gram42_right : Option (Grid 12) := box30129_8_gram42_rightRows.map Grid.ofRows
private theorem box30129_8_gram42_right_eq : splitChild? row30129Orientation.signs box30129_8_gram42_run0 0 0 4 5 (94263702111541) true = box30129_8_gram42_right := by decide +kernel

private def box30129_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram42_left.bind (run row30129Orientation.signs 3 0x425121949154))).map Grid.toRows)
private def box30129_8_gram43_run0 : Option (Grid 12) := box30129_8_gram43_run0Rows.map Grid.ofRows
private theorem box30129_8_gram43_run0_eq : (box30129_8_gram42_left.bind (run row30129Orientation.signs 3 0x425121949154)) = box30129_8_gram43_run0 := by decide +kernel

private theorem box30129_8_gram43_run : box30129_8_gram42_left.bind (run row30129Orientation.signs 3 0x425121949154) = box30129_8_gram43_run0 :=
  box30129_8_gram43_run0_eq

private def box30129_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram43_run0 0 0 2 8 (-152370809019772) false).map Grid.toRows)
private def box30129_8_gram43_left : Option (Grid 12) := box30129_8_gram43_leftRows.map Grid.ofRows
private theorem box30129_8_gram43_left_eq : splitChild? row30129Orientation.signs box30129_8_gram43_run0 0 0 2 8 (-152370809019772) false = box30129_8_gram43_left := by decide +kernel

private def box30129_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram43_run0 0 0 2 8 (-152370809019772) true).map Grid.toRows)
private def box30129_8_gram43_right : Option (Grid 12) := box30129_8_gram43_rightRows.map Grid.ofRows
private theorem box30129_8_gram43_right_eq : splitChild? row30129Orientation.signs box30129_8_gram43_run0 0 0 2 8 (-152370809019772) true = box30129_8_gram43_right := by decide +kernel

private def box30129_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram43_left.bind (run row30129Orientation.signs 4 0x86b5658285628652))).map Grid.toRows)
private def box30129_8_gram44_run0 : Option (Grid 12) := box30129_8_gram44_run0Rows.map Grid.ofRows
private theorem box30129_8_gram44_run0_eq : (box30129_8_gram43_left.bind (run row30129Orientation.signs 4 0x86b5658285628652)) = box30129_8_gram44_run0 := by decide +kernel

private theorem box30129_8_gram44_run : box30129_8_gram43_left.bind (run row30129Orientation.signs 4 0x86b5658285628652) = box30129_8_gram44_run0 :=
  box30129_8_gram44_run0_eq

def box30129_8_gram44 : Tree 12 := .close 4 0x86b5658285628652
private theorem box30129_8_gram44_checked : box30129_8_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram44_run (by decide +kernel)

private def box30129_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram43_right.bind (run row30129Orientation.signs 18 0x654161ba64b886b5ba85a685b485b19465828562b1526152614264b8b586b28686b56582))).map Grid.toRows)
private def box30129_8_gram45_run0 : Option (Grid 12) := box30129_8_gram45_run0Rows.map Grid.ofRows
private theorem box30129_8_gram45_run0_eq : (box30129_8_gram43_right.bind (run row30129Orientation.signs 18 0x654161ba64b886b5ba85a685b485b19465828562b1526152614264b8b586b28686b56582)) = box30129_8_gram45_run0 := by decide +kernel

private theorem box30129_8_gram45_run : box30129_8_gram43_right.bind (run row30129Orientation.signs 18 0x654161ba64b886b5ba85a685b485b19465828562b1526152614264b8b586b28686b56582) = box30129_8_gram45_run0 :=
  box30129_8_gram45_run0_eq

def box30129_8_gram45 : Tree 12 := .close 18 0x654161ba64b886b5ba85a685b485b19465828562b1526152614264b8b586b28686b56582
private theorem box30129_8_gram45_checked : box30129_8_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram45_run (by decide +kernel)

def box30129_8_gram43 : Tree 12 := .split 3 0x425121949154 2 8 (-152370809019772) box30129_8_gram44 box30129_8_gram45
private theorem box30129_8_gram43_checked : box30129_8_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram43_run box30129_8_gram43_left_eq box30129_8_gram43_right_eq box30129_8_gram44_checked box30129_8_gram45_checked

private def box30129_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram42_right.bind (run row30129Orientation.signs 9 0x6142b1942194425164b842b8b48521949154))).map Grid.toRows)
private def box30129_8_gram46_run0 : Option (Grid 12) := box30129_8_gram46_run0Rows.map Grid.ofRows
private theorem box30129_8_gram46_run0_eq : (box30129_8_gram42_right.bind (run row30129Orientation.signs 9 0x6142b1942194425164b842b8b48521949154)) = box30129_8_gram46_run0 := by decide +kernel

private theorem box30129_8_gram46_run : box30129_8_gram42_right.bind (run row30129Orientation.signs 9 0x6142b1942194425164b842b8b48521949154) = box30129_8_gram46_run0 :=
  box30129_8_gram46_run0_eq

private def box30129_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram46_run0 0 0 2 8 (-152370809019772) false).map Grid.toRows)
private def box30129_8_gram46_left : Option (Grid 12) := box30129_8_gram46_leftRows.map Grid.ofRows
private theorem box30129_8_gram46_left_eq : splitChild? row30129Orientation.signs box30129_8_gram46_run0 0 0 2 8 (-152370809019772) false = box30129_8_gram46_left := by decide +kernel

private def box30129_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_8_gram46_run0 0 0 2 8 (-152370809019772) true).map Grid.toRows)
private def box30129_8_gram46_right : Option (Grid 12) := box30129_8_gram46_rightRows.map Grid.ofRows
private theorem box30129_8_gram46_right_eq : splitChild? row30129Orientation.signs box30129_8_gram46_run0 0 0 2 8 (-152370809019772) true = box30129_8_gram46_right := by decide +kernel

private def box30129_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram46_left.bind (run row30129Orientation.signs 4 0x86b5658285628652))).map Grid.toRows)
private def box30129_8_gram47_run0 : Option (Grid 12) := box30129_8_gram47_run0Rows.map Grid.ofRows
private theorem box30129_8_gram47_run0_eq : (box30129_8_gram46_left.bind (run row30129Orientation.signs 4 0x86b5658285628652)) = box30129_8_gram47_run0 := by decide +kernel

private theorem box30129_8_gram47_run : box30129_8_gram46_left.bind (run row30129Orientation.signs 4 0x86b5658285628652) = box30129_8_gram47_run0 :=
  box30129_8_gram47_run0_eq

def box30129_8_gram47 : Tree 12 := .close 4 0x86b5658285628652
private theorem box30129_8_gram47_checked : box30129_8_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box30129_8_gram47_run (by decide +kernel)

private def box30129_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram46_right.bind (run row30129Orientation.signs 18 0x816581646154856286526152864254616451654161ba64b8b1a686b5a685b18565828152))).map Grid.toRows)
private def box30129_8_gram48_run0 : Option (Grid 12) := box30129_8_gram48_run0Rows.map Grid.ofRows
private theorem box30129_8_gram48_run0_eq : (box30129_8_gram46_right.bind (run row30129Orientation.signs 18 0x816581646154856286526152864254616451654161ba64b8b1a686b5a685b18565828152)) = box30129_8_gram48_run0 := by decide +kernel

private theorem box30129_8_gram48_run : box30129_8_gram46_right.bind (run row30129Orientation.signs 18 0x816581646154856286526152864254616451654161ba64b8b1a686b5a685b18565828152) = box30129_8_gram48_run0 :=
  box30129_8_gram48_run0_eq

def box30129_8_gram48 : Tree 12 := .close 18 0x816581646154856286526152864254616451654161ba64b8b1a686b5a685b18565828152
private theorem box30129_8_gram48_checked : box30129_8_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram48_run (by decide +kernel)

def box30129_8_gram46 : Tree 12 := .split 9 0x6142b1942194425164b842b8b48521949154 2 8 (-152370809019772) box30129_8_gram47 box30129_8_gram48
private theorem box30129_8_gram46_checked : box30129_8_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram46_run box30129_8_gram46_left_eq box30129_8_gram46_right_eq box30129_8_gram47_checked box30129_8_gram48_checked

def box30129_8_gram42 : Tree 12 := .split 21 0x615286b56582865286b5658286b56582865242b886b5b265a6826582a65286b5ba85b485b285a2856582 4 5 (94263702111541) box30129_8_gram43 box30129_8_gram46
private theorem box30129_8_gram42_checked : box30129_8_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box30129_8_gram42_run box30129_8_gram42_left_eq box30129_8_gram42_right_eq box30129_8_gram43_checked box30129_8_gram46_checked

private def box30129_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_8_gram41_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_8_gram49_run0 : Option (Grid 12) := box30129_8_gram49_run0Rows.map Grid.ofRows
private theorem box30129_8_gram49_run0_eq : (box30129_8_gram41_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_8_gram49_run0 := by decide +kernel

private theorem box30129_8_gram49_run : box30129_8_gram41_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_8_gram49_run0 :=
  box30129_8_gram49_run0_eq

def box30129_8_gram49 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_8_gram49_checked : box30129_8_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box30129_8_gram49_run (by decide +kernel)

def box30129_8_gram41 : Tree 12 := .split 2 0x65828652 5 8 (-56225258668982) box30129_8_gram42 box30129_8_gram49
private theorem box30129_8_gram41_checked : box30129_8_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram41_run box30129_8_gram41_left_eq box30129_8_gram41_right_eq box30129_8_gram42_checked box30129_8_gram49_checked

def box30129_8_gram39 : Tree 12 := .split 0 0x0 2 8 (-170618141446817) box30129_8_gram40 box30129_8_gram41
private theorem box30129_8_gram39_checked : box30129_8_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram39_run box30129_8_gram39_left_eq box30129_8_gram39_right_eq box30129_8_gram40_checked box30129_8_gram41_checked

def box30129_8_gram37 : Tree 12 := .split 0 0x0 4 5 (71693881273668) box30129_8_gram38 box30129_8_gram39
theorem box30129_8_gram37_checked : box30129_8_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box30129_8_gram37_run box30129_8_gram37_left_eq box30129_8_gram37_right_eq box30129_8_gram38_checked box30129_8_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
