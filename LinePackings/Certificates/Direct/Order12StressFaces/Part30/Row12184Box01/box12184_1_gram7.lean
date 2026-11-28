module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box01.Bounds

/-! # Gram checks for row 12184 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_1_gram7_run : box12184_1_gram6_left.bind (run row12184Orientation.signs 0 0x0) = box12184_1_gram6_left :=
  run_from_zero row12184Orientation.signs 0 box12184_1_gram6_left

private def box12184_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram6_left 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box12184_1_gram7_left : Option (Grid 12) := box12184_1_gram7_leftRows.map Grid.ofRows
private theorem box12184_1_gram7_left_eq : splitChild? row12184Orientation.signs box12184_1_gram6_left 0 0 0 5 (157065249771694) false = box12184_1_gram7_left := by decide +kernel

private def box12184_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram6_left 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box12184_1_gram7_right : Option (Grid 12) := box12184_1_gram7_rightRows.map Grid.ofRows
private theorem box12184_1_gram7_right_eq : splitChild? row12184Orientation.signs box12184_1_gram6_left 0 0 0 5 (157065249771694) true = box12184_1_gram7_right := by decide +kernel

private def box12184_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram7_left.bind (run row12184Orientation.signs 18 0x87a585a3857053a887a5857087a5857087a585a3857053a887a5857087a585a385705320))).map Grid.toRows)
private def box12184_1_gram8_run0 : Option (Grid 12) := box12184_1_gram8_run0Rows.map Grid.ofRows
private theorem box12184_1_gram8_run0_eq : (box12184_1_gram7_left.bind (run row12184Orientation.signs 18 0x87a585a3857053a887a5857087a5857087a585a3857053a887a5857087a585a385705320)) = box12184_1_gram8_run0 := by decide +kernel

private theorem box12184_1_gram8_run : box12184_1_gram7_left.bind (run row12184Orientation.signs 18 0x87a585a3857053a887a5857087a5857087a585a3857053a887a5857087a585a385705320) = box12184_1_gram8_run0 :=
  box12184_1_gram8_run0_eq

private def box12184_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram8_run0 0 0 0 7 (65744366799136) false).map Grid.toRows)
private def box12184_1_gram8_left : Option (Grid 12) := box12184_1_gram8_leftRows.map Grid.ofRows
private theorem box12184_1_gram8_left_eq : splitChild? row12184Orientation.signs box12184_1_gram8_run0 0 0 0 7 (65744366799136) false = box12184_1_gram8_left := by decide +kernel

private def box12184_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram8_run0 0 0 0 7 (65744366799136) true).map Grid.toRows)
private def box12184_1_gram8_right : Option (Grid 12) := box12184_1_gram8_rightRows.map Grid.ofRows
private theorem box12184_1_gram8_right_eq : splitChild? row12184Orientation.signs box12184_1_gram8_run0 0 0 0 7 (65744366799136) true = box12184_1_gram8_right := by decide +kernel

private def box12184_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730))).map Grid.toRows)
private def box12184_1_gram9_run0 : Option (Grid 12) := box12184_1_gram9_run0Rows.map Grid.ofRows
private theorem box12184_1_gram9_run0_eq : (box12184_1_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730)) = box12184_1_gram9_run0 := by decide +kernel

private theorem box12184_1_gram9_run : box12184_1_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730) = box12184_1_gram9_run0 :=
  box12184_1_gram9_run0_eq

def box12184_1_gram9 : Tree 12 := .close 4 0x87b587a585708730
private theorem box12184_1_gram9_checked : box12184_1_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram9_run (by decide +kernel)

private def box12184_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram8_right.bind (run row12184Orientation.signs 15 0x875085b787b587a585a385705320321087a5857032702170725087307130))).map Grid.toRows)
private def box12184_1_gram10_run0 : Option (Grid 12) := box12184_1_gram10_run0Rows.map Grid.ofRows
private theorem box12184_1_gram10_run0_eq : (box12184_1_gram8_right.bind (run row12184Orientation.signs 15 0x875085b787b587a585a385705320321087a5857032702170725087307130)) = box12184_1_gram10_run0 := by decide +kernel

private theorem box12184_1_gram10_run : box12184_1_gram8_right.bind (run row12184Orientation.signs 15 0x875085b787b587a585a385705320321087a5857032702170725087307130) = box12184_1_gram10_run0 :=
  box12184_1_gram10_run0_eq

def box12184_1_gram10 : Tree 12 := .close 15 0x875085b787b587a585a385705320321087a5857032702170725087307130
private theorem box12184_1_gram10_checked : box12184_1_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box12184_1_gram10_run (by decide +kernel)

def box12184_1_gram8 : Tree 12 := .split 18 0x87a585a3857053a887a5857087a5857087a585a3857053a887a5857087a585a385705320 0 7 (65744366799136) box12184_1_gram9 box12184_1_gram10
private theorem box12184_1_gram8_checked : box12184_1_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box12184_1_gram8_run box12184_1_gram8_left_eq box12184_1_gram8_right_eq box12184_1_gram9_checked box12184_1_gram10_checked

private def box12184_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120))).map Grid.toRows)
private def box12184_1_gram11_run0 : Option (Grid 12) := box12184_1_gram11_run0Rows.map Grid.ofRows
private theorem box12184_1_gram11_run0_eq : (box12184_1_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120)) = box12184_1_gram11_run0 := by decide +kernel

private theorem box12184_1_gram11_run : box12184_1_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120) = box12184_1_gram11_run0 :=
  box12184_1_gram11_run0_eq

private def box12184_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram11_run0 0 0 0 7 (65744366799136) false).map Grid.toRows)
private def box12184_1_gram11_left : Option (Grid 12) := box12184_1_gram11_leftRows.map Grid.ofRows
private theorem box12184_1_gram11_left_eq : splitChild? row12184Orientation.signs box12184_1_gram11_run0 0 0 0 7 (65744366799136) false = box12184_1_gram11_left := by decide +kernel

private def box12184_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram11_run0 0 0 0 7 (65744366799136) true).map Grid.toRows)
private def box12184_1_gram11_right : Option (Grid 12) := box12184_1_gram11_rightRows.map Grid.ofRows
private theorem box12184_1_gram11_right_eq : splitChild? row12184Orientation.signs box12184_1_gram11_run0 0 0 0 7 (65744366799136) true = box12184_1_gram11_right := by decide +kernel

private def box12184_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram11_left.bind (run row12184Orientation.signs 18 0x2075708387537253507272305320321053a885b785a787a5857032702170725087307230))).map Grid.toRows)
private def box12184_1_gram12_run0 : Option (Grid 12) := box12184_1_gram12_run0Rows.map Grid.ofRows
private theorem box12184_1_gram12_run0_eq : (box12184_1_gram11_left.bind (run row12184Orientation.signs 18 0x2075708387537253507272305320321053a885b785a787a5857032702170725087307230)) = box12184_1_gram12_run0 := by decide +kernel

private theorem box12184_1_gram12_run : box12184_1_gram11_left.bind (run row12184Orientation.signs 18 0x2075708387537253507272305320321053a885b785a787a5857032702170725087307230) = box12184_1_gram12_run0 :=
  box12184_1_gram12_run0_eq

def box12184_1_gram12 : Tree 12 := .close 18 0x2075708387537253507272305320321053a885b785a787a5857032702170725087307230
private theorem box12184_1_gram12_checked : box12184_1_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram12_run (by decide +kernel)

private def box12184_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram11_right.bind (run row12184Orientation.signs 1 0x7130))).map Grid.toRows)
private def box12184_1_gram13_run0 : Option (Grid 12) := box12184_1_gram13_run0Rows.map Grid.ofRows
private theorem box12184_1_gram13_run0_eq : (box12184_1_gram11_right.bind (run row12184Orientation.signs 1 0x7130)) = box12184_1_gram13_run0 := by decide +kernel

private theorem box12184_1_gram13_run : box12184_1_gram11_right.bind (run row12184Orientation.signs 1 0x7130) = box12184_1_gram13_run0 :=
  box12184_1_gram13_run0_eq

private def box12184_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram13_run0 0 0 0 5 (180796002362036) false).map Grid.toRows)
private def box12184_1_gram13_left : Option (Grid 12) := box12184_1_gram13_leftRows.map Grid.ofRows
private theorem box12184_1_gram13_left_eq : splitChild? row12184Orientation.signs box12184_1_gram13_run0 0 0 0 5 (180796002362036) false = box12184_1_gram13_left := by decide +kernel

private def box12184_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram13_run0 0 0 0 5 (180796002362036) true).map Grid.toRows)
private def box12184_1_gram13_right : Option (Grid 12) := box12184_1_gram13_rightRows.map Grid.ofRows
private theorem box12184_1_gram13_right_eq : splitChild? row12184Orientation.signs box12184_1_gram13_run0 0 0 0 5 (180796002362036) true = box12184_1_gram13_right := by decide +kernel

private def box12184_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram13_left.bind (run row12184Orientation.signs 32 0x207660b47083b073607240b17251403187b05170217072507230713043103210b18740b6b075b18370838173b073605287b0b3a5b07553702170723053203210b0a5a075327021707250))).map Grid.toRows)
private def box12184_1_gram14_run0 : Option (Grid 12) := box12184_1_gram14_run0Rows.map Grid.ofRows
private theorem box12184_1_gram14_run0_eq : (box12184_1_gram13_left.bind (run row12184Orientation.signs 32 0x207660b47083b073607240b17251403187b05170217072507230713043103210b18740b6b075b18370838173b073605287b0b3a5b07553702170723053203210b0a5a075327021707250)) = box12184_1_gram14_run0 := by decide +kernel

private def box12184_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram14_run0.bind (run row12184Orientation.signs 5 0x207660b47083b0736072))).map Grid.toRows)
private def box12184_1_gram14_run32 : Option (Grid 12) := box12184_1_gram14_run32Rows.map Grid.ofRows
private theorem box12184_1_gram14_run32_eq : (box12184_1_gram14_run0.bind (run row12184Orientation.signs 5 0x207660b47083b0736072)) = box12184_1_gram14_run32 := by decide +kernel

private theorem box12184_1_gram14_run : box12184_1_gram13_left.bind (run row12184Orientation.signs 37 0x207660b47083b073607240b17251403187b05170217072507230713043103210b18740b6b075b18370838173b073605287b0b3a5b07553702170723053203210b0a5a075327021707250) = box12184_1_gram14_run32 :=
  run_from_eq row12184Orientation.signs 32 5 0x207660b47083b073607240b17251403187b05170217072507230713043103210b18740b6b075b18370838173b073605287b0b3a5b07553702170723053203210b0a5a075327021707250 box12184_1_gram14_run0_eq (box12184_1_gram14_run32_eq)

def box12184_1_gram14 : Tree 12 := .close 37 0x207660b47083b073607240b17251403187b05170217072507230713043103210b18740b6b075b18370838173b073605287b0b3a5b07553702170723053203210b0a5a075327021707250
private theorem box12184_1_gram14_checked : box12184_1_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram14_run (by decide +kernel)

private def box12184_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram13_right.bind (run row12184Orientation.signs 6 0x21705310b0a5a075a0525120))).map Grid.toRows)
private def box12184_1_gram15_run0 : Option (Grid 12) := box12184_1_gram15_run0Rows.map Grid.ofRows
private theorem box12184_1_gram15_run0_eq : (box12184_1_gram13_right.bind (run row12184Orientation.signs 6 0x21705310b0a5a075a0525120)) = box12184_1_gram15_run0 := by decide +kernel

private theorem box12184_1_gram15_run : box12184_1_gram13_right.bind (run row12184Orientation.signs 6 0x21705310b0a5a075a0525120) = box12184_1_gram15_run0 :=
  box12184_1_gram15_run0_eq

private def box12184_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram15_run0 0 0 0 7 (88874764824676) false).map Grid.toRows)
private def box12184_1_gram15_left : Option (Grid 12) := box12184_1_gram15_leftRows.map Grid.ofRows
private theorem box12184_1_gram15_left_eq : splitChild? row12184Orientation.signs box12184_1_gram15_run0 0 0 0 7 (88874764824676) false = box12184_1_gram15_left := by decide +kernel

private def box12184_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram15_run0 0 0 0 7 (88874764824676) true).map Grid.toRows)
private def box12184_1_gram15_right : Option (Grid 12) := box12184_1_gram15_rightRows.map Grid.ofRows
private theorem box12184_1_gram15_right_eq : splitChild? row12184Orientation.signs box12184_1_gram15_run0 0 0 0 7 (88874764824676) true = box12184_1_gram15_right := by decide +kernel

private def box12184_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram15_left.bind (run row12184Orientation.signs 11 0x304140b6b07560727251517021707250723071303210))).map Grid.toRows)
private def box12184_1_gram16_run0 : Option (Grid 12) := box12184_1_gram16_run0Rows.map Grid.ofRows
private theorem box12184_1_gram16_run0_eq : (box12184_1_gram15_left.bind (run row12184Orientation.signs 11 0x304140b6b07560727251517021707250723071303210)) = box12184_1_gram16_run0 := by decide +kernel

private theorem box12184_1_gram16_run : box12184_1_gram15_left.bind (run row12184Orientation.signs 11 0x304140b6b07560727251517021707250723071303210) = box12184_1_gram16_run0 :=
  box12184_1_gram16_run0_eq

def box12184_1_gram16 : Tree 12 := .close 11 0x304140b6b07560727251517021707250723071303210
private theorem box12184_1_gram16_checked : box12184_1_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box12184_1_gram16_run (by decide +kernel)

private def box12184_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram15_right.bind (run row12184Orientation.signs 32 0x3210217661b461a4b183a18364b0a3b781b7a675b375b175b0756052653240a1a671637032706170b3a5b1a5b0a5a175a07561526052725153705170217072508730723071303210))).map Grid.toRows)
private def box12184_1_gram17_run0 : Option (Grid 12) := box12184_1_gram17_run0Rows.map Grid.ofRows
private theorem box12184_1_gram17_run0_eq : (box12184_1_gram15_right.bind (run row12184Orientation.signs 32 0x3210217661b461a4b183a18364b0a3b781b7a675b375b175b0756052653240a1a671637032706170b3a5b1a5b0a5a175a07561526052725153705170217072508730723071303210)) = box12184_1_gram17_run0 := by decide +kernel

private def box12184_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram17_run0.bind (run row12184Orientation.signs 4 0x3210217661b461a4))).map Grid.toRows)
private def box12184_1_gram17_run32 : Option (Grid 12) := box12184_1_gram17_run32Rows.map Grid.ofRows
private theorem box12184_1_gram17_run32_eq : (box12184_1_gram17_run0.bind (run row12184Orientation.signs 4 0x3210217661b461a4)) = box12184_1_gram17_run32 := by decide +kernel

private theorem box12184_1_gram17_run : box12184_1_gram15_right.bind (run row12184Orientation.signs 36 0x3210217661b461a4b183a18364b0a3b781b7a675b375b175b0756052653240a1a671637032706170b3a5b1a5b0a5a175a07561526052725153705170217072508730723071303210) = box12184_1_gram17_run32 :=
  run_from_eq row12184Orientation.signs 32 4 0x3210217661b461a4b183a18364b0a3b781b7a675b375b175b0756052653240a1a671637032706170b3a5b1a5b0a5a175a07561526052725153705170217072508730723071303210 box12184_1_gram17_run0_eq (box12184_1_gram17_run32_eq)

def box12184_1_gram17 : Tree 12 := .close 36 0x3210217661b461a4b183a18364b0a3b781b7a675b375b175b0756052653240a1a671637032706170b3a5b1a5b0a5a175a07561526052725153705170217072508730723071303210
private theorem box12184_1_gram17_checked : box12184_1_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box12184_1_gram17_run (by decide +kernel)

def box12184_1_gram15 : Tree 12 := .split 6 0x21705310b0a5a075a0525120 0 7 (88874764824676) box12184_1_gram16 box12184_1_gram17
private theorem box12184_1_gram15_checked : box12184_1_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram15_run box12184_1_gram15_left_eq box12184_1_gram15_right_eq box12184_1_gram16_checked box12184_1_gram17_checked

def box12184_1_gram13 : Tree 12 := .split 1 0x7130 0 5 (180796002362036) box12184_1_gram14 box12184_1_gram15
private theorem box12184_1_gram13_checked : box12184_1_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram13_run box12184_1_gram13_left_eq box12184_1_gram13_right_eq box12184_1_gram14_checked box12184_1_gram15_checked

def box12184_1_gram11 : Tree 12 := .split 2 0xa0525120 0 7 (65744366799136) box12184_1_gram12 box12184_1_gram13
private theorem box12184_1_gram11_checked : box12184_1_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box12184_1_gram11_run box12184_1_gram11_left_eq box12184_1_gram11_right_eq box12184_1_gram12_checked box12184_1_gram13_checked

def box12184_1_gram7 : Tree 12 := .split 0 0x0 0 5 (157065249771694) box12184_1_gram8 box12184_1_gram11
theorem box12184_1_gram7_checked : box12184_1_gram7.checkToFrom row12184Orientation.signs (fun _ => false) box12184_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box12184_1_gram7_run box12184_1_gram7_left_eq box12184_1_gram7_right_eq box12184_1_gram8_checked box12184_1_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
