module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box00.Bounds

/-! # Gram checks for row 12184 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram6_left.bind (run row12184Orientation.signs 1 0x8730))).map Grid.toRows)
private def box12184_0_gram7_run0 : Option (Grid 12) := box12184_0_gram7_run0Rows.map Grid.ofRows
private theorem box12184_0_gram7_run0_eq : (box12184_0_gram6_left.bind (run row12184Orientation.signs 1 0x8730)) = box12184_0_gram7_run0 := by decide +kernel

private theorem box12184_0_gram7_run : box12184_0_gram6_left.bind (run row12184Orientation.signs 1 0x8730) = box12184_0_gram7_run0 :=
  box12184_0_gram7_run0_eq

private def box12184_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram7_run0 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box12184_0_gram7_left : Option (Grid 12) := box12184_0_gram7_leftRows.map Grid.ofRows
private theorem box12184_0_gram7_left_eq : splitChild? row12184Orientation.signs box12184_0_gram7_run0 0 0 0 5 (156520458802562) false = box12184_0_gram7_left := by decide +kernel

private def box12184_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram7_run0 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box12184_0_gram7_right : Option (Grid 12) := box12184_0_gram7_rightRows.map Grid.ofRows
private theorem box12184_0_gram7_right_eq : splitChild? row12184Orientation.signs box12184_0_gram7_run0 0 0 0 5 (156520458802562) true = box12184_0_gram7_right := by decide +kernel

private def box12184_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram7_left.bind (run row12184Orientation.signs 7 0x53a887a5857087a5857087a58570))).map Grid.toRows)
private def box12184_0_gram8_run0 : Option (Grid 12) := box12184_0_gram8_run0Rows.map Grid.ofRows
private theorem box12184_0_gram8_run0_eq : (box12184_0_gram7_left.bind (run row12184Orientation.signs 7 0x53a887a5857087a5857087a58570)) = box12184_0_gram8_run0 := by decide +kernel

private theorem box12184_0_gram8_run : box12184_0_gram7_left.bind (run row12184Orientation.signs 7 0x53a887a5857087a5857087a58570) = box12184_0_gram8_run0 :=
  box12184_0_gram8_run0_eq

private def box12184_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram8_run0 0 0 0 7 (64902393225976) false).map Grid.toRows)
private def box12184_0_gram8_left : Option (Grid 12) := box12184_0_gram8_leftRows.map Grid.ofRows
private theorem box12184_0_gram8_left_eq : splitChild? row12184Orientation.signs box12184_0_gram8_run0 0 0 0 7 (64902393225976) false = box12184_0_gram8_left := by decide +kernel

private def box12184_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram8_run0 0 0 0 7 (64902393225976) true).map Grid.toRows)
private def box12184_0_gram8_right : Option (Grid 12) := box12184_0_gram8_rightRows.map Grid.ofRows
private theorem box12184_0_gram8_right_eq : splitChild? row12184Orientation.signs box12184_0_gram8_run0 0 0 0 7 (64902393225976) true = box12184_0_gram8_right := by decide +kernel

private def box12184_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730))).map Grid.toRows)
private def box12184_0_gram9_run0 : Option (Grid 12) := box12184_0_gram9_run0Rows.map Grid.ofRows
private theorem box12184_0_gram9_run0_eq : (box12184_0_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730)) = box12184_0_gram9_run0 := by decide +kernel

private theorem box12184_0_gram9_run : box12184_0_gram8_left.bind (run row12184Orientation.signs 4 0x87b587a585708730) = box12184_0_gram9_run0 :=
  box12184_0_gram9_run0_eq

def box12184_0_gram9 : Tree 12 := .close 4 0x87b587a585708730
private theorem box12184_0_gram9_checked : box12184_0_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram9_run (by decide +kernel)

private def box12184_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram8_right.bind (run row12184Orientation.signs 7 0x875085b787b587a585a385708730))).map Grid.toRows)
private def box12184_0_gram10_run0 : Option (Grid 12) := box12184_0_gram10_run0Rows.map Grid.ofRows
private theorem box12184_0_gram10_run0_eq : (box12184_0_gram8_right.bind (run row12184Orientation.signs 7 0x875085b787b587a585a385708730)) = box12184_0_gram10_run0 := by decide +kernel

private theorem box12184_0_gram10_run : box12184_0_gram8_right.bind (run row12184Orientation.signs 7 0x875085b787b587a585a385708730) = box12184_0_gram10_run0 :=
  box12184_0_gram10_run0_eq

def box12184_0_gram10 : Tree 12 := .close 7 0x875085b787b587a585a385708730
private theorem box12184_0_gram10_checked : box12184_0_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram10_run (by decide +kernel)

def box12184_0_gram8 : Tree 12 := .split 7 0x53a887a5857087a5857087a58570 0 7 (64902393225976) box12184_0_gram9 box12184_0_gram10
private theorem box12184_0_gram8_checked : box12184_0_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box12184_0_gram8_run box12184_0_gram8_left_eq box12184_0_gram8_right_eq box12184_0_gram9_checked box12184_0_gram10_checked

private def box12184_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120))).map Grid.toRows)
private def box12184_0_gram11_run0 : Option (Grid 12) := box12184_0_gram11_run0Rows.map Grid.ofRows
private theorem box12184_0_gram11_run0_eq : (box12184_0_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120)) = box12184_0_gram11_run0 := by decide +kernel

private theorem box12184_0_gram11_run : box12184_0_gram7_right.bind (run row12184Orientation.signs 2 0xa0525120) = box12184_0_gram11_run0 :=
  box12184_0_gram11_run0_eq

private def box12184_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram11_run0 0 0 0 7 (64902393225976) false).map Grid.toRows)
private def box12184_0_gram11_left : Option (Grid 12) := box12184_0_gram11_leftRows.map Grid.ofRows
private theorem box12184_0_gram11_left_eq : splitChild? row12184Orientation.signs box12184_0_gram11_run0 0 0 0 7 (64902393225976) false = box12184_0_gram11_left := by decide +kernel

private def box12184_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram11_run0 0 0 0 7 (64902393225976) true).map Grid.toRows)
private def box12184_0_gram11_right : Option (Grid 12) := box12184_0_gram11_rightRows.map Grid.ofRows
private theorem box12184_0_gram11_right_eq : splitChild? row12184Orientation.signs box12184_0_gram11_run0 0 0 0 7 (64902393225976) true = box12184_0_gram11_right := by decide +kernel

private def box12184_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram11_left.bind (run row12184Orientation.signs 7 0x7580857085b785a787a585708730))).map Grid.toRows)
private def box12184_0_gram12_run0 : Option (Grid 12) := box12184_0_gram12_run0Rows.map Grid.ofRows
private theorem box12184_0_gram12_run0_eq : (box12184_0_gram11_left.bind (run row12184Orientation.signs 7 0x7580857085b785a787a585708730)) = box12184_0_gram12_run0 := by decide +kernel

private theorem box12184_0_gram12_run : box12184_0_gram11_left.bind (run row12184Orientation.signs 7 0x7580857085b785a787a585708730) = box12184_0_gram12_run0 :=
  box12184_0_gram12_run0_eq

def box12184_0_gram12 : Tree 12 := .close 7 0x7580857085b785a787a585708730
private theorem box12184_0_gram12_checked : box12184_0_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram12_run (by decide +kernel)

private theorem box12184_0_gram13_run : box12184_0_gram11_right.bind (run row12184Orientation.signs 0 0x0) = box12184_0_gram11_right :=
  run_from_zero row12184Orientation.signs 0 box12184_0_gram11_right

private def box12184_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram11_right 0 0 0 5 (180338888924004) false).map Grid.toRows)
private def box12184_0_gram13_left : Option (Grid 12) := box12184_0_gram13_leftRows.map Grid.ofRows
private theorem box12184_0_gram13_left_eq : splitChild? row12184Orientation.signs box12184_0_gram11_right 0 0 0 5 (180338888924004) false = box12184_0_gram13_left := by decide +kernel

private def box12184_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram11_right 0 0 0 5 (180338888924004) true).map Grid.toRows)
private def box12184_0_gram13_right : Option (Grid 12) := box12184_0_gram13_rightRows.map Grid.ofRows
private theorem box12184_0_gram13_right_eq : splitChild? row12184Orientation.signs box12184_0_gram11_right 0 0 0 5 (180338888924004) true = box12184_0_gram13_right := by decide +kernel

private def box12184_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram13_left.bind (run row12184Orientation.signs 32 0xb064b0838073607240b1725187b064b0b170517021707250723071303210b075b18370838173b0736052403187b0b3a5a375b075b07353702170723053203210b3a5b0a5a0753270217072505310))).map Grid.toRows)
private def box12184_0_gram14_run0 : Option (Grid 12) := box12184_0_gram14_run0Rows.map Grid.ofRows
private theorem box12184_0_gram14_run0_eq : (box12184_0_gram13_left.bind (run row12184Orientation.signs 32 0xb064b0838073607240b1725187b064b0b170517021707250723071303210b075b18370838173b0736052403187b0b3a5a375b075b07353702170723053203210b3a5b0a5a0753270217072505310)) = box12184_0_gram14_run0 := by decide +kernel

private def box12184_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram14_run0.bind (run row12184Orientation.signs 7 0xb064b0838073607240b1725187b0))).map Grid.toRows)
private def box12184_0_gram14_run32 : Option (Grid 12) := box12184_0_gram14_run32Rows.map Grid.ofRows
private theorem box12184_0_gram14_run32_eq : (box12184_0_gram14_run0.bind (run row12184Orientation.signs 7 0xb064b0838073607240b1725187b0)) = box12184_0_gram14_run32 := by decide +kernel

private theorem box12184_0_gram14_run : box12184_0_gram13_left.bind (run row12184Orientation.signs 39 0xb064b0838073607240b1725187b064b0b170517021707250723071303210b075b18370838173b0736052403187b0b3a5a375b075b07353702170723053203210b3a5b0a5a0753270217072505310) = box12184_0_gram14_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0xb064b0838073607240b1725187b064b0b170517021707250723071303210b075b18370838173b0736052403187b0b3a5a375b075b07353702170723053203210b3a5b0a5a0753270217072505310 box12184_0_gram14_run0_eq (box12184_0_gram14_run32_eq)

def box12184_0_gram14 : Tree 12 := .close 39 0xb064b0838073607240b1725187b064b0b170517021707250723071303210b075b18370838173b0736052403187b0b3a5a375b075b07353702170723053203210b3a5b0a5a0753270217072505310
private theorem box12184_0_gram14_checked : box12184_0_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram14_run (by decide +kernel)

private def box12184_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram13_right.bind (run row12184Orientation.signs 5 0xb0a55310a075a0525120))).map Grid.toRows)
private def box12184_0_gram15_run0 : Option (Grid 12) := box12184_0_gram15_run0Rows.map Grid.ofRows
private theorem box12184_0_gram15_run0_eq : (box12184_0_gram13_right.bind (run row12184Orientation.signs 5 0xb0a55310a075a0525120)) = box12184_0_gram15_run0 := by decide +kernel

private theorem box12184_0_gram15_run : box12184_0_gram13_right.bind (run row12184Orientation.signs 5 0xb0a55310a075a0525120) = box12184_0_gram15_run0 :=
  box12184_0_gram15_run0_eq

private def box12184_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram15_run0 0 0 0 7 (88111547529221) false).map Grid.toRows)
private def box12184_0_gram15_left : Option (Grid 12) := box12184_0_gram15_leftRows.map Grid.ofRows
private theorem box12184_0_gram15_left_eq : splitChild? row12184Orientation.signs box12184_0_gram15_run0 0 0 0 7 (88111547529221) false = box12184_0_gram15_left := by decide +kernel

private def box12184_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_0_gram15_run0 0 0 0 7 (88111547529221) true).map Grid.toRows)
private def box12184_0_gram15_right : Option (Grid 12) := box12184_0_gram15_rightRows.map Grid.ofRows
private theorem box12184_0_gram15_right_eq : splitChild? row12184Orientation.signs box12184_0_gram15_run0 0 0 0 7 (88111547529221) true = box12184_0_gram15_right := by decide +kernel

private def box12184_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram15_left.bind (run row12184Orientation.signs 9 0x304140b6b075607272515170217072507130))).map Grid.toRows)
private def box12184_0_gram16_run0 : Option (Grid 12) := box12184_0_gram16_run0Rows.map Grid.ofRows
private theorem box12184_0_gram16_run0_eq : (box12184_0_gram15_left.bind (run row12184Orientation.signs 9 0x304140b6b075607272515170217072507130)) = box12184_0_gram16_run0 := by decide +kernel

private theorem box12184_0_gram16_run : box12184_0_gram15_left.bind (run row12184Orientation.signs 9 0x304140b6b075607272515170217072507130) = box12184_0_gram16_run0 :=
  box12184_0_gram16_run0_eq

def box12184_0_gram16 : Tree 12 := .close 9 0x304140b6b075607272515170217072507130
private theorem box12184_0_gram16_checked : box12184_0_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box12184_0_gram16_run (by decide +kernel)

private def box12184_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_0_gram15_right.bind (run row12184Orientation.signs 28 0x217661b461a4b183a67164b06170217081b7a675b375b175b07540a1b3a5b1a5b0a5a175a075615260527251537051702170725087307130))).map Grid.toRows)
private def box12184_0_gram17_run0 : Option (Grid 12) := box12184_0_gram17_run0Rows.map Grid.ofRows
private theorem box12184_0_gram17_run0_eq : (box12184_0_gram15_right.bind (run row12184Orientation.signs 28 0x217661b461a4b183a67164b06170217081b7a675b375b175b07540a1b3a5b1a5b0a5a175a075615260527251537051702170725087307130)) = box12184_0_gram17_run0 := by decide +kernel

private theorem box12184_0_gram17_run : box12184_0_gram15_right.bind (run row12184Orientation.signs 28 0x217661b461a4b183a67164b06170217081b7a675b375b175b07540a1b3a5b1a5b0a5a175a075615260527251537051702170725087307130) = box12184_0_gram17_run0 :=
  box12184_0_gram17_run0_eq

def box12184_0_gram17 : Tree 12 := .close 28 0x217661b461a4b183a67164b06170217081b7a675b375b175b07540a1b3a5b1a5b0a5a175a075615260527251537051702170725087307130
private theorem box12184_0_gram17_checked : box12184_0_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box12184_0_gram17_run (by decide +kernel)

def box12184_0_gram15 : Tree 12 := .split 5 0xb0a55310a075a0525120 0 7 (88111547529221) box12184_0_gram16 box12184_0_gram17
private theorem box12184_0_gram15_checked : box12184_0_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram15_run box12184_0_gram15_left_eq box12184_0_gram15_right_eq box12184_0_gram16_checked box12184_0_gram17_checked

def box12184_0_gram13 : Tree 12 := .split 0 0x0 0 5 (180338888924004) box12184_0_gram14 box12184_0_gram15
private theorem box12184_0_gram13_checked : box12184_0_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram13_run box12184_0_gram13_left_eq box12184_0_gram13_right_eq box12184_0_gram14_checked box12184_0_gram15_checked

def box12184_0_gram11 : Tree 12 := .split 2 0xa0525120 0 7 (64902393225976) box12184_0_gram12 box12184_0_gram13
private theorem box12184_0_gram11_checked : box12184_0_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box12184_0_gram11_run box12184_0_gram11_left_eq box12184_0_gram11_right_eq box12184_0_gram12_checked box12184_0_gram13_checked

def box12184_0_gram7 : Tree 12 := .split 1 0x8730 0 5 (156520458802562) box12184_0_gram8 box12184_0_gram11
theorem box12184_0_gram7_checked : box12184_0_gram7.checkToFrom row12184Orientation.signs (fun _ => false) box12184_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box12184_0_gram7_run box12184_0_gram7_left_eq box12184_0_gram7_right_eq box12184_0_gram8_checked box12184_0_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
