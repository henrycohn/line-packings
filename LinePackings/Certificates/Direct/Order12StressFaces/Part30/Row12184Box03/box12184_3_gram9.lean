module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box03.Bounds

/-! # Gram checks for row 12184 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_3_gram9_run : box12184_3_gram8_left.bind (run row12184Orientation.signs 0 0x0) = box12184_3_gram8_left :=
  run_from_zero row12184Orientation.signs 0 box12184_3_gram8_left

private def box12184_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram8_left 0 0 0 5 (158156286363844) false).map Grid.toRows)
private def box12184_3_gram9_left : Option (Grid 12) := box12184_3_gram9_leftRows.map Grid.ofRows
private theorem box12184_3_gram9_left_eq : splitChild? row12184Orientation.signs box12184_3_gram8_left 0 0 0 5 (158156286363844) false = box12184_3_gram9_left := by decide +kernel

private def box12184_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram8_left 0 0 0 5 (158156286363844) true).map Grid.toRows)
private def box12184_3_gram9_right : Option (Grid 12) := box12184_3_gram9_rightRows.map Grid.ofRows
private theorem box12184_3_gram9_right_eq : splitChild? row12184Orientation.signs box12184_3_gram8_left 0 0 0 5 (158156286363844) true = box12184_3_gram9_right := by decide +kernel

private theorem box12184_3_gram10_run : box12184_3_gram9_left.bind (run row12184Orientation.signs 0 0x0) = box12184_3_gram9_left :=
  run_from_zero row12184Orientation.signs 0 box12184_3_gram9_left

private def box12184_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram9_left 0 0 0 7 (67434296973385) false).map Grid.toRows)
private def box12184_3_gram10_left : Option (Grid 12) := box12184_3_gram10_leftRows.map Grid.ofRows
private theorem box12184_3_gram10_left_eq : splitChild? row12184Orientation.signs box12184_3_gram9_left 0 0 0 7 (67434296973385) false = box12184_3_gram10_left := by decide +kernel

private def box12184_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram9_left 0 0 0 7 (67434296973385) true).map Grid.toRows)
private def box12184_3_gram10_right : Option (Grid 12) := box12184_3_gram10_rightRows.map Grid.ofRows
private theorem box12184_3_gram10_right_eq : splitChild? row12184Orientation.signs box12184_3_gram9_left 0 0 0 7 (67434296973385) true = box12184_3_gram10_right := by decide +kernel

private def box12184_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram10_left.bind (run row12184Orientation.signs 4 0x87b587a585708730))).map Grid.toRows)
private def box12184_3_gram11_run0 : Option (Grid 12) := box12184_3_gram11_run0Rows.map Grid.ofRows
private theorem box12184_3_gram11_run0_eq : (box12184_3_gram10_left.bind (run row12184Orientation.signs 4 0x87b587a585708730)) = box12184_3_gram11_run0 := by decide +kernel

private theorem box12184_3_gram11_run : box12184_3_gram10_left.bind (run row12184Orientation.signs 4 0x87b587a585708730) = box12184_3_gram11_run0 :=
  box12184_3_gram11_run0_eq

def box12184_3_gram11 : Tree 12 := .close 4 0x87b587a585708730
private theorem box12184_3_gram11_checked : box12184_3_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram11_run (by decide +kernel)

private def box12184_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram10_right.bind (run row12184Orientation.signs 32 0x51a7a1838170512087a585a3857021707230321053a887a5857021707230321087a5857021707230321087a5857087a585a3857021707230321053a887a585702170725087307130))).map Grid.toRows)
private def box12184_3_gram12_run0 : Option (Grid 12) := box12184_3_gram12_run0Rows.map Grid.ofRows
private theorem box12184_3_gram12_run0_eq : (box12184_3_gram10_right.bind (run row12184Orientation.signs 32 0x51a7a1838170512087a585a3857021707230321053a887a5857021707230321087a5857021707230321087a5857087a585a3857021707230321053a887a585702170725087307130)) = box12184_3_gram12_run0 := by decide +kernel

private def box12184_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram12_run0.bind (run row12184Orientation.signs 4 0x51a7a18381705120))).map Grid.toRows)
private def box12184_3_gram12_run32 : Option (Grid 12) := box12184_3_gram12_run32Rows.map Grid.ofRows
private theorem box12184_3_gram12_run32_eq : (box12184_3_gram12_run0.bind (run row12184Orientation.signs 4 0x51a7a18381705120)) = box12184_3_gram12_run32 := by decide +kernel

private theorem box12184_3_gram12_run : box12184_3_gram10_right.bind (run row12184Orientation.signs 36 0x51a7a1838170512087a585a3857021707230321053a887a5857021707230321087a5857021707230321087a5857087a585a3857021707230321053a887a585702170725087307130) = box12184_3_gram12_run32 :=
  run_from_eq row12184Orientation.signs 32 4 0x51a7a1838170512087a585a3857021707230321053a887a5857021707230321087a5857021707230321087a5857087a585a3857021707230321053a887a585702170725087307130 box12184_3_gram12_run0_eq (box12184_3_gram12_run32_eq)

private def box12184_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram12_run32 0 0 0 5 (134601616162643) false).map Grid.toRows)
private def box12184_3_gram12_left : Option (Grid 12) := box12184_3_gram12_leftRows.map Grid.ofRows
private theorem box12184_3_gram12_left_eq : splitChild? row12184Orientation.signs box12184_3_gram12_run32 0 0 0 5 (134601616162643) false = box12184_3_gram12_left := by decide +kernel

private def box12184_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram12_run32 0 0 0 5 (134601616162643) true).map Grid.toRows)
private def box12184_3_gram12_right : Option (Grid 12) := box12184_3_gram12_rightRows.map Grid.ofRows
private theorem box12184_3_gram12_right_eq : splitChild? row12184Orientation.signs box12184_3_gram12_run32 0 0 0 5 (134601616162643) true = box12184_3_gram12_right := by decide +kernel

private def box12184_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram12_left.bind (run row12184Orientation.signs 2 0x75305310))).map Grid.toRows)
private def box12184_3_gram13_run0 : Option (Grid 12) := box12184_3_gram13_run0Rows.map Grid.ofRows
private theorem box12184_3_gram13_run0_eq : (box12184_3_gram12_left.bind (run row12184Orientation.signs 2 0x75305310)) = box12184_3_gram13_run0 := by decide +kernel

private theorem box12184_3_gram13_run : box12184_3_gram12_left.bind (run row12184Orientation.signs 2 0x75305310) = box12184_3_gram13_run0 :=
  box12184_3_gram13_run0_eq

def box12184_3_gram13 : Tree 12 := .close 2 0x75305310
private theorem box12184_3_gram13_checked : box12184_3_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram13_run (by decide +kernel)

private def box12184_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram12_right.bind (run row12184Orientation.signs 4 0x3150531051705120))).map Grid.toRows)
private def box12184_3_gram14_run0 : Option (Grid 12) := box12184_3_gram14_run0Rows.map Grid.ofRows
private theorem box12184_3_gram14_run0_eq : (box12184_3_gram12_right.bind (run row12184Orientation.signs 4 0x3150531051705120)) = box12184_3_gram14_run0 := by decide +kernel

private theorem box12184_3_gram14_run : box12184_3_gram12_right.bind (run row12184Orientation.signs 4 0x3150531051705120) = box12184_3_gram14_run0 :=
  box12184_3_gram14_run0_eq

def box12184_3_gram14 : Tree 12 := .close 4 0x3150531051705120
private theorem box12184_3_gram14_checked : box12184_3_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram14_run (by decide +kernel)

def box12184_3_gram12 : Tree 12 := .split 36 0x51a7a1838170512087a585a3857021707230321053a887a5857021707230321087a5857021707230321087a5857087a585a3857021707230321053a887a585702170725087307130 0 5 (134601616162643) box12184_3_gram13 box12184_3_gram14
private theorem box12184_3_gram12_checked : box12184_3_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram12_run box12184_3_gram12_left_eq box12184_3_gram12_right_eq box12184_3_gram13_checked box12184_3_gram14_checked

def box12184_3_gram10 : Tree 12 := .split 0 0x0 0 7 (67434296973385) box12184_3_gram11 box12184_3_gram12
private theorem box12184_3_gram10_checked : box12184_3_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box12184_3_gram10_run box12184_3_gram10_left_eq box12184_3_gram10_right_eq box12184_3_gram11_checked box12184_3_gram12_checked

private def box12184_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram9_right.bind (run row12184Orientation.signs 3 0xa05260525120))).map Grid.toRows)
private def box12184_3_gram15_run0 : Option (Grid 12) := box12184_3_gram15_run0Rows.map Grid.ofRows
private theorem box12184_3_gram15_run0_eq : (box12184_3_gram9_right.bind (run row12184Orientation.signs 3 0xa05260525120)) = box12184_3_gram15_run0 := by decide +kernel

private theorem box12184_3_gram15_run : box12184_3_gram9_right.bind (run row12184Orientation.signs 3 0xa05260525120) = box12184_3_gram15_run0 :=
  box12184_3_gram15_run0_eq

private def box12184_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram15_run0 0 0 0 7 (67434296973385) false).map Grid.toRows)
private def box12184_3_gram15_left : Option (Grid 12) := box12184_3_gram15_leftRows.map Grid.ofRows
private theorem box12184_3_gram15_left_eq : splitChild? row12184Orientation.signs box12184_3_gram15_run0 0 0 0 7 (67434296973385) false = box12184_3_gram15_left := by decide +kernel

private def box12184_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram15_run0 0 0 0 7 (67434296973385) true).map Grid.toRows)
private def box12184_3_gram15_right : Option (Grid 12) := box12184_3_gram15_rightRows.map Grid.ofRows
private theorem box12184_3_gram15_right_eq : splitChild? row12184Orientation.signs box12184_3_gram15_run0 0 0 0 7 (67434296973385) true = box12184_3_gram15_right := by decide +kernel

private def box12184_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram15_left.bind (run row12184Orientation.signs 12 0x8075708387535320321085b785a732702170725087307230))).map Grid.toRows)
private def box12184_3_gram16_run0 : Option (Grid 12) := box12184_3_gram16_run0Rows.map Grid.ofRows
private theorem box12184_3_gram16_run0_eq : (box12184_3_gram15_left.bind (run row12184Orientation.signs 12 0x8075708387535320321085b785a732702170725087307230)) = box12184_3_gram16_run0 := by decide +kernel

private theorem box12184_3_gram16_run : box12184_3_gram15_left.bind (run row12184Orientation.signs 12 0x8075708387535320321085b785a732702170725087307230) = box12184_3_gram16_run0 :=
  box12184_3_gram16_run0_eq

def box12184_3_gram16 : Tree 12 := .close 12 0x8075708387535320321085b785a732702170725087307230
private theorem box12184_3_gram16_checked : box12184_3_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram16_run (by decide +kernel)

private def box12184_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram15_right.bind (run row12184Orientation.signs 7 0x4031217072303210217072507130))).map Grid.toRows)
private def box12184_3_gram17_run0 : Option (Grid 12) := box12184_3_gram17_run0Rows.map Grid.ofRows
private theorem box12184_3_gram17_run0_eq : (box12184_3_gram15_right.bind (run row12184Orientation.signs 7 0x4031217072303210217072507130)) = box12184_3_gram17_run0 := by decide +kernel

private theorem box12184_3_gram17_run : box12184_3_gram15_right.bind (run row12184Orientation.signs 7 0x4031217072303210217072507130) = box12184_3_gram17_run0 :=
  box12184_3_gram17_run0_eq

private def box12184_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram17_run0 0 0 0 5 (181710956565044) false).map Grid.toRows)
private def box12184_3_gram17_left : Option (Grid 12) := box12184_3_gram17_leftRows.map Grid.ofRows
private theorem box12184_3_gram17_left_eq : splitChild? row12184Orientation.signs box12184_3_gram17_run0 0 0 0 5 (181710956565044) false = box12184_3_gram17_left := by decide +kernel

private def box12184_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram17_run0 0 0 0 5 (181710956565044) true).map Grid.toRows)
private def box12184_3_gram17_right : Option (Grid 12) := box12184_3_gram17_rightRows.map Grid.ofRows
private theorem box12184_3_gram17_right_eq : splitChild? row12184Orientation.signs box12184_3_gram17_run0 0 0 0 5 (181710956565044) true = box12184_3_gram17_right := by decide +kernel

private def box12184_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram17_left.bind (run row12184Orientation.signs 32 0x615454a35463617272516370537061705170217072606430713061306520431051b740b66375b175b07560b4b1837083b0736072653240b17251325187b064b0b380b180637053705170217072507230813071303210b375b075b18370838173b0738073403187b0217072304310321040b6b3a5b07553702170723053203210b0a5a07532702170725072303210))).map Grid.toRows)
private def box12184_3_gram18_run0 : Option (Grid 12) := box12184_3_gram18_run0Rows.map Grid.ofRows
private theorem box12184_3_gram18_run0_eq : (box12184_3_gram17_left.bind (run row12184Orientation.signs 32 0x615454a35463617272516370537061705170217072606430713061306520431051b740b66375b175b07560b4b1837083b0736072653240b17251325187b064b0b380b180637053705170217072507230813071303210b375b075b18370838173b0738073403187b0217072304310321040b6b3a5b07553702170723053203210b0a5a07532702170725072303210)) = box12184_3_gram18_run0 := by decide +kernel

private def box12184_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram18_run0.bind (run row12184Orientation.signs 32 0x615454a35463617272516370537061705170217072606430713061306520431051b740b66375b175b07560b4b1837083b0736072653240b17251325187b064b0b380b18063705370517021707250))).map Grid.toRows)
private def box12184_3_gram18_run32 : Option (Grid 12) := box12184_3_gram18_run32Rows.map Grid.ofRows
private theorem box12184_3_gram18_run32_eq : (box12184_3_gram18_run0.bind (run row12184Orientation.signs 32 0x615454a35463617272516370537061705170217072606430713061306520431051b740b66375b175b07560b4b1837083b0736072653240b17251325187b064b0b380b18063705370517021707250)) = box12184_3_gram18_run32 := by decide +kernel

private def box12184_3_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram18_run32.bind (run row12184Orientation.signs 7 0x615454a354636172725163705370))).map Grid.toRows)
private def box12184_3_gram18_run64 : Option (Grid 12) := box12184_3_gram18_run64Rows.map Grid.ofRows
private theorem box12184_3_gram18_run64_eq : (box12184_3_gram18_run32.bind (run row12184Orientation.signs 7 0x615454a354636172725163705370)) = box12184_3_gram18_run64 := by decide +kernel

private theorem box12184_3_gram18_run : box12184_3_gram17_left.bind (run row12184Orientation.signs 71 0x615454a35463617272516370537061705170217072606430713061306520431051b740b66375b175b07560b4b1837083b0736072653240b17251325187b064b0b380b180637053705170217072507230813071303210b375b075b18370838173b0738073403187b0217072304310321040b6b3a5b07553702170723053203210b0a5a07532702170725072303210) = box12184_3_gram18_run64 :=
  run_from_eq row12184Orientation.signs 32 39 0x615454a35463617272516370537061705170217072606430713061306520431051b740b66375b175b07560b4b1837083b0736072653240b17251325187b064b0b380b180637053705170217072507230813071303210b375b075b18370838173b0738073403187b0217072304310321040b6b3a5b07553702170723053203210b0a5a07532702170725072303210 box12184_3_gram18_run0_eq (run_from_eq row12184Orientation.signs 32 7 0x615454a35463617272516370537061705170217072606430713061306520431051b740b66375b175b07560b4b1837083b0736072653240b17251325187b064b0b380b18063705370517021707250 box12184_3_gram18_run32_eq (box12184_3_gram18_run64_eq))

def box12184_3_gram18 : Tree 12 := .close 71 0x615454a35463617272516370537061705170217072606430713061306520431051b740b66375b175b07560b4b1837083b0736072653240b17251325187b064b0b380b180637053705170217072507230813071303210b375b075b18370838173b0738073403187b0217072304310321040b6b3a5b07553702170723053203210b0a5a07532702170725072303210
private theorem box12184_3_gram18_checked : box12184_3_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram18_run (by decide +kernel)

private def box12184_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram17_right.bind (run row12184Orientation.signs 9 0x2170723032102170a0527250723051203210))).map Grid.toRows)
private def box12184_3_gram19_run0 : Option (Grid 12) := box12184_3_gram19_run0Rows.map Grid.ofRows
private theorem box12184_3_gram19_run0_eq : (box12184_3_gram17_right.bind (run row12184Orientation.signs 9 0x2170723032102170a0527250723051203210)) = box12184_3_gram19_run0 := by decide +kernel

private theorem box12184_3_gram19_run : box12184_3_gram17_right.bind (run row12184Orientation.signs 9 0x2170723032102170a0527250723051203210) = box12184_3_gram19_run0 :=
  box12184_3_gram19_run0_eq

private def box12184_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram19_run0 0 0 0 7 (90406185272195) false).map Grid.toRows)
private def box12184_3_gram19_left : Option (Grid 12) := box12184_3_gram19_leftRows.map Grid.ofRows
private theorem box12184_3_gram19_left_eq : splitChild? row12184Orientation.signs box12184_3_gram19_run0 0 0 0 7 (90406185272195) false = box12184_3_gram19_left := by decide +kernel

private def box12184_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_3_gram19_run0 0 0 0 7 (90406185272195) true).map Grid.toRows)
private def box12184_3_gram19_right : Option (Grid 12) := box12184_3_gram19_rightRows.map Grid.ofRows
private theorem box12184_3_gram19_right_eq : splitChild? row12184Orientation.signs box12184_3_gram19_run0 0 0 0 7 (90406185272195) true = box12184_3_gram19_right := by decide +kernel

private def box12184_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram19_left.bind (run row12184Orientation.signs 32 0x217661a4a65364536372653254a172515321432142b063703270217072305320712043104210321040b6b0a5a675b275a175b075a0756072a0526571a2717251425161705170217072507230713061203210))).map Grid.toRows)
private def box12184_3_gram20_run0 : Option (Grid 12) := box12184_3_gram20_run0Rows.map Grid.ofRows
private theorem box12184_3_gram20_run0_eq : (box12184_3_gram19_left.bind (run row12184Orientation.signs 32 0x217661a4a65364536372653254a172515321432142b063703270217072305320712043104210321040b6b0a5a675b275a175b075a0756072a0526571a2717251425161705170217072507230713061203210)) = box12184_3_gram20_run0 := by decide +kernel

private def box12184_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram20_run0.bind (run row12184Orientation.signs 9 0x217661a4a65364536372653254a172515321))).map Grid.toRows)
private def box12184_3_gram20_run32 : Option (Grid 12) := box12184_3_gram20_run32Rows.map Grid.ofRows
private theorem box12184_3_gram20_run32_eq : (box12184_3_gram20_run0.bind (run row12184Orientation.signs 9 0x217661a4a65364536372653254a172515321)) = box12184_3_gram20_run32 := by decide +kernel

private theorem box12184_3_gram20_run : box12184_3_gram19_left.bind (run row12184Orientation.signs 41 0x217661a4a65364536372653254a172515321432142b063703270217072305320712043104210321040b6b0a5a675b275a175b075a0756072a0526571a2717251425161705170217072507230713061203210) = box12184_3_gram20_run32 :=
  run_from_eq row12184Orientation.signs 32 9 0x217661a4a65364536372653254a172515321432142b063703270217072305320712043104210321040b6b0a5a675b275a175b075a0756072a0526571a2717251425161705170217072507230713061203210 box12184_3_gram20_run0_eq (box12184_3_gram20_run32_eq)

def box12184_3_gram20 : Tree 12 := .close 41 0x217661a4a65364536372653254a172515321432142b063703270217072305320712043104210321040b6b0a5a675b275a175b075a0756072a0526571a2717251425161705170217072507230713061203210
private theorem box12184_3_gram20_checked : box12184_3_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box12184_3_gram20_run (by decide +kernel)

private def box12184_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram19_right.bind (run row12184Orientation.signs 32 0x605265716071652161b461a4b18364b0a675b37581736052653240b1a67187b03210a1b7b3a5b175b075637053703270617021707230612053103210b1a5b0a5a075a1838170517021707130))).map Grid.toRows)
private def box12184_3_gram21_run0 : Option (Grid 12) := box12184_3_gram21_run0Rows.map Grid.ofRows
private theorem box12184_3_gram21_run0_eq : (box12184_3_gram19_right.bind (run row12184Orientation.signs 32 0x605265716071652161b461a4b18364b0a675b37581736052653240b1a67187b03210a1b7b3a5b175b075637053703270617021707230612053103210b1a5b0a5a075a1838170517021707130)) = box12184_3_gram21_run0 := by decide +kernel

private def box12184_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_3_gram21_run0.bind (run row12184Orientation.signs 6 0x605265716071652161b461a4))).map Grid.toRows)
private def box12184_3_gram21_run32 : Option (Grid 12) := box12184_3_gram21_run32Rows.map Grid.ofRows
private theorem box12184_3_gram21_run32_eq : (box12184_3_gram21_run0.bind (run row12184Orientation.signs 6 0x605265716071652161b461a4)) = box12184_3_gram21_run32 := by decide +kernel

private theorem box12184_3_gram21_run : box12184_3_gram19_right.bind (run row12184Orientation.signs 38 0x605265716071652161b461a4b18364b0a675b37581736052653240b1a67187b03210a1b7b3a5b175b075637053703270617021707230612053103210b1a5b0a5a075a1838170517021707130) = box12184_3_gram21_run32 :=
  run_from_eq row12184Orientation.signs 32 6 0x605265716071652161b461a4b18364b0a675b37581736052653240b1a67187b03210a1b7b3a5b175b075637053703270617021707230612053103210b1a5b0a5a075a1838170517021707130 box12184_3_gram21_run0_eq (box12184_3_gram21_run32_eq)

def box12184_3_gram21 : Tree 12 := .close 38 0x605265716071652161b461a4b18364b0a675b37581736052653240b1a67187b03210a1b7b3a5b175b075637053703270617021707230612053103210b1a5b0a5a075a1838170517021707130
private theorem box12184_3_gram21_checked : box12184_3_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box12184_3_gram21_run (by decide +kernel)

def box12184_3_gram19 : Tree 12 := .split 9 0x2170723032102170a0527250723051203210 0 7 (90406185272195) box12184_3_gram20 box12184_3_gram21
private theorem box12184_3_gram19_checked : box12184_3_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram19_run box12184_3_gram19_left_eq box12184_3_gram19_right_eq box12184_3_gram20_checked box12184_3_gram21_checked

def box12184_3_gram17 : Tree 12 := .split 7 0x4031217072303210217072507130 0 5 (181710956565044) box12184_3_gram18 box12184_3_gram19
private theorem box12184_3_gram17_checked : box12184_3_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram17_run box12184_3_gram17_left_eq box12184_3_gram17_right_eq box12184_3_gram18_checked box12184_3_gram19_checked

def box12184_3_gram15 : Tree 12 := .split 3 0xa05260525120 0 7 (67434296973385) box12184_3_gram16 box12184_3_gram17
private theorem box12184_3_gram15_checked : box12184_3_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box12184_3_gram15_run box12184_3_gram15_left_eq box12184_3_gram15_right_eq box12184_3_gram16_checked box12184_3_gram17_checked

def box12184_3_gram9 : Tree 12 := .split 0 0x0 0 5 (158156286363844) box12184_3_gram10 box12184_3_gram15
theorem box12184_3_gram9_checked : box12184_3_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box12184_3_gram9_run box12184_3_gram9_left_eq box12184_3_gram9_right_eq box12184_3_gram10_checked box12184_3_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
