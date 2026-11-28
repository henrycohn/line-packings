module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12117_13_start : Option (Grid 12) := box12117_13_startRows.map Grid.ofRows
private theorem box12117_13_start_eq : (some (angleStart row12117Pattern row12117Cuts (208590549928640, 208959985835573))) = box12117_13_start := by decide +kernel

private def box12117_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_start.bind (run row12117Orientation.signs 18 0x2130321081732130321063b774a687b3a7b853b86197b3877496a96487b3b08340315120))).map Grid.toRows)
private def box12117_13_gram0_run0 : Option (Grid 12) := box12117_13_gram0_run0Rows.map Grid.ofRows
private theorem box12117_13_gram0_run0_eq : (box12117_13_start.bind (run row12117Orientation.signs 18 0x2130321081732130321063b774a687b3a7b853b86197b3877496a96487b3b08340315120)) = box12117_13_gram0_run0 := by decide +kernel

private theorem box12117_13_gram0_run : box12117_13_start.bind (run row12117Orientation.signs 18 0x2130321081732130321063b774a687b3a7b853b86197b3877496a96487b3b08340315120) = box12117_13_gram0_run0 :=
  box12117_13_gram0_run0_eq

private def box12117_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram0_run0 0 0 5 11 (-115670774864991) false).map Grid.toRows)
private def box12117_13_gram0_left : Option (Grid 12) := box12117_13_gram0_leftRows.map Grid.ofRows
private theorem box12117_13_gram0_left_eq : splitChild? row12117Orientation.signs box12117_13_gram0_run0 0 0 5 11 (-115670774864991) false = box12117_13_gram0_left := by decide +kernel

private def box12117_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram0_run0 0 0 5 11 (-115670774864991) true).map Grid.toRows)
private def box12117_13_gram0_right : Option (Grid 12) := box12117_13_gram0_rightRows.map Grid.ofRows
private theorem box12117_13_gram0_right_eq : splitChild? row12117Orientation.signs box12117_13_gram0_run0 0 0 5 11 (-115670774864991) true = box12117_13_gram0_right := by decide +kernel

private def box12117_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram0_left.bind (run row12117Orientation.signs 30 0xa7b8b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b575b8b5a8a8b5518354ba87b995b853b872b8b5a8a8b582b5b8a5b495))).map Grid.toRows)
private def box12117_13_gram1_run0 : Option (Grid 12) := box12117_13_gram1_run0Rows.map Grid.ofRows
private theorem box12117_13_gram1_run0_eq : (box12117_13_gram0_left.bind (run row12117Orientation.signs 30 0xa7b8b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b575b8b5a8a8b5518354ba87b995b853b872b8b5a8a8b582b5b8a5b495)) = box12117_13_gram1_run0 := by decide +kernel

private theorem box12117_13_gram1_run : box12117_13_gram0_left.bind (run row12117Orientation.signs 30 0xa7b8b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b575b8b5a8a8b5518354ba87b995b853b872b8b5a8a8b582b5b8a5b495) = box12117_13_gram1_run0 :=
  box12117_13_gram1_run0_eq

private def box12117_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram1_run0 0 0 5 9 (-60179383783117) false).map Grid.toRows)
private def box12117_13_gram1_left : Option (Grid 12) := box12117_13_gram1_leftRows.map Grid.ofRows
private theorem box12117_13_gram1_left_eq : splitChild? row12117Orientation.signs box12117_13_gram1_run0 0 0 5 9 (-60179383783117) false = box12117_13_gram1_left := by decide +kernel

private def box12117_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram1_run0 0 0 5 9 (-60179383783117) true).map Grid.toRows)
private def box12117_13_gram1_right : Option (Grid 12) := box12117_13_gram1_rightRows.map Grid.ofRows
private theorem box12117_13_gram1_right_eq : splitChild? row12117Orientation.signs box12117_13_gram1_run0 0 0 5 9 (-60179383783117) true = box12117_13_gram1_right := by decide +kernel

private def box12117_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram1_left.bind (run row12117Orientation.signs 32 0x10b881b580b5b085b1a451745064b0546054a18351838143504343626452435242714031213074b9a3b863b7429743b542b5b4a542a553b2b37284ba54ba65b974b9a2b87596729692b5b4953285))).map Grid.toRows)
private def box12117_13_gram2_run0 : Option (Grid 12) := box12117_13_gram2_run0Rows.map Grid.ofRows
private theorem box12117_13_gram2_run0_eq : (box12117_13_gram1_left.bind (run row12117Orientation.signs 32 0x10b881b580b5b085b1a451745064b0546054a18351838143504343626452435242714031213074b9a3b863b7429743b542b5b4a542a553b2b37284ba54ba65b974b9a2b87596729692b5b4953285)) = box12117_13_gram2_run0 := by decide +kernel

private def box12117_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram2_run0.bind (run row12117Orientation.signs 7 0x10b881b580b5b085b1a451745064))).map Grid.toRows)
private def box12117_13_gram2_run32 : Option (Grid 12) := box12117_13_gram2_run32Rows.map Grid.ofRows
private theorem box12117_13_gram2_run32_eq : (box12117_13_gram2_run0.bind (run row12117Orientation.signs 7 0x10b881b580b5b085b1a451745064)) = box12117_13_gram2_run32 := by decide +kernel

private theorem box12117_13_gram2_run : box12117_13_gram1_left.bind (run row12117Orientation.signs 39 0x10b881b580b5b085b1a451745064b0546054a18351838143504343626452435242714031213074b9a3b863b7429743b542b5b4a542a553b2b37284ba54ba65b974b9a2b87596729692b5b4953285) = box12117_13_gram2_run32 :=
  run_from_eq row12117Orientation.signs 32 7 0x10b881b580b5b085b1a451745064b0546054a18351838143504343626452435242714031213074b9a3b863b7429743b542b5b4a542a553b2b37284ba54ba65b974b9a2b87596729692b5b4953285 box12117_13_gram2_run0_eq (box12117_13_gram2_run32_eq)

def box12117_13_gram2 : Tree 12 := .close 39 0x10b881b580b5b085b1a451745064b0546054a18351838143504343626452435242714031213074b9a3b863b7429743b542b5b4a542a553b2b37284ba54ba65b974b9a2b87596729692b5b4953285
private theorem box12117_13_gram2_checked : box12117_13_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram2_run (by decide +kernel)

private def box12117_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram1_right.bind (run row12117Orientation.signs 28 0xb197b176b1a57195a175917561a4a1946194517491547541a1975197a9b57495917591a451322130a7b9b5a8a1877596a9b5a8b5a9853285))).map Grid.toRows)
private def box12117_13_gram3_run0 : Option (Grid 12) := box12117_13_gram3_run0Rows.map Grid.ofRows
private theorem box12117_13_gram3_run0_eq : (box12117_13_gram1_right.bind (run row12117Orientation.signs 28 0xb197b176b1a57195a175917561a4a1946194517491547541a1975197a9b57495917591a451322130a7b9b5a8a1877596a9b5a8b5a9853285)) = box12117_13_gram3_run0 := by decide +kernel

private theorem box12117_13_gram3_run : box12117_13_gram1_right.bind (run row12117Orientation.signs 28 0xb197b176b1a57195a175917561a4a1946194517491547541a1975197a9b57495917591a451322130a7b9b5a8a1877596a9b5a8b5a9853285) = box12117_13_gram3_run0 :=
  box12117_13_gram3_run0_eq

def box12117_13_gram3 : Tree 12 := .close 28 0xb197b176b1a57195a175917561a4a1946194517491547541a1975197a9b57495917591a451322130a7b9b5a8a1877596a9b5a8b5a9853285
private theorem box12117_13_gram3_checked : box12117_13_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram3_run (by decide +kernel)

def box12117_13_gram1 : Tree 12 := .split 30 0xa7b8b5a8a8b582b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b5b5a8a8b575b8b5a8a8b5518354ba87b995b853b872b8b5a8a8b582b5b8a5b495 5 9 (-60179383783117) box12117_13_gram2 box12117_13_gram3
private theorem box12117_13_gram1_checked : box12117_13_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram1_run box12117_13_gram1_left_eq box12117_13_gram1_right_eq box12117_13_gram2_checked box12117_13_gram3_checked

private theorem box12117_13_gram4_run : box12117_13_gram0_right.bind (run row12117Orientation.signs 0 0x0) = box12117_13_gram0_right :=
  run_from_zero row12117Orientation.signs 0 box12117_13_gram0_right

private def box12117_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram0_right 0 0 5 9 (-115210183657350) false).map Grid.toRows)
private def box12117_13_gram4_left : Option (Grid 12) := box12117_13_gram4_leftRows.map Grid.ofRows
private theorem box12117_13_gram4_left_eq : splitChild? row12117Orientation.signs box12117_13_gram0_right 0 0 5 9 (-115210183657350) false = box12117_13_gram4_left := by decide +kernel

private def box12117_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram0_right 0 0 5 9 (-115210183657350) true).map Grid.toRows)
private def box12117_13_gram4_right : Option (Grid 12) := box12117_13_gram4_rightRows.map Grid.ofRows
private theorem box12117_13_gram4_right_eq : splitChild? row12117Orientation.signs box12117_13_gram0_right 0 0 5 9 (-115210183657350) true = box12117_13_gram4_right := by decide +kernel

private theorem box12117_13_gram5_run : box12117_13_gram4_left.bind (run row12117Orientation.signs 0 0x0) = box12117_13_gram4_left :=
  run_from_zero row12117Orientation.signs 0 box12117_13_gram4_left

private def box12117_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram4_left 0 0 5 11 (-71676533483660) false).map Grid.toRows)
private def box12117_13_gram5_left : Option (Grid 12) := box12117_13_gram5_leftRows.map Grid.ofRows
private theorem box12117_13_gram5_left_eq : splitChild? row12117Orientation.signs box12117_13_gram4_left 0 0 5 11 (-71676533483660) false = box12117_13_gram5_left := by decide +kernel

private def box12117_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram4_left 0 0 5 11 (-71676533483660) true).map Grid.toRows)
private def box12117_13_gram5_right : Option (Grid 12) := box12117_13_gram5_rightRows.map Grid.ofRows
private theorem box12117_13_gram5_right_eq : splitChild? row12117Orientation.signs box12117_13_gram4_left 0 0 5 11 (-71676533483660) true = box12117_13_gram5_right := by decide +kernel

private def box12117_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495))).map Grid.toRows)
private def box12117_13_gram6_run0 : Option (Grid 12) := box12117_13_gram6_run0Rows.map Grid.ofRows
private theorem box12117_13_gram6_run0_eq : (box12117_13_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495)) = box12117_13_gram6_run0 := by decide +kernel

private theorem box12117_13_gram6_run : box12117_13_gram5_left.bind (run row12117Orientation.signs 10 0x3120219772969174725454ba75b974b992b5b495) = box12117_13_gram6_run0 :=
  box12117_13_gram6_run0_eq

def box12117_13_gram6 : Tree 12 := .close 10 0x3120219772969174725454ba75b974b992b5b495
private theorem box12117_13_gram6_checked : box12117_13_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram6_run (by decide +kernel)

private theorem box12117_13_gram7_run : box12117_13_gram5_right.bind (run row12117Orientation.signs 0 0x0) = box12117_13_gram5_right :=
  run_from_zero row12117Orientation.signs 0 box12117_13_gram5_right

private def box12117_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram5_right 0 0 5 9 (-149972468575961) false).map Grid.toRows)
private def box12117_13_gram7_left : Option (Grid 12) := box12117_13_gram7_leftRows.map Grid.ofRows
private theorem box12117_13_gram7_left_eq : splitChild? row12117Orientation.signs box12117_13_gram5_right 0 0 5 9 (-149972468575961) false = box12117_13_gram7_left := by decide +kernel

private def box12117_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram5_right 0 0 5 9 (-149972468575961) true).map Grid.toRows)
private def box12117_13_gram7_right : Option (Grid 12) := box12117_13_gram7_rightRows.map Grid.ofRows
private theorem box12117_13_gram7_right_eq : splitChild? row12117Orientation.signs box12117_13_gram5_right 0 0 5 9 (-149972468575961) true = box12117_13_gram7_right := by decide +kernel

private def box12117_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram7_left.bind (run row12117Orientation.signs 1 0xa095))).map Grid.toRows)
private def box12117_13_gram8_run0 : Option (Grid 12) := box12117_13_gram8_run0Rows.map Grid.ofRows
private theorem box12117_13_gram8_run0_eq : (box12117_13_gram7_left.bind (run row12117Orientation.signs 1 0xa095)) = box12117_13_gram8_run0 := by decide +kernel

private theorem box12117_13_gram8_run : box12117_13_gram7_left.bind (run row12117Orientation.signs 1 0xa095) = box12117_13_gram8_run0 :=
  box12117_13_gram8_run0_eq

def box12117_13_gram8 : Tree 12 := .close 1 0xa095
private theorem box12117_13_gram8_checked : box12117_13_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram8_run (by decide +kernel)

private theorem box12117_13_gram9_run : box12117_13_gram7_right.bind (run row12117Orientation.signs 0 0x0) = box12117_13_gram7_right :=
  run_from_zero row12117Orientation.signs 0 box12117_13_gram7_right

private def box12117_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram7_right 0 0 5 11 (-49679412792994) false).map Grid.toRows)
private def box12117_13_gram9_left : Option (Grid 12) := box12117_13_gram9_leftRows.map Grid.ofRows
private theorem box12117_13_gram9_left_eq : splitChild? row12117Orientation.signs box12117_13_gram7_right 0 0 5 11 (-49679412792994) false = box12117_13_gram9_left := by decide +kernel

private def box12117_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram7_right 0 0 5 11 (-49679412792994) true).map Grid.toRows)
private def box12117_13_gram9_right : Option (Grid 12) := box12117_13_gram9_rightRows.map Grid.ofRows
private theorem box12117_13_gram9_right_eq : splitChild? row12117Orientation.signs box12117_13_gram7_right 0 0 5 11 (-49679412792994) true = box12117_13_gram9_right := by decide +kernel

private def box12117_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram9_left.bind (run row12117Orientation.signs 26 0x621021b5b1a461a4517454717451603151985497a19761a47594a19461945194917491a4a197a7b975b974b964b954b9a9b5b495))).map Grid.toRows)
private def box12117_13_gram10_run0 : Option (Grid 12) := box12117_13_gram10_run0Rows.map Grid.ofRows
private theorem box12117_13_gram10_run0_eq : (box12117_13_gram9_left.bind (run row12117Orientation.signs 26 0x621021b5b1a461a4517454717451603151985497a19761a47594a19461945194917491a4a197a7b975b974b964b954b9a9b5b495)) = box12117_13_gram10_run0 := by decide +kernel

private theorem box12117_13_gram10_run : box12117_13_gram9_left.bind (run row12117Orientation.signs 26 0x621021b5b1a461a4517454717451603151985497a19761a47594a19461945194917491a4a197a7b975b974b964b954b9a9b5b495) = box12117_13_gram10_run0 :=
  box12117_13_gram10_run0_eq

def box12117_13_gram10 : Tree 12 := .close 26 0x621021b5b1a461a4517454717451603151985497a19761a47594a19461945194917491a4a197a7b975b974b964b954b9a9b5b495
private theorem box12117_13_gram10_checked : box12117_13_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram10_run (by decide +kernel)

private def box12117_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram9_right.bind (run row12117Orientation.signs 25 0x312021b55174519854975197b176b1a461a461945194917475baa7b974b991a4a19791a4a96464b9b4a9a197a7b9a796a9b5))).map Grid.toRows)
private def box12117_13_gram11_run0 : Option (Grid 12) := box12117_13_gram11_run0Rows.map Grid.ofRows
private theorem box12117_13_gram11_run0_eq : (box12117_13_gram9_right.bind (run row12117Orientation.signs 25 0x312021b55174519854975197b176b1a461a461945194917475baa7b974b991a4a19791a4a96464b9b4a9a197a7b9a796a9b5)) = box12117_13_gram11_run0 := by decide +kernel

private theorem box12117_13_gram11_run : box12117_13_gram9_right.bind (run row12117Orientation.signs 25 0x312021b55174519854975197b176b1a461a461945194917475baa7b974b991a4a19791a4a96464b9b4a9a197a7b9a796a9b5) = box12117_13_gram11_run0 :=
  box12117_13_gram11_run0_eq

def box12117_13_gram11 : Tree 12 := .close 25 0x312021b55174519854975197b176b1a461a461945194917475baa7b974b991a4a19791a4a96464b9b4a9a197a7b9a796a9b5
private theorem box12117_13_gram11_checked : box12117_13_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram11_run (by decide +kernel)

def box12117_13_gram9 : Tree 12 := .split 0 0x0 5 11 (-49679412792994) box12117_13_gram10 box12117_13_gram11
private theorem box12117_13_gram9_checked : box12117_13_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram9_run box12117_13_gram9_left_eq box12117_13_gram9_right_eq box12117_13_gram10_checked box12117_13_gram11_checked

def box12117_13_gram7 : Tree 12 := .split 0 0x0 5 9 (-149972468575961) box12117_13_gram8 box12117_13_gram9
private theorem box12117_13_gram7_checked : box12117_13_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram7_run box12117_13_gram7_left_eq box12117_13_gram7_right_eq box12117_13_gram8_checked box12117_13_gram9_checked

def box12117_13_gram5 : Tree 12 := .split 0 0x0 5 11 (-71676533483660) box12117_13_gram6 box12117_13_gram7
private theorem box12117_13_gram5_checked : box12117_13_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram5_run box12117_13_gram5_left_eq box12117_13_gram5_right_eq box12117_13_gram6_checked box12117_13_gram7_checked

private theorem box12117_13_gram12_run : box12117_13_gram4_right.bind (run row12117Orientation.signs 0 0x0) = box12117_13_gram4_right :=
  run_from_zero row12117Orientation.signs 0 box12117_13_gram4_right

private def box12117_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram4_right 0 0 5 11 (-71676533483660) false).map Grid.toRows)
private def box12117_13_gram12_left : Option (Grid 12) := box12117_13_gram12_leftRows.map Grid.ofRows
private theorem box12117_13_gram12_left_eq : splitChild? row12117Orientation.signs box12117_13_gram4_right 0 0 5 11 (-71676533483660) false = box12117_13_gram12_left := by decide +kernel

private def box12117_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram4_right 0 0 5 11 (-71676533483660) true).map Grid.toRows)
private def box12117_13_gram12_right : Option (Grid 12) := box12117_13_gram12_rightRows.map Grid.ofRows
private theorem box12117_13_gram12_right_eq : splitChild? row12117Orientation.signs box12117_13_gram4_right 0 0 5 11 (-71676533483660) true = box12117_13_gram12_right := by decide +kernel

private def box12117_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8))).map Grid.toRows)
private def box12117_13_gram13_run0 : Option (Grid 12) := box12117_13_gram13_run0Rows.map Grid.ofRows
private theorem box12117_13_gram13_run0_eq : (box12117_13_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8)) = box12117_13_gram13_run0 := by decide +kernel

private theorem box12117_13_gram13_run : box12117_13_gram12_left.bind (run row12117Orientation.signs 2 0x75b853b8) = box12117_13_gram13_run0 :=
  box12117_13_gram13_run0_eq

private def box12117_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram13_run0 0 0 5 9 (-71446237879839) false).map Grid.toRows)
private def box12117_13_gram13_left : Option (Grid 12) := box12117_13_gram13_leftRows.map Grid.ofRows
private theorem box12117_13_gram13_left_eq : splitChild? row12117Orientation.signs box12117_13_gram13_run0 0 0 5 9 (-71446237879839) false = box12117_13_gram13_left := by decide +kernel

private def box12117_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram13_run0 0 0 5 9 (-71446237879839) true).map Grid.toRows)
private def box12117_13_gram13_right : Option (Grid 12) := box12117_13_gram13_rightRows.map Grid.ofRows
private theorem box12117_13_gram13_right_eq : splitChild? row12117Orientation.signs box12117_13_gram13_run0 0 0 5 9 (-71446237879839) true = box12117_13_gram13_right := by decide +kernel

private def box12117_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram13_left.bind (run row12117Orientation.signs 2 0x54bab495))).map Grid.toRows)
private def box12117_13_gram14_run0 : Option (Grid 12) := box12117_13_gram14_run0Rows.map Grid.ofRows
private theorem box12117_13_gram14_run0_eq : (box12117_13_gram13_left.bind (run row12117Orientation.signs 2 0x54bab495)) = box12117_13_gram14_run0 := by decide +kernel

private theorem box12117_13_gram14_run : box12117_13_gram13_left.bind (run row12117Orientation.signs 2 0x54bab495) = box12117_13_gram14_run0 :=
  box12117_13_gram14_run0_eq

private def box12117_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram14_run0 0 0 5 11 (-93673654174326) false).map Grid.toRows)
private def box12117_13_gram14_left : Option (Grid 12) := box12117_13_gram14_leftRows.map Grid.ofRows
private theorem box12117_13_gram14_left_eq : splitChild? row12117Orientation.signs box12117_13_gram14_run0 0 0 5 11 (-93673654174326) false = box12117_13_gram14_left := by decide +kernel

private def box12117_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram14_run0 0 0 5 11 (-93673654174326) true).map Grid.toRows)
private def box12117_13_gram14_right : Option (Grid 12) := box12117_13_gram14_rightRows.map Grid.ofRows
private theorem box12117_13_gram14_right_eq : splitChild? row12117Orientation.signs box12117_13_gram14_run0 0 0 5 11 (-93673654174326) true = box12117_13_gram14_right := by decide +kernel

private def box12117_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram14_left.bind (run row12117Orientation.signs 8 0x7296728554ba75b974b992b582b5b495))).map Grid.toRows)
private def box12117_13_gram15_run0 : Option (Grid 12) := box12117_13_gram15_run0Rows.map Grid.ofRows
private theorem box12117_13_gram15_run0_eq : (box12117_13_gram14_left.bind (run row12117Orientation.signs 8 0x7296728554ba75b974b992b582b5b495)) = box12117_13_gram15_run0 := by decide +kernel

private theorem box12117_13_gram15_run : box12117_13_gram14_left.bind (run row12117Orientation.signs 8 0x7296728554ba75b974b992b582b5b495) = box12117_13_gram15_run0 :=
  box12117_13_gram15_run0_eq

private def box12117_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram15_run0 0 0 5 9 (-93328210768595) false).map Grid.toRows)
private def box12117_13_gram15_left : Option (Grid 12) := box12117_13_gram15_leftRows.map Grid.ofRows
private theorem box12117_13_gram15_left_eq : splitChild? row12117Orientation.signs box12117_13_gram15_run0 0 0 5 9 (-93328210768595) false = box12117_13_gram15_left := by decide +kernel

private def box12117_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram15_run0 0 0 5 9 (-93328210768595) true).map Grid.toRows)
private def box12117_13_gram15_right : Option (Grid 12) := box12117_13_gram15_rightRows.map Grid.ofRows
private theorem box12117_13_gram15_right_eq : splitChild? row12117Orientation.signs box12117_13_gram15_run0 0 0 5 9 (-93328210768595) true = box12117_13_gram15_right := by decide +kernel

private def box12117_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495))).map Grid.toRows)
private def box12117_13_gram16_run0 : Option (Grid 12) := box12117_13_gram16_run0Rows.map Grid.ofRows
private theorem box12117_13_gram16_run0_eq : (box12117_13_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495)) = box12117_13_gram16_run0 := by decide +kernel

private theorem box12117_13_gram16_run : box12117_13_gram15_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495) = box12117_13_gram16_run0 :=
  box12117_13_gram16_run0_eq

def box12117_13_gram16 : Tree 12 := .close 7 0x31202197917474b9729692b5b495
private theorem box12117_13_gram16_checked : box12117_13_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram16_run (by decide +kernel)

private def box12117_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram15_right.bind (run row12117Orientation.signs 3 0x75b965b97596))).map Grid.toRows)
private def box12117_13_gram17_run0 : Option (Grid 12) := box12117_13_gram17_run0Rows.map Grid.ofRows
private theorem box12117_13_gram17_run0_eq : (box12117_13_gram15_right.bind (run row12117Orientation.signs 3 0x75b965b97596)) = box12117_13_gram17_run0 := by decide +kernel

private theorem box12117_13_gram17_run : box12117_13_gram15_right.bind (run row12117Orientation.signs 3 0x75b965b97596) = box12117_13_gram17_run0 :=
  box12117_13_gram17_run0_eq

private def box12117_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram17_run0 0 0 5 11 (-104672214519659) false).map Grid.toRows)
private def box12117_13_gram17_left : Option (Grid 12) := box12117_13_gram17_leftRows.map Grid.ofRows
private theorem box12117_13_gram17_left_eq : splitChild? row12117Orientation.signs box12117_13_gram17_run0 0 0 5 11 (-104672214519659) false = box12117_13_gram17_left := by decide +kernel

private def box12117_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram17_run0 0 0 5 11 (-104672214519659) true).map Grid.toRows)
private def box12117_13_gram17_right : Option (Grid 12) := box12117_13_gram17_rightRows.map Grid.ofRows
private theorem box12117_13_gram17_right_eq : splitChild? row12117Orientation.signs box12117_13_gram17_run0 0 0 5 11 (-104672214519659) true = box12117_13_gram17_right := by decide +kernel

private def box12117_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram17_left.bind (run row12117Orientation.signs 32 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964605454ba75b965b974b964b953b850b8a1977296a9b5a7b592b582b5b8a5b495))).map Grid.toRows)
private def box12117_13_gram18_run0 : Option (Grid 12) := box12117_13_gram18_run0Rows.map Grid.ofRows
private theorem box12117_13_gram18_run0_eq : (box12117_13_gram17_left.bind (run row12117Orientation.signs 32 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964605454ba75b965b974b964b953b850b8a1977296a9b5a7b592b582b5b8a5b495)) = box12117_13_gram18_run0 := by decide +kernel

private def box12117_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram18_run0.bind (run row12117Orientation.signs 1 0x6031))).map Grid.toRows)
private def box12117_13_gram18_run32 : Option (Grid 12) := box12117_13_gram18_run32Rows.map Grid.ofRows
private theorem box12117_13_gram18_run32_eq : (box12117_13_gram18_run0.bind (run row12117Orientation.signs 1 0x6031)) = box12117_13_gram18_run32 := by decide +kernel

private theorem box12117_13_gram18_run : box12117_13_gram17_left.bind (run row12117Orientation.signs 33 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964605454ba75b965b974b964b953b850b8a1977296a9b5a7b592b582b5b8a5b495) = box12117_13_gram18_run32 :=
  run_from_eq row12117Orientation.signs 32 1 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964605454ba75b965b974b964b953b850b8a1977296a9b5a7b592b582b5b8a5b495 box12117_13_gram18_run0_eq (box12117_13_gram18_run32_eq)

def box12117_13_gram18 : Tree 12 := .close 33 0x6031632121306120321063b7219761a461949174b3722130a197a7b5328591a4a964605454ba75b965b974b964b953b850b8a1977296a9b5a7b592b582b5b8a5b495
private theorem box12117_13_gram18_checked : box12117_13_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram18_run (by decide +kernel)

private def box12117_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram17_right.bind (run row12117Orientation.signs 30 0x612021b5b1a461a460544051213032105198b197a1972197b17661a46194917451745197b1a491a451a4a19791a4a19791a4a197a7b575b950b8a9b5))).map Grid.toRows)
private def box12117_13_gram19_run0 : Option (Grid 12) := box12117_13_gram19_run0Rows.map Grid.ofRows
private theorem box12117_13_gram19_run0_eq : (box12117_13_gram17_right.bind (run row12117Orientation.signs 30 0x612021b5b1a461a460544051213032105198b197a1972197b17661a46194917451745197b1a491a451a4a19791a4a19791a4a197a7b575b950b8a9b5)) = box12117_13_gram19_run0 := by decide +kernel

private theorem box12117_13_gram19_run : box12117_13_gram17_right.bind (run row12117Orientation.signs 30 0x612021b5b1a461a460544051213032105198b197a1972197b17661a46194917451745197b1a491a451a4a19791a4a19791a4a197a7b575b950b8a9b5) = box12117_13_gram19_run0 :=
  box12117_13_gram19_run0_eq

def box12117_13_gram19 : Tree 12 := .close 30 0x612021b5b1a461a460544051213032105198b197a1972197b17661a46194917451745197b1a491a451a4a19791a4a19791a4a197a7b575b950b8a9b5
private theorem box12117_13_gram19_checked : box12117_13_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram19_run (by decide +kernel)

def box12117_13_gram17 : Tree 12 := .split 3 0x75b965b97596 5 11 (-104672214519659) box12117_13_gram18 box12117_13_gram19
private theorem box12117_13_gram17_checked : box12117_13_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram17_run box12117_13_gram17_left_eq box12117_13_gram17_right_eq box12117_13_gram18_checked box12117_13_gram19_checked

def box12117_13_gram15 : Tree 12 := .split 8 0x7296728554ba75b974b992b582b5b495 5 9 (-93328210768595) box12117_13_gram16 box12117_13_gram17
private theorem box12117_13_gram15_checked : box12117_13_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram15_run box12117_13_gram15_left_eq box12117_13_gram15_right_eq box12117_13_gram16_checked box12117_13_gram17_checked

private theorem box12117_13_gram20_run : box12117_13_gram14_right.bind (run row12117Orientation.signs 0 0x0) = box12117_13_gram14_right :=
  run_from_zero row12117Orientation.signs 0 box12117_13_gram14_right

private def box12117_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram14_right 0 0 5 9 (-93328210768595) false).map Grid.toRows)
private def box12117_13_gram20_left : Option (Grid 12) := box12117_13_gram20_leftRows.map Grid.ofRows
private theorem box12117_13_gram20_left_eq : splitChild? row12117Orientation.signs box12117_13_gram14_right 0 0 5 9 (-93328210768595) false = box12117_13_gram20_left := by decide +kernel

private def box12117_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram14_right 0 0 5 9 (-93328210768595) true).map Grid.toRows)
private def box12117_13_gram20_right : Option (Grid 12) := box12117_13_gram20_rightRows.map Grid.ofRows
private theorem box12117_13_gram20_right_eq : splitChild? row12117Orientation.signs box12117_13_gram14_right 0 0 5 9 (-93328210768595) true = box12117_13_gram20_right := by decide +kernel

private def box12117_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram20_left.bind (run row12117Orientation.signs 11 0xa7b9729672b5a96475b974b964b9a796a9b592b5b495))).map Grid.toRows)
private def box12117_13_gram21_run0 : Option (Grid 12) := box12117_13_gram21_run0Rows.map Grid.ofRows
private theorem box12117_13_gram21_run0_eq : (box12117_13_gram20_left.bind (run row12117Orientation.signs 11 0xa7b9729672b5a96475b974b964b9a796a9b592b5b495)) = box12117_13_gram21_run0 := by decide +kernel

private theorem box12117_13_gram21_run : box12117_13_gram20_left.bind (run row12117Orientation.signs 11 0xa7b9729672b5a96475b974b964b9a796a9b592b5b495) = box12117_13_gram21_run0 :=
  box12117_13_gram21_run0_eq

private def box12117_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram21_run0 0 0 5 11 (-82675093828993) false).map Grid.toRows)
private def box12117_13_gram21_left : Option (Grid 12) := box12117_13_gram21_leftRows.map Grid.ofRows
private theorem box12117_13_gram21_left_eq : splitChild? row12117Orientation.signs box12117_13_gram21_run0 0 0 5 11 (-82675093828993) false = box12117_13_gram21_left := by decide +kernel

private def box12117_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram21_run0 0 0 5 11 (-82675093828993) true).map Grid.toRows)
private def box12117_13_gram21_right : Option (Grid 12) := box12117_13_gram21_rightRows.map Grid.ofRows
private theorem box12117_13_gram21_right_eq : splitChild? row12117Orientation.signs box12117_13_gram21_run0 0 0 5 11 (-82675093828993) true = box12117_13_gram21_right := by decide +kernel

private def box12117_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram21_left.bind (run row12117Orientation.signs 21 0xb273b37272919271b321213032102197b1a4a194917491a4a96474b964b9a197a7967296a9b592b5b495))).map Grid.toRows)
private def box12117_13_gram22_run0 : Option (Grid 12) := box12117_13_gram22_run0Rows.map Grid.ofRows
private theorem box12117_13_gram22_run0_eq : (box12117_13_gram21_left.bind (run row12117Orientation.signs 21 0xb273b37272919271b321213032102197b1a4a194917491a4a96474b964b9a197a7967296a9b592b5b495)) = box12117_13_gram22_run0 := by decide +kernel

private theorem box12117_13_gram22_run : box12117_13_gram21_left.bind (run row12117Orientation.signs 21 0xb273b37272919271b321213032102197b1a4a194917491a4a96474b964b9a197a7967296a9b592b5b495) = box12117_13_gram22_run0 :=
  box12117_13_gram22_run0_eq

def box12117_13_gram22 : Tree 12 := .close 21 0xb273b37272919271b321213032102197b1a4a194917491a4a96474b964b9a197a7967296a9b592b5b495
private theorem box12117_13_gram22_checked : box12117_13_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram22_run (by decide +kernel)

private def box12117_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram21_right.bind (run row12117Orientation.signs 29 0x612021b5b1a461a4517460326371213032105198a19751972197b176b1a461a4619451949174a19791a4a19791a4a197759691a4a7b9a197a9b5))).map Grid.toRows)
private def box12117_13_gram23_run0 : Option (Grid 12) := box12117_13_gram23_run0Rows.map Grid.ofRows
private theorem box12117_13_gram23_run0_eq : (box12117_13_gram21_right.bind (run row12117Orientation.signs 29 0x612021b5b1a461a4517460326371213032105198a19751972197b176b1a461a4619451949174a19791a4a19791a4a197759691a4a7b9a197a9b5)) = box12117_13_gram23_run0 := by decide +kernel

private theorem box12117_13_gram23_run : box12117_13_gram21_right.bind (run row12117Orientation.signs 29 0x612021b5b1a461a4517460326371213032105198a19751972197b176b1a461a4619451949174a19791a4a19791a4a197759691a4a7b9a197a9b5) = box12117_13_gram23_run0 :=
  box12117_13_gram23_run0_eq

def box12117_13_gram23 : Tree 12 := .close 29 0x612021b5b1a461a4517460326371213032105198a19751972197b176b1a461a4619451949174a19791a4a19791a4a197759691a4a7b9a197a9b5
private theorem box12117_13_gram23_checked : box12117_13_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram23_run (by decide +kernel)

def box12117_13_gram21 : Tree 12 := .split 11 0xa7b9729672b5a96475b974b964b9a796a9b592b5b495 5 11 (-82675093828993) box12117_13_gram22 box12117_13_gram23
private theorem box12117_13_gram21_checked : box12117_13_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram21_run box12117_13_gram21_left_eq box12117_13_gram21_right_eq box12117_13_gram22_checked box12117_13_gram23_checked

private def box12117_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596))).map Grid.toRows)
private def box12117_13_gram24_run0 : Option (Grid 12) := box12117_13_gram24_run0Rows.map Grid.ofRows
private theorem box12117_13_gram24_run0_eq : (box12117_13_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596)) = box12117_13_gram24_run0 := by decide +kernel

private theorem box12117_13_gram24_run : box12117_13_gram20_right.bind (run row12117Orientation.signs 3 0x749575b97596) = box12117_13_gram24_run0 :=
  box12117_13_gram24_run0_eq

private def box12117_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram24_run0 0 0 5 11 (-82675093828993) false).map Grid.toRows)
private def box12117_13_gram24_left : Option (Grid 12) := box12117_13_gram24_leftRows.map Grid.ofRows
private theorem box12117_13_gram24_left_eq : splitChild? row12117Orientation.signs box12117_13_gram24_run0 0 0 5 11 (-82675093828993) false = box12117_13_gram24_left := by decide +kernel

private def box12117_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram24_run0 0 0 5 11 (-82675093828993) true).map Grid.toRows)
private def box12117_13_gram24_right : Option (Grid 12) := box12117_13_gram24_rightRows.map Grid.ofRows
private theorem box12117_13_gram24_right_eq : splitChild? row12117Orientation.signs box12117_13_gram24_run0 0 0 5 11 (-82675093828993) true = box12117_13_gram24_right := by decide +kernel

private def box12117_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram24_left.bind (run row12117Orientation.signs 26 0x603163212130321021b6b17661a46194615251b8a197b1a491a45174a197519791a451a454ba65b974b9a197a9b5a7b5b895b495))).map Grid.toRows)
private def box12117_13_gram25_run0 : Option (Grid 12) := box12117_13_gram25_run0Rows.map Grid.ofRows
private theorem box12117_13_gram25_run0_eq : (box12117_13_gram24_left.bind (run row12117Orientation.signs 26 0x603163212130321021b6b17661a46194615251b8a197b1a491a45174a197519791a451a454ba65b974b9a197a9b5a7b5b895b495)) = box12117_13_gram25_run0 := by decide +kernel

private theorem box12117_13_gram25_run : box12117_13_gram24_left.bind (run row12117Orientation.signs 26 0x603163212130321021b6b17661a46194615251b8a197b1a491a45174a197519791a451a454ba65b974b9a197a9b5a7b5b895b495) = box12117_13_gram25_run0 :=
  box12117_13_gram25_run0_eq

def box12117_13_gram25 : Tree 12 := .close 26 0x603163212130321021b6b17661a46194615251b8a197b1a491a45174a197519791a451a454ba65b974b9a197a9b5a7b5b895b495
private theorem box12117_13_gram25_checked : box12117_13_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram25_run (by decide +kernel)

private def box12117_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram24_right.bind (run row12117Orientation.signs 29 0x41b991b791a7b197a197a9b5a7b5b175b1a491a4a19451747541b1a8a1975197a976a7b5917591a451a4517375b953b8a197a9b5a8b5a7b5b895))).map Grid.toRows)
private def box12117_13_gram26_run0 : Option (Grid 12) := box12117_13_gram26_run0Rows.map Grid.ofRows
private theorem box12117_13_gram26_run0_eq : (box12117_13_gram24_right.bind (run row12117Orientation.signs 29 0x41b991b791a7b197a197a9b5a7b5b175b1a491a4a19451747541b1a8a1975197a976a7b5917591a451a4517375b953b8a197a9b5a8b5a7b5b895)) = box12117_13_gram26_run0 := by decide +kernel

private theorem box12117_13_gram26_run : box12117_13_gram24_right.bind (run row12117Orientation.signs 29 0x41b991b791a7b197a197a9b5a7b5b175b1a491a4a19451747541b1a8a1975197a976a7b5917591a451a4517375b953b8a197a9b5a8b5a7b5b895) = box12117_13_gram26_run0 :=
  box12117_13_gram26_run0_eq

def box12117_13_gram26 : Tree 12 := .close 29 0x41b991b791a7b197a197a9b5a7b5b175b1a491a4a19451747541b1a8a1975197a976a7b5917591a451a4517375b953b8a197a9b5a8b5a7b5b895
private theorem box12117_13_gram26_checked : box12117_13_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram26_run (by decide +kernel)

def box12117_13_gram24 : Tree 12 := .split 3 0x749575b97596 5 11 (-82675093828993) box12117_13_gram25 box12117_13_gram26
private theorem box12117_13_gram24_checked : box12117_13_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram24_run box12117_13_gram24_left_eq box12117_13_gram24_right_eq box12117_13_gram25_checked box12117_13_gram26_checked

def box12117_13_gram20 : Tree 12 := .split 0 0x0 5 9 (-93328210768595) box12117_13_gram21 box12117_13_gram24
private theorem box12117_13_gram20_checked : box12117_13_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram20_run box12117_13_gram20_left_eq box12117_13_gram20_right_eq box12117_13_gram21_checked box12117_13_gram24_checked

def box12117_13_gram14 : Tree 12 := .split 2 0x54bab495 5 11 (-93673654174326) box12117_13_gram15 box12117_13_gram20
private theorem box12117_13_gram14_checked : box12117_13_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram14_run box12117_13_gram14_left_eq box12117_13_gram14_right_eq box12117_13_gram15_checked box12117_13_gram20_checked

private def box12117_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram13_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_13_gram27_run0 : Option (Grid 12) := box12117_13_gram27_run0Rows.map Grid.ofRows
private theorem box12117_13_gram27_run0_eq : (box12117_13_gram13_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_13_gram27_run0 := by decide +kernel

private theorem box12117_13_gram27_run : box12117_13_gram13_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_13_gram27_run0 :=
  box12117_13_gram27_run0_eq

private def box12117_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram27_run0 0 0 5 11 (-93673654174326) false).map Grid.toRows)
private def box12117_13_gram27_left : Option (Grid 12) := box12117_13_gram27_leftRows.map Grid.ofRows
private theorem box12117_13_gram27_left_eq : splitChild? row12117Orientation.signs box12117_13_gram27_run0 0 0 5 11 (-93673654174326) false = box12117_13_gram27_left := by decide +kernel

private def box12117_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram27_run0 0 0 5 11 (-93673654174326) true).map Grid.toRows)
private def box12117_13_gram27_right : Option (Grid 12) := box12117_13_gram27_rightRows.map Grid.ofRows
private theorem box12117_13_gram27_right_eq : splitChild? row12117Orientation.signs box12117_13_gram27_run0 0 0 5 11 (-93673654174326) true = box12117_13_gram27_right := by decide +kernel

private def box12117_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram27_left.bind (run row12117Orientation.signs 3 0x53b8a8b5b8a5))).map Grid.toRows)
private def box12117_13_gram28_run0 : Option (Grid 12) := box12117_13_gram28_run0Rows.map Grid.ofRows
private theorem box12117_13_gram28_run0_eq : (box12117_13_gram27_left.bind (run row12117Orientation.signs 3 0x53b8a8b5b8a5)) = box12117_13_gram28_run0 := by decide +kernel

private theorem box12117_13_gram28_run : box12117_13_gram27_left.bind (run row12117Orientation.signs 3 0x53b8a8b5b8a5) = box12117_13_gram28_run0 :=
  box12117_13_gram28_run0_eq

private def box12117_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram28_run0 0 0 5 9 (-49564264991084) false).map Grid.toRows)
private def box12117_13_gram28_left : Option (Grid 12) := box12117_13_gram28_leftRows.map Grid.ofRows
private theorem box12117_13_gram28_left_eq : splitChild? row12117Orientation.signs box12117_13_gram28_run0 0 0 5 9 (-49564264991084) false = box12117_13_gram28_left := by decide +kernel

private def box12117_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram28_run0 0 0 5 9 (-49564264991084) true).map Grid.toRows)
private def box12117_13_gram28_right : Option (Grid 12) := box12117_13_gram28_rightRows.map Grid.ofRows
private theorem box12117_13_gram28_right_eq : splitChild? row12117Orientation.signs box12117_13_gram28_run0 0 0 5 9 (-49564264991084) true = box12117_13_gram28_right := by decide +kernel

private def box12117_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram28_left.bind (run row12117Orientation.signs 2 0x54bab495))).map Grid.toRows)
private def box12117_13_gram29_run0 : Option (Grid 12) := box12117_13_gram29_run0Rows.map Grid.ofRows
private theorem box12117_13_gram29_run0_eq : (box12117_13_gram28_left.bind (run row12117Orientation.signs 2 0x54bab495)) = box12117_13_gram29_run0 := by decide +kernel

private theorem box12117_13_gram29_run : box12117_13_gram28_left.bind (run row12117Orientation.signs 2 0x54bab495) = box12117_13_gram29_run0 :=
  box12117_13_gram29_run0_eq

private def box12117_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram29_run0 0 0 5 11 (-104672214519659) false).map Grid.toRows)
private def box12117_13_gram29_left : Option (Grid 12) := box12117_13_gram29_leftRows.map Grid.ofRows
private theorem box12117_13_gram29_left_eq : splitChild? row12117Orientation.signs box12117_13_gram29_run0 0 0 5 11 (-104672214519659) false = box12117_13_gram29_left := by decide +kernel

private def box12117_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram29_run0 0 0 5 11 (-104672214519659) true).map Grid.toRows)
private def box12117_13_gram29_right : Option (Grid 12) := box12117_13_gram29_rightRows.map Grid.ofRows
private theorem box12117_13_gram29_right_eq : splitChild? row12117Orientation.signs box12117_13_gram29_run0 0 0 5 11 (-104672214519659) true = box12117_13_gram29_right := by decide +kernel

private def box12117_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram29_left.bind (run row12117Orientation.signs 26 0x40959085406590645064605440515041503164b951985197b49591a4a197a187a9b5a7b5a98554ba75b965b953b8a8b5b8a5b495))).map Grid.toRows)
private def box12117_13_gram30_run0 : Option (Grid 12) := box12117_13_gram30_run0Rows.map Grid.ofRows
private theorem box12117_13_gram30_run0_eq : (box12117_13_gram29_left.bind (run row12117Orientation.signs 26 0x40959085406590645064605440515041503164b951985197b49591a4a197a187a9b5a7b5a98554ba75b965b953b8a8b5b8a5b495)) = box12117_13_gram30_run0 := by decide +kernel

private theorem box12117_13_gram30_run : box12117_13_gram29_left.bind (run row12117Orientation.signs 26 0x40959085406590645064605440515041503164b951985197b49591a4a197a187a9b5a7b5a98554ba75b965b953b8a8b5b8a5b495) = box12117_13_gram30_run0 :=
  box12117_13_gram30_run0_eq

def box12117_13_gram30 : Tree 12 := .close 26 0x40959085406590645064605440515041503164b951985197b49591a4a197a187a9b5a7b5a98554ba75b965b953b8a8b5b8a5b495
private theorem box12117_13_gram30_checked : box12117_13_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram30_run (by decide +kernel)

private def box12117_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram29_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495))).map Grid.toRows)
private def box12117_13_gram31_run0 : Option (Grid 12) := box12117_13_gram31_run0Rows.map Grid.ofRows
private theorem box12117_13_gram31_run0_eq : (box12117_13_gram29_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495)) = box12117_13_gram31_run0 := by decide +kernel

private theorem box12117_13_gram31_run : box12117_13_gram29_right.bind (run row12117Orientation.signs 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495) = box12117_13_gram31_run0 :=
  box12117_13_gram31_run0_eq

def box12117_13_gram31 : Tree 12 := .close 15 0x917591a451a4a194a197a187a9b5a7b587b59175a964517375b964b9b495
private theorem box12117_13_gram31_checked : box12117_13_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram31_run (by decide +kernel)

def box12117_13_gram29 : Tree 12 := .split 2 0x54bab495 5 11 (-104672214519659) box12117_13_gram30 box12117_13_gram31
private theorem box12117_13_gram29_checked : box12117_13_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram29_run box12117_13_gram29_left_eq box12117_13_gram29_right_eq box12117_13_gram30_checked box12117_13_gram31_checked

private def box12117_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram28_right.bind (run row12117Orientation.signs 15 0x519881a751a7519791a4a194a187a976a7b5879591755183517375b97598))).map Grid.toRows)
private def box12117_13_gram32_run0 : Option (Grid 12) := box12117_13_gram32_run0Rows.map Grid.ofRows
private theorem box12117_13_gram32_run0_eq : (box12117_13_gram28_right.bind (run row12117Orientation.signs 15 0x519881a751a7519791a4a194a187a976a7b5879591755183517375b97598)) = box12117_13_gram32_run0 := by decide +kernel

private theorem box12117_13_gram32_run : box12117_13_gram28_right.bind (run row12117Orientation.signs 15 0x519881a751a7519791a4a194a187a976a7b5879591755183517375b97598) = box12117_13_gram32_run0 :=
  box12117_13_gram32_run0_eq

def box12117_13_gram32 : Tree 12 := .close 15 0x519881a751a7519791a4a194a187a976a7b5879591755183517375b97598
private theorem box12117_13_gram32_checked : box12117_13_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram32_run (by decide +kernel)

def box12117_13_gram28 : Tree 12 := .split 3 0x53b8a8b5b8a5 5 9 (-49564264991084) box12117_13_gram29 box12117_13_gram32
private theorem box12117_13_gram28_checked : box12117_13_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram28_run box12117_13_gram28_left_eq box12117_13_gram28_right_eq box12117_13_gram29_checked box12117_13_gram32_checked

private def box12117_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram27_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5))).map Grid.toRows)
private def box12117_13_gram33_run0 : Option (Grid 12) := box12117_13_gram33_run0Rows.map Grid.ofRows
private theorem box12117_13_gram33_run0_eq : (box12117_13_gram27_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5)) = box12117_13_gram33_run0 := by decide +kernel

private theorem box12117_13_gram33_run : box12117_13_gram27_right.bind (run row12117Orientation.signs 4 0xa7b5517375b9a8b5) = box12117_13_gram33_run0 :=
  box12117_13_gram33_run0_eq

private def box12117_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram33_run0 0 0 5 9 (-49564264991084) false).map Grid.toRows)
private def box12117_13_gram33_left : Option (Grid 12) := box12117_13_gram33_leftRows.map Grid.ofRows
private theorem box12117_13_gram33_left_eq : splitChild? row12117Orientation.signs box12117_13_gram33_run0 0 0 5 9 (-49564264991084) false = box12117_13_gram33_left := by decide +kernel

private def box12117_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram33_run0 0 0 5 9 (-49564264991084) true).map Grid.toRows)
private def box12117_13_gram33_right : Option (Grid 12) := box12117_13_gram33_rightRows.map Grid.ofRows
private theorem box12117_13_gram33_right_eq : splitChild? row12117Orientation.signs box12117_13_gram33_run0 0 0 5 9 (-49564264991084) true = box12117_13_gram33_right := by decide +kernel

private def box12117_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram33_left.bind (run row12117Orientation.signs 8 0xa19461979175518381738795517375b9))).map Grid.toRows)
private def box12117_13_gram34_run0 : Option (Grid 12) := box12117_13_gram34_run0Rows.map Grid.ofRows
private theorem box12117_13_gram34_run0_eq : (box12117_13_gram33_left.bind (run row12117Orientation.signs 8 0xa19461979175518381738795517375b9)) = box12117_13_gram34_run0 := by decide +kernel

private theorem box12117_13_gram34_run : box12117_13_gram33_left.bind (run row12117Orientation.signs 8 0xa19461979175518381738795517375b9) = box12117_13_gram34_run0 :=
  box12117_13_gram34_run0_eq

private def box12117_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram34_run0 0 0 5 11 (-82675093828993) false).map Grid.toRows)
private def box12117_13_gram34_left : Option (Grid 12) := box12117_13_gram34_leftRows.map Grid.ofRows
private theorem box12117_13_gram34_left_eq : splitChild? row12117Orientation.signs box12117_13_gram34_run0 0 0 5 11 (-82675093828993) false = box12117_13_gram34_left := by decide +kernel

private def box12117_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram34_run0 0 0 5 11 (-82675093828993) true).map Grid.toRows)
private def box12117_13_gram34_right : Option (Grid 12) := box12117_13_gram34_rightRows.map Grid.ofRows
private theorem box12117_13_gram34_right_eq : splitChild? row12117Orientation.signs box12117_13_gram34_run0 0 0 5 11 (-82675093828993) true = box12117_13_gram34_right := by decide +kernel

private def box12117_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram34_left.bind (run row12117Orientation.signs 13 0x917591a451a4a19454ba91a7a197a187a976a9b5a8b5a7b5b495))).map Grid.toRows)
private def box12117_13_gram35_run0 : Option (Grid 12) := box12117_13_gram35_run0Rows.map Grid.ofRows
private theorem box12117_13_gram35_run0_eq : (box12117_13_gram34_left.bind (run row12117Orientation.signs 13 0x917591a451a4a19454ba91a7a197a187a976a9b5a8b5a7b5b495)) = box12117_13_gram35_run0 := by decide +kernel

private theorem box12117_13_gram35_run : box12117_13_gram34_left.bind (run row12117Orientation.signs 13 0x917591a451a4a19454ba91a7a197a187a976a9b5a8b5a7b5b495) = box12117_13_gram35_run0 :=
  box12117_13_gram35_run0_eq

def box12117_13_gram35 : Tree 12 := .close 13 0x917591a451a4a19454ba91a7a197a187a976a9b5a8b5a7b5b495
private theorem box12117_13_gram35_checked : box12117_13_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram35_run (by decide +kernel)

private def box12117_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram34_right.bind (run row12117Orientation.signs 18 0x519651767195917591a461a451a4517375b965b961a7a197a187a976a9b5a8b5a7b587b5))).map Grid.toRows)
private def box12117_13_gram36_run0 : Option (Grid 12) := box12117_13_gram36_run0Rows.map Grid.ofRows
private theorem box12117_13_gram36_run0_eq : (box12117_13_gram34_right.bind (run row12117Orientation.signs 18 0x519651767195917591a461a451a4517375b965b961a7a197a187a976a9b5a8b5a7b587b5)) = box12117_13_gram36_run0 := by decide +kernel

private theorem box12117_13_gram36_run : box12117_13_gram34_right.bind (run row12117Orientation.signs 18 0x519651767195917591a461a451a4517375b965b961a7a197a187a976a9b5a8b5a7b587b5) = box12117_13_gram36_run0 :=
  box12117_13_gram36_run0_eq

def box12117_13_gram36 : Tree 12 := .close 18 0x519651767195917591a461a451a4517375b965b961a7a197a187a976a9b5a8b5a7b587b5
private theorem box12117_13_gram36_checked : box12117_13_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram36_run (by decide +kernel)

def box12117_13_gram34 : Tree 12 := .split 8 0xa19461979175518381738795517375b9 5 11 (-82675093828993) box12117_13_gram35 box12117_13_gram36
private theorem box12117_13_gram34_checked : box12117_13_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram34_run box12117_13_gram34_left_eq box12117_13_gram34_right_eq box12117_13_gram35_checked box12117_13_gram36_checked

private def box12117_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram33_right.bind (run row12117Orientation.signs 17 0xa197a987a187a9b5a7b58795a9759175a19451838173517375b975988795a9859175))).map Grid.toRows)
private def box12117_13_gram37_run0 : Option (Grid 12) := box12117_13_gram37_run0Rows.map Grid.ofRows
private theorem box12117_13_gram37_run0_eq : (box12117_13_gram33_right.bind (run row12117Orientation.signs 17 0xa197a987a187a9b5a7b58795a9759175a19451838173517375b975988795a9859175)) = box12117_13_gram37_run0 := by decide +kernel

private theorem box12117_13_gram37_run : box12117_13_gram33_right.bind (run row12117Orientation.signs 17 0xa197a987a187a9b5a7b58795a9759175a19451838173517375b975988795a9859175) = box12117_13_gram37_run0 :=
  box12117_13_gram37_run0_eq

def box12117_13_gram37 : Tree 12 := .close 17 0xa197a987a187a9b5a7b58795a9759175a19451838173517375b975988795a9859175
private theorem box12117_13_gram37_checked : box12117_13_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram37_run (by decide +kernel)

def box12117_13_gram33 : Tree 12 := .split 4 0xa7b5517375b9a8b5 5 9 (-49564264991084) box12117_13_gram34 box12117_13_gram37
private theorem box12117_13_gram33_checked : box12117_13_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram33_run box12117_13_gram33_left_eq box12117_13_gram33_right_eq box12117_13_gram34_checked box12117_13_gram37_checked

def box12117_13_gram27 : Tree 12 := .split 1 0x7596 5 11 (-93673654174326) box12117_13_gram28 box12117_13_gram33
private theorem box12117_13_gram27_checked : box12117_13_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram27_run box12117_13_gram27_left_eq box12117_13_gram27_right_eq box12117_13_gram28_checked box12117_13_gram33_checked

def box12117_13_gram13 : Tree 12 := .split 2 0x75b853b8 5 9 (-71446237879839) box12117_13_gram14 box12117_13_gram27
private theorem box12117_13_gram13_checked : box12117_13_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram13_run box12117_13_gram13_left_eq box12117_13_gram13_right_eq box12117_13_gram14_checked box12117_13_gram27_checked

private def box12117_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram12_right.bind (run row12117Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12117_13_gram38_run0 : Option (Grid 12) := box12117_13_gram38_run0Rows.map Grid.ofRows
private theorem box12117_13_gram38_run0_eq : (box12117_13_gram12_right.bind (run row12117Orientation.signs 1 0x82b5)) = box12117_13_gram38_run0 := by decide +kernel

private theorem box12117_13_gram38_run : box12117_13_gram12_right.bind (run row12117Orientation.signs 1 0x82b5) = box12117_13_gram38_run0 :=
  box12117_13_gram38_run0_eq

private def box12117_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram38_run0 0 0 5 9 (-71446237879839) false).map Grid.toRows)
private def box12117_13_gram38_left : Option (Grid 12) := box12117_13_gram38_leftRows.map Grid.ofRows
private theorem box12117_13_gram38_left_eq : splitChild? row12117Orientation.signs box12117_13_gram38_run0 0 0 5 9 (-71446237879839) false = box12117_13_gram38_left := by decide +kernel

private def box12117_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram38_run0 0 0 5 9 (-71446237879839) true).map Grid.toRows)
private def box12117_13_gram38_right : Option (Grid 12) := box12117_13_gram38_rightRows.map Grid.ofRows
private theorem box12117_13_gram38_right_eq : splitChild? row12117Orientation.signs box12117_13_gram38_run0 0 0 5 9 (-71446237879839) true = box12117_13_gram38_right := by decide +kernel

private theorem box12117_13_gram39_run : box12117_13_gram38_left.bind (run row12117Orientation.signs 0 0x0) = box12117_13_gram38_left :=
  run_from_zero row12117Orientation.signs 0 box12117_13_gram38_left

private def box12117_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram38_left 0 0 5 11 (-49679412792994) false).map Grid.toRows)
private def box12117_13_gram39_left : Option (Grid 12) := box12117_13_gram39_leftRows.map Grid.ofRows
private theorem box12117_13_gram39_left_eq : splitChild? row12117Orientation.signs box12117_13_gram38_left 0 0 5 11 (-49679412792994) false = box12117_13_gram39_left := by decide +kernel

private def box12117_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram38_left 0 0 5 11 (-49679412792994) true).map Grid.toRows)
private def box12117_13_gram39_right : Option (Grid 12) := box12117_13_gram39_rightRows.map Grid.ofRows
private theorem box12117_13_gram39_right_eq : splitChild? row12117Orientation.signs box12117_13_gram38_left 0 0 5 11 (-49679412792994) true = box12117_13_gram39_right := by decide +kernel

private def box12117_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram39_left.bind (run row12117Orientation.signs 2 0x65b9b495))).map Grid.toRows)
private def box12117_13_gram40_run0 : Option (Grid 12) := box12117_13_gram40_run0Rows.map Grid.ofRows
private theorem box12117_13_gram40_run0_eq : (box12117_13_gram39_left.bind (run row12117Orientation.signs 2 0x65b9b495)) = box12117_13_gram40_run0 := by decide +kernel

private theorem box12117_13_gram40_run : box12117_13_gram39_left.bind (run row12117Orientation.signs 2 0x65b9b495) = box12117_13_gram40_run0 :=
  box12117_13_gram40_run0_eq

private def box12117_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram40_run0 0 0 5 9 (-93328210768595) false).map Grid.toRows)
private def box12117_13_gram40_left : Option (Grid 12) := box12117_13_gram40_leftRows.map Grid.ofRows
private theorem box12117_13_gram40_left_eq : splitChild? row12117Orientation.signs box12117_13_gram40_run0 0 0 5 9 (-93328210768595) false = box12117_13_gram40_left := by decide +kernel

private def box12117_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram40_run0 0 0 5 9 (-93328210768595) true).map Grid.toRows)
private def box12117_13_gram40_right : Option (Grid 12) := box12117_13_gram40_rightRows.map Grid.ofRows
private theorem box12117_13_gram40_right_eq : splitChild? row12117Orientation.signs box12117_13_gram40_run0 0 0 5 9 (-93328210768595) true = box12117_13_gram40_right := by decide +kernel

private def box12117_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram40_left.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_13_gram41_run0 : Option (Grid 12) := box12117_13_gram41_run0Rows.map Grid.ofRows
private theorem box12117_13_gram41_run0_eq : (box12117_13_gram40_left.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_13_gram41_run0 := by decide +kernel

private theorem box12117_13_gram41_run : box12117_13_gram40_left.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_13_gram41_run0 :=
  box12117_13_gram41_run0_eq

private def box12117_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram41_run0 0 0 5 11 (-60677973138327) false).map Grid.toRows)
private def box12117_13_gram41_left : Option (Grid 12) := box12117_13_gram41_leftRows.map Grid.ofRows
private theorem box12117_13_gram41_left_eq : splitChild? row12117Orientation.signs box12117_13_gram41_run0 0 0 5 11 (-60677973138327) false = box12117_13_gram41_left := by decide +kernel

private def box12117_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram41_run0 0 0 5 11 (-60677973138327) true).map Grid.toRows)
private def box12117_13_gram41_right : Option (Grid 12) := box12117_13_gram41_rightRows.map Grid.ofRows
private theorem box12117_13_gram41_right_eq : splitChild? row12117Orientation.signs box12117_13_gram41_run0 0 0 5 11 (-60677973138327) true = box12117_13_gram41_right := by decide +kernel

private def box12117_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram41_left.bind (run row12117Orientation.signs 27 0x51b2b152b13251322130321021b881b5b185b1a45174a1975197a7b591a451a454ba75b974b953b8a197a796a9b5a7b582b5b895b495))).map Grid.toRows)
private def box12117_13_gram42_run0 : Option (Grid 12) := box12117_13_gram42_run0Rows.map Grid.ofRows
private theorem box12117_13_gram42_run0_eq : (box12117_13_gram41_left.bind (run row12117Orientation.signs 27 0x51b2b152b13251322130321021b881b5b185b1a45174a1975197a7b591a451a454ba75b974b953b8a197a796a9b5a7b582b5b895b495)) = box12117_13_gram42_run0 := by decide +kernel

private theorem box12117_13_gram42_run : box12117_13_gram41_left.bind (run row12117Orientation.signs 27 0x51b2b152b13251322130321021b881b5b185b1a45174a1975197a7b591a451a454ba75b974b953b8a197a796a9b5a7b582b5b895b495) = box12117_13_gram42_run0 :=
  box12117_13_gram42_run0_eq

def box12117_13_gram42 : Tree 12 := .close 27 0x51b2b152b13251322130321021b881b5b185b1a45174a1975197a7b591a451a454ba75b974b953b8a197a796a9b5a7b582b5b895b495
private theorem box12117_13_gram42_checked : box12117_13_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram42_run (by decide +kernel)

private def box12117_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram41_right.bind (run row12117Orientation.signs 20 0x312021b5b1755174b1a8a1975197b1a491a451a45497a197a7b5517375b974b9b4a953b8a9b5a8b5))).map Grid.toRows)
private def box12117_13_gram43_run0 : Option (Grid 12) := box12117_13_gram43_run0Rows.map Grid.ofRows
private theorem box12117_13_gram43_run0_eq : (box12117_13_gram41_right.bind (run row12117Orientation.signs 20 0x312021b5b1755174b1a8a1975197b1a491a451a45497a197a7b5517375b974b9b4a953b8a9b5a8b5)) = box12117_13_gram43_run0 := by decide +kernel

private theorem box12117_13_gram43_run : box12117_13_gram41_right.bind (run row12117Orientation.signs 20 0x312021b5b1755174b1a8a1975197b1a491a451a45497a197a7b5517375b974b9b4a953b8a9b5a8b5) = box12117_13_gram43_run0 :=
  box12117_13_gram43_run0_eq

def box12117_13_gram43 : Tree 12 := .close 20 0x312021b5b1755174b1a8a1975197b1a491a451a45497a197a7b5517375b974b9b4a953b8a9b5a8b5
private theorem box12117_13_gram43_checked : box12117_13_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram43_run (by decide +kernel)

def box12117_13_gram41 : Tree 12 := .split 2 0x75b97596 5 11 (-60677973138327) box12117_13_gram42 box12117_13_gram43
private theorem box12117_13_gram41_checked : box12117_13_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram41_run box12117_13_gram41_left_eq box12117_13_gram41_right_eq box12117_13_gram42_checked box12117_13_gram43_checked

private def box12117_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram40_right.bind (run row12117Orientation.signs 7 0xa194b1979175517375b953b87596))).map Grid.toRows)
private def box12117_13_gram44_run0 : Option (Grid 12) := box12117_13_gram44_run0Rows.map Grid.ofRows
private theorem box12117_13_gram44_run0_eq : (box12117_13_gram40_right.bind (run row12117Orientation.signs 7 0xa194b1979175517375b953b87596)) = box12117_13_gram44_run0 := by decide +kernel

private theorem box12117_13_gram44_run : box12117_13_gram40_right.bind (run row12117Orientation.signs 7 0xa194b1979175517375b953b87596) = box12117_13_gram44_run0 :=
  box12117_13_gram44_run0_eq

private def box12117_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram44_run0 0 0 5 11 (-60677973138327) false).map Grid.toRows)
private def box12117_13_gram44_left : Option (Grid 12) := box12117_13_gram44_leftRows.map Grid.ofRows
private theorem box12117_13_gram44_left_eq : splitChild? row12117Orientation.signs box12117_13_gram44_run0 0 0 5 11 (-60677973138327) false = box12117_13_gram44_left := by decide +kernel

private def box12117_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram44_run0 0 0 5 11 (-60677973138327) true).map Grid.toRows)
private def box12117_13_gram44_right : Option (Grid 12) := box12117_13_gram44_rightRows.map Grid.ofRows
private theorem box12117_13_gram44_right_eq : splitChild? row12117Orientation.signs box12117_13_gram44_run0 0 0 5 11 (-60677973138327) true = box12117_13_gram44_right := by decide +kernel

private def box12117_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram44_left.bind (run row12117Orientation.signs 9 0xa197a9b591a4a19491a7a197a976a9b5a7b5))).map Grid.toRows)
private def box12117_13_gram45_run0 : Option (Grid 12) := box12117_13_gram45_run0Rows.map Grid.ofRows
private theorem box12117_13_gram45_run0_eq : (box12117_13_gram44_left.bind (run row12117Orientation.signs 9 0xa197a9b591a4a19491a7a197a976a9b5a7b5)) = box12117_13_gram45_run0 := by decide +kernel

private theorem box12117_13_gram45_run : box12117_13_gram44_left.bind (run row12117Orientation.signs 9 0xa197a9b591a4a19491a7a197a976a9b5a7b5) = box12117_13_gram45_run0 :=
  box12117_13_gram45_run0_eq

def box12117_13_gram45 : Tree 12 := .close 9 0xa197a9b591a4a19491a7a197a976a9b5a7b5
private theorem box12117_13_gram45_checked : box12117_13_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram45_run (by decide +kernel)

private def box12117_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram44_right.bind (run row12117Orientation.signs 11 0xb197b1759175b1a491a451a4517375b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_13_gram46_run0 : Option (Grid 12) := box12117_13_gram46_run0Rows.map Grid.ofRows
private theorem box12117_13_gram46_run0_eq : (box12117_13_gram44_right.bind (run row12117Orientation.signs 11 0xb197b1759175b1a491a451a4517375b9a197a9b5a7b5)) = box12117_13_gram46_run0 := by decide +kernel

private theorem box12117_13_gram46_run : box12117_13_gram44_right.bind (run row12117Orientation.signs 11 0xb197b1759175b1a491a451a4517375b9a197a9b5a7b5) = box12117_13_gram46_run0 :=
  box12117_13_gram46_run0_eq

def box12117_13_gram46 : Tree 12 := .close 11 0xb197b1759175b1a491a451a4517375b9a197a9b5a7b5
private theorem box12117_13_gram46_checked : box12117_13_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram46_run (by decide +kernel)

def box12117_13_gram44 : Tree 12 := .split 7 0xa194b1979175517375b953b87596 5 11 (-60677973138327) box12117_13_gram45 box12117_13_gram46
private theorem box12117_13_gram44_checked : box12117_13_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram44_run box12117_13_gram44_left_eq box12117_13_gram44_right_eq box12117_13_gram45_checked box12117_13_gram46_checked

def box12117_13_gram40 : Tree 12 := .split 2 0x65b9b495 5 9 (-93328210768595) box12117_13_gram41 box12117_13_gram44
private theorem box12117_13_gram40_checked : box12117_13_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram40_run box12117_13_gram40_left_eq box12117_13_gram40_right_eq box12117_13_gram41_checked box12117_13_gram44_checked

private def box12117_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram39_right.bind (run row12117Orientation.signs 5 0x517375b9759665b982b5))).map Grid.toRows)
private def box12117_13_gram47_run0 : Option (Grid 12) := box12117_13_gram47_run0Rows.map Grid.ofRows
private theorem box12117_13_gram47_run0_eq : (box12117_13_gram39_right.bind (run row12117Orientation.signs 5 0x517375b9759665b982b5)) = box12117_13_gram47_run0 := by decide +kernel

private theorem box12117_13_gram47_run : box12117_13_gram39_right.bind (run row12117Orientation.signs 5 0x517375b9759665b982b5) = box12117_13_gram47_run0 :=
  box12117_13_gram47_run0_eq

private def box12117_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram47_run0 0 0 5 9 (-93328210768595) false).map Grid.toRows)
private def box12117_13_gram47_left : Option (Grid 12) := box12117_13_gram47_leftRows.map Grid.ofRows
private theorem box12117_13_gram47_left_eq : splitChild? row12117Orientation.signs box12117_13_gram47_run0 0 0 5 9 (-93328210768595) false = box12117_13_gram47_left := by decide +kernel

private def box12117_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram47_run0 0 0 5 9 (-93328210768595) true).map Grid.toRows)
private def box12117_13_gram47_right : Option (Grid 12) := box12117_13_gram47_rightRows.map Grid.ofRows
private theorem box12117_13_gram47_right_eq : splitChild? row12117Orientation.signs box12117_13_gram47_run0 0 0 5 9 (-93328210768595) true = box12117_13_gram47_right := by decide +kernel

private def box12117_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram47_left.bind (run row12117Orientation.signs 12 0xa194b197917551a4a1975173a7b975b953b8a796a9b5b895))).map Grid.toRows)
private def box12117_13_gram48_run0 : Option (Grid 12) := box12117_13_gram48_run0Rows.map Grid.ofRows
private theorem box12117_13_gram48_run0_eq : (box12117_13_gram47_left.bind (run row12117Orientation.signs 12 0xa194b197917551a4a1975173a7b975b953b8a796a9b5b895)) = box12117_13_gram48_run0 := by decide +kernel

private theorem box12117_13_gram48_run : box12117_13_gram47_left.bind (run row12117Orientation.signs 12 0xa194b197917551a4a1975173a7b975b953b8a796a9b5b895) = box12117_13_gram48_run0 :=
  box12117_13_gram48_run0_eq

private def box12117_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram48_run0 0 0 5 11 (-38680852447661) false).map Grid.toRows)
private def box12117_13_gram48_left : Option (Grid 12) := box12117_13_gram48_leftRows.map Grid.ofRows
private theorem box12117_13_gram48_left_eq : splitChild? row12117Orientation.signs box12117_13_gram48_run0 0 0 5 11 (-38680852447661) false = box12117_13_gram48_left := by decide +kernel

private def box12117_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram48_run0 0 0 5 11 (-38680852447661) true).map Grid.toRows)
private def box12117_13_gram48_right : Option (Grid 12) := box12117_13_gram48_rightRows.map Grid.ofRows
private theorem box12117_13_gram48_right_eq : splitChild? row12117Orientation.signs box12117_13_gram48_run0 0 0 5 11 (-38680852447661) true = box12117_13_gram48_right := by decide +kernel

private def box12117_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram48_left.bind (run row12117Orientation.signs 19 0x41b991b7b19771b5b1759175b1a491a451a4517354ba75b9b4a953b8a197a796a9b5a7b5b895))).map Grid.toRows)
private def box12117_13_gram49_run0 : Option (Grid 12) := box12117_13_gram49_run0Rows.map Grid.ofRows
private theorem box12117_13_gram49_run0_eq : (box12117_13_gram48_left.bind (run row12117Orientation.signs 19 0x41b991b7b19771b5b1759175b1a491a451a4517354ba75b9b4a953b8a197a796a9b5a7b5b895)) = box12117_13_gram49_run0 := by decide +kernel

private theorem box12117_13_gram49_run : box12117_13_gram48_left.bind (run row12117Orientation.signs 19 0x41b991b7b19771b5b1759175b1a491a451a4517354ba75b9b4a953b8a197a796a9b5a7b5b895) = box12117_13_gram49_run0 :=
  box12117_13_gram49_run0_eq

def box12117_13_gram49 : Tree 12 := .close 19 0x41b991b7b19771b5b1759175b1a491a451a4517354ba75b9b4a953b8a197a796a9b5a7b5b895
private theorem box12117_13_gram49_checked : box12117_13_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram49_run (by decide +kernel)

private def box12117_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram48_right.bind (run row12117Orientation.signs 11 0x719591a451a45174517354ba75b974a95497a197a9b5))).map Grid.toRows)
private def box12117_13_gram50_run0 : Option (Grid 12) := box12117_13_gram50_run0Rows.map Grid.ofRows
private theorem box12117_13_gram50_run0_eq : (box12117_13_gram48_right.bind (run row12117Orientation.signs 11 0x719591a451a45174517354ba75b974a95497a197a9b5)) = box12117_13_gram50_run0 := by decide +kernel

private theorem box12117_13_gram50_run : box12117_13_gram48_right.bind (run row12117Orientation.signs 11 0x719591a451a45174517354ba75b974a95497a197a9b5) = box12117_13_gram50_run0 :=
  box12117_13_gram50_run0_eq

def box12117_13_gram50 : Tree 12 := .close 11 0x719591a451a45174517354ba75b974a95497a197a9b5
private theorem box12117_13_gram50_checked : box12117_13_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram50_run (by decide +kernel)

def box12117_13_gram48 : Tree 12 := .split 12 0xa194b197917551a4a1975173a7b975b953b8a796a9b5b895 5 11 (-38680852447661) box12117_13_gram49 box12117_13_gram50
private theorem box12117_13_gram48_checked : box12117_13_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram48_run box12117_13_gram48_left_eq box12117_13_gram48_right_eq box12117_13_gram49_checked box12117_13_gram50_checked

private def box12117_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram47_right.bind (run row12117Orientation.signs 32 0xa471a7517451754175315197a16453b251b2b132613221305120321061972197927672959175b194a194517321305120321075b954b9b4a9b19721977296a9b592b592859175))).map Grid.toRows)
private def box12117_13_gram51_run0 : Option (Grid 12) := box12117_13_gram51_run0Rows.map Grid.ofRows
private theorem box12117_13_gram51_run0_eq : (box12117_13_gram47_right.bind (run row12117Orientation.signs 32 0xa471a7517451754175315197a16453b251b2b132613221305120321061972197927672959175b194a194517321305120321075b954b9b4a9b19721977296a9b592b592859175)) = box12117_13_gram51_run0 := by decide +kernel

private def box12117_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram51_run0.bind (run row12117Orientation.signs 3 0xa471a7517451))).map Grid.toRows)
private def box12117_13_gram51_run32 : Option (Grid 12) := box12117_13_gram51_run32Rows.map Grid.ofRows
private theorem box12117_13_gram51_run32_eq : (box12117_13_gram51_run0.bind (run row12117Orientation.signs 3 0xa471a7517451)) = box12117_13_gram51_run32 := by decide +kernel

private theorem box12117_13_gram51_run : box12117_13_gram47_right.bind (run row12117Orientation.signs 35 0xa471a7517451754175315197a16453b251b2b132613221305120321061972197927672959175b194a194517321305120321075b954b9b4a9b19721977296a9b592b592859175) = box12117_13_gram51_run32 :=
  run_from_eq row12117Orientation.signs 32 3 0xa471a7517451754175315197a16453b251b2b132613221305120321061972197927672959175b194a194517321305120321075b954b9b4a9b19721977296a9b592b592859175 box12117_13_gram51_run0_eq (box12117_13_gram51_run32_eq)

def box12117_13_gram51 : Tree 12 := .close 35 0xa471a7517451754175315197a16453b251b2b132613221305120321061972197927672959175b194a194517321305120321075b954b9b4a9b19721977296a9b592b592859175
private theorem box12117_13_gram51_checked : box12117_13_gram51.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram51_run (by decide +kernel)

def box12117_13_gram47 : Tree 12 := .split 5 0x517375b9759665b982b5 5 9 (-93328210768595) box12117_13_gram48 box12117_13_gram51
private theorem box12117_13_gram47_checked : box12117_13_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram47_run box12117_13_gram47_left_eq box12117_13_gram47_right_eq box12117_13_gram48_checked box12117_13_gram51_checked

def box12117_13_gram39 : Tree 12 := .split 0 0x0 5 11 (-49679412792994) box12117_13_gram40 box12117_13_gram47
private theorem box12117_13_gram39_checked : box12117_13_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram39_run box12117_13_gram39_left_eq box12117_13_gram39_right_eq box12117_13_gram40_checked box12117_13_gram47_checked

private def box12117_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram38_right.bind (run row12117Orientation.signs 19 0x21979587927672959276729575b9b19795879276879572959175517375b9759665b975989285))).map Grid.toRows)
private def box12117_13_gram52_run0 : Option (Grid 12) := box12117_13_gram52_run0Rows.map Grid.ofRows
private theorem box12117_13_gram52_run0_eq : (box12117_13_gram38_right.bind (run row12117Orientation.signs 19 0x21979587927672959276729575b9b19795879276879572959175517375b9759665b975989285)) = box12117_13_gram52_run0 := by decide +kernel

private theorem box12117_13_gram52_run : box12117_13_gram38_right.bind (run row12117Orientation.signs 19 0x21979587927672959276729575b9b19795879276879572959175517375b9759665b975989285) = box12117_13_gram52_run0 :=
  box12117_13_gram52_run0_eq

private def box12117_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram52_run0 0 0 5 11 (-49679412792994) false).map Grid.toRows)
private def box12117_13_gram52_left : Option (Grid 12) := box12117_13_gram52_leftRows.map Grid.ofRows
private theorem box12117_13_gram52_left_eq : splitChild? row12117Orientation.signs box12117_13_gram52_run0 0 0 5 11 (-49679412792994) false = box12117_13_gram52_left := by decide +kernel

private def box12117_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram52_run0 0 0 5 11 (-49679412792994) true).map Grid.toRows)
private def box12117_13_gram52_right : Option (Grid 12) := box12117_13_gram52_rightRows.map Grid.ofRows
private theorem box12117_13_gram52_right_eq : splitChild? row12117Orientation.signs box12117_13_gram52_run0 0 0 5 11 (-49679412792994) true = box12117_13_gram52_right := by decide +kernel

private def box12117_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram52_left.bind (run row12117Orientation.signs 31 0x213032102130321081a761a7219792767295b1a4a194927672959175517351b22130321053b861972197a9769276a9b5a8b5a7b57295b175213051203210))).map Grid.toRows)
private def box12117_13_gram53_run0 : Option (Grid 12) := box12117_13_gram53_run0Rows.map Grid.ofRows
private theorem box12117_13_gram53_run0_eq : (box12117_13_gram52_left.bind (run row12117Orientation.signs 31 0x213032102130321081a761a7219792767295b1a4a194927672959175517351b22130321053b861972197a9769276a9b5a8b5a7b57295b175213051203210)) = box12117_13_gram53_run0 := by decide +kernel

private theorem box12117_13_gram53_run : box12117_13_gram52_left.bind (run row12117Orientation.signs 31 0x213032102130321081a761a7219792767295b1a4a194927672959175517351b22130321053b861972197a9769276a9b5a8b5a7b57295b175213051203210) = box12117_13_gram53_run0 :=
  box12117_13_gram53_run0_eq

private def box12117_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram53_run0 0 0 5 9 (-51209605881048) false).map Grid.toRows)
private def box12117_13_gram53_left : Option (Grid 12) := box12117_13_gram53_leftRows.map Grid.ofRows
private theorem box12117_13_gram53_left_eq : splitChild? row12117Orientation.signs box12117_13_gram53_run0 0 0 5 9 (-51209605881048) false = box12117_13_gram53_left := by decide +kernel

private def box12117_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_13_gram53_run0 0 0 5 9 (-51209605881048) true).map Grid.toRows)
private def box12117_13_gram53_right : Option (Grid 12) := box12117_13_gram53_rightRows.map Grid.ofRows
private theorem box12117_13_gram53_right_eq : splitChild? row12117Orientation.signs box12117_13_gram53_run0 0 0 5 9 (-51209605881048) true = box12117_13_gram53_right := by decide +kernel

private def box12117_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram53_left.bind (run row12117Orientation.signs 15 0x51a75197a7b5a16451b261322130321075b951982197a187927687957295))).map Grid.toRows)
private def box12117_13_gram54_run0 : Option (Grid 12) := box12117_13_gram54_run0Rows.map Grid.ofRows
private theorem box12117_13_gram54_run0_eq : (box12117_13_gram53_left.bind (run row12117Orientation.signs 15 0x51a75197a7b5a16451b261322130321075b951982197a187927687957295)) = box12117_13_gram54_run0 := by decide +kernel

private theorem box12117_13_gram54_run : box12117_13_gram53_left.bind (run row12117Orientation.signs 15 0x51a75197a7b5a16451b261322130321075b951982197a187927687957295) = box12117_13_gram54_run0 :=
  box12117_13_gram54_run0_eq

def box12117_13_gram54 : Tree 12 := .close 15 0x51a75197a7b5a16451b261322130321075b951982197a187927687957295
private theorem box12117_13_gram54_checked : box12117_13_gram54.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box12117_13_gram54_run (by decide +kernel)

private def box12117_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram53_right.bind (run row12117Orientation.signs 6 0x75a175985197a18751878795))).map Grid.toRows)
private def box12117_13_gram55_run0 : Option (Grid 12) := box12117_13_gram55_run0Rows.map Grid.ofRows
private theorem box12117_13_gram55_run0_eq : (box12117_13_gram53_right.bind (run row12117Orientation.signs 6 0x75a175985197a18751878795)) = box12117_13_gram55_run0 := by decide +kernel

private theorem box12117_13_gram55_run : box12117_13_gram53_right.bind (run row12117Orientation.signs 6 0x75a175985197a18751878795) = box12117_13_gram55_run0 :=
  box12117_13_gram55_run0_eq

def box12117_13_gram55 : Tree 12 := .close 6 0x75a175985197a18751878795
private theorem box12117_13_gram55_checked : box12117_13_gram55.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram55_run (by decide +kernel)

def box12117_13_gram53 : Tree 12 := .split 31 0x213032102130321081a761a7219792767295b1a4a194927672959175517351b22130321053b861972197a9769276a9b5a8b5a7b57295b175213051203210 5 9 (-51209605881048) box12117_13_gram54 box12117_13_gram55
private theorem box12117_13_gram53_checked : box12117_13_gram53.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box12117_13_gram53_run box12117_13_gram53_left_eq box12117_13_gram53_right_eq box12117_13_gram54_checked box12117_13_gram55_checked

private def box12117_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_13_gram52_right.bind (run row12117Orientation.signs 10 0x975272312130321075b92197729692b521303210))).map Grid.toRows)
private def box12117_13_gram56_run0 : Option (Grid 12) := box12117_13_gram56_run0Rows.map Grid.ofRows
private theorem box12117_13_gram56_run0_eq : (box12117_13_gram52_right.bind (run row12117Orientation.signs 10 0x975272312130321075b92197729692b521303210)) = box12117_13_gram56_run0 := by decide +kernel

private theorem box12117_13_gram56_run : box12117_13_gram52_right.bind (run row12117Orientation.signs 10 0x975272312130321075b92197729692b521303210) = box12117_13_gram56_run0 :=
  box12117_13_gram56_run0_eq

def box12117_13_gram56 : Tree 12 := .close 10 0x975272312130321075b92197729692b521303210
private theorem box12117_13_gram56_checked : box12117_13_gram56.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box12117_13_gram56_run (by decide +kernel)

def box12117_13_gram52 : Tree 12 := .split 19 0x21979587927672959276729575b9b19795879276879572959175517375b9759665b975989285 5 11 (-49679412792994) box12117_13_gram53 box12117_13_gram56
private theorem box12117_13_gram52_checked : box12117_13_gram52.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram52_run box12117_13_gram52_left_eq box12117_13_gram52_right_eq box12117_13_gram53_checked box12117_13_gram56_checked

def box12117_13_gram38 : Tree 12 := .split 1 0x82b5 5 9 (-71446237879839) box12117_13_gram39 box12117_13_gram52
private theorem box12117_13_gram38_checked : box12117_13_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram38_run box12117_13_gram38_left_eq box12117_13_gram38_right_eq box12117_13_gram39_checked box12117_13_gram52_checked

def box12117_13_gram12 : Tree 12 := .split 0 0x0 5 11 (-71676533483660) box12117_13_gram13 box12117_13_gram38
private theorem box12117_13_gram12_checked : box12117_13_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram12_run box12117_13_gram12_left_eq box12117_13_gram12_right_eq box12117_13_gram13_checked box12117_13_gram38_checked

def box12117_13_gram4 : Tree 12 := .split 0 0x0 5 9 (-115210183657350) box12117_13_gram5 box12117_13_gram12
private theorem box12117_13_gram4_checked : box12117_13_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_13_gram4_run box12117_13_gram4_left_eq box12117_13_gram4_right_eq box12117_13_gram5_checked box12117_13_gram12_checked

def box12117_13_gram0 : Tree 12 := .split 18 0x2130321081732130321063b774a687b3a7b853b86197b3877496a96487b3b08340315120 5 11 (-115670774864991) box12117_13_gram1 box12117_13_gram4
private theorem box12117_13_gram0_checked : box12117_13_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_13_start = true :=
  Tree.checkToFrom_split_eq box12117_13_gram0_run box12117_13_gram0_left_eq box12117_13_gram0_right_eq box12117_13_gram1_checked box12117_13_gram4_checked

def box12117_13 : CoherenceTree 12 := .box box12117_13_gram0

theorem box12117_13_checked : box12117_13.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12117_13_gram0)
    box12117_13_start_eq box12117_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
