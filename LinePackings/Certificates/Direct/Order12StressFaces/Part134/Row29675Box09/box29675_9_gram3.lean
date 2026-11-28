module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box09.Bounds

/-! # Gram checks for row 29675 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram2_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_9_gram3_run0 : Option (Grid 12) := box29675_9_gram3_run0Rows.map Grid.ofRows
private theorem box29675_9_gram3_run0_eq : (box29675_9_gram2_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_9_gram3_run0 := by decide +kernel

private theorem box29675_9_gram3_run : box29675_9_gram2_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_9_gram3_run0 :=
  box29675_9_gram3_run0_eq

private def box29675_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram3_run0 0 0 1 8 (-69094882116934) false).map Grid.toRows)
private def box29675_9_gram3_left : Option (Grid 12) := box29675_9_gram3_leftRows.map Grid.ofRows
private theorem box29675_9_gram3_left_eq : splitChild? row29675Orientation.signs box29675_9_gram3_run0 0 0 1 8 (-69094882116934) false = box29675_9_gram3_left := by decide +kernel

private def box29675_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram3_run0 0 0 1 8 (-69094882116934) true).map Grid.toRows)
private def box29675_9_gram3_right : Option (Grid 12) := box29675_9_gram3_rightRows.map Grid.ofRows
private theorem box29675_9_gram3_right_eq : splitChild? row29675Orientation.signs box29675_9_gram3_run0 0 0 1 8 (-69094882116934) true = box29675_9_gram3_right := by decide +kernel

private def box29675_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram3_left.bind (run row29675Orientation.signs 1 0xb891))).map Grid.toRows)
private def box29675_9_gram4_run0 : Option (Grid 12) := box29675_9_gram4_run0Rows.map Grid.ofRows
private theorem box29675_9_gram4_run0_eq : (box29675_9_gram3_left.bind (run row29675Orientation.signs 1 0xb891)) = box29675_9_gram4_run0 := by decide +kernel

private theorem box29675_9_gram4_run : box29675_9_gram3_left.bind (run row29675Orientation.signs 1 0xb891) = box29675_9_gram4_run0 :=
  box29675_9_gram4_run0_eq

private def box29675_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram4_run0 0 0 0 8 (71560407857695) false).map Grid.toRows)
private def box29675_9_gram4_left : Option (Grid 12) := box29675_9_gram4_leftRows.map Grid.ofRows
private theorem box29675_9_gram4_left_eq : splitChild? row29675Orientation.signs box29675_9_gram4_run0 0 0 0 8 (71560407857695) false = box29675_9_gram4_left := by decide +kernel

private def box29675_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram4_run0 0 0 0 8 (71560407857695) true).map Grid.toRows)
private def box29675_9_gram4_right : Option (Grid 12) := box29675_9_gram4_rightRows.map Grid.ofRows
private theorem box29675_9_gram4_right_eq : splitChild? row29675Orientation.signs box29675_9_gram4_run0 0 0 0 8 (71560407857695) true = box29675_9_gram4_right := by decide +kernel

private def box29675_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740))).map Grid.toRows)
private def box29675_9_gram5_run0 : Option (Grid 12) := box29675_9_gram5_run0Rows.map Grid.ofRows
private theorem box29675_9_gram5_run0_eq : (box29675_9_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740)) = box29675_9_gram5_run0 := by decide +kernel

private theorem box29675_9_gram5_run : box29675_9_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740) = box29675_9_gram5_run0 :=
  box29675_9_gram5_run0_eq

def box29675_9_gram5 : Tree 12 := .close 6 0x106360727082608276808740
private theorem box29675_9_gram5_checked : box29675_9_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram5_run (by decide +kernel)

private theorem box29675_9_gram6_run : box29675_9_gram4_right.bind (run row29675Orientation.signs 0 0x0) = box29675_9_gram4_right :=
  run_from_zero row29675Orientation.signs 0 box29675_9_gram4_right

private def box29675_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram4_right 0 0 1 8 (-91983619744444) false).map Grid.toRows)
private def box29675_9_gram6_left : Option (Grid 12) := box29675_9_gram6_leftRows.map Grid.ofRows
private theorem box29675_9_gram6_left_eq : splitChild? row29675Orientation.signs box29675_9_gram4_right 0 0 1 8 (-91983619744444) false = box29675_9_gram6_left := by decide +kernel

private def box29675_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram4_right 0 0 1 8 (-91983619744444) true).map Grid.toRows)
private def box29675_9_gram6_right : Option (Grid 12) := box29675_9_gram6_rightRows.map Grid.ofRows
private theorem box29675_9_gram6_right_eq : splitChild? row29675Orientation.signs box29675_9_gram4_right 0 0 1 8 (-91983619744444) true = box29675_9_gram6_right := by decide +kernel

private def box29675_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram6_left.bind (run row29675Orientation.signs 8 0xb094b451b18575846182b89154819081))).map Grid.toRows)
private def box29675_9_gram7_run0 : Option (Grid 12) := box29675_9_gram7_run0Rows.map Grid.ofRows
private theorem box29675_9_gram7_run0_eq : (box29675_9_gram6_left.bind (run row29675Orientation.signs 8 0xb094b451b18575846182b89154819081)) = box29675_9_gram7_run0 := by decide +kernel

private theorem box29675_9_gram7_run : box29675_9_gram6_left.bind (run row29675Orientation.signs 8 0xb094b451b18575846182b89154819081) = box29675_9_gram7_run0 :=
  box29675_9_gram7_run0_eq

private def box29675_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram7_run0 0 0 0 8 (93553163810495) false).map Grid.toRows)
private def box29675_9_gram7_left : Option (Grid 12) := box29675_9_gram7_leftRows.map Grid.ofRows
private theorem box29675_9_gram7_left_eq : splitChild? row29675Orientation.signs box29675_9_gram7_run0 0 0 0 8 (93553163810495) false = box29675_9_gram7_left := by decide +kernel

private def box29675_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram7_run0 0 0 0 8 (93553163810495) true).map Grid.toRows)
private def box29675_9_gram7_right : Option (Grid 12) := box29675_9_gram7_rightRows.map Grid.ofRows
private theorem box29675_9_gram7_right_eq : splitChild? row29675Orientation.signs box29675_9_gram7_run0 0 0 0 8 (93553163810495) true = box29675_9_gram7_right := by decide +kernel

private def box29675_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06276807082608287408720))).map Grid.toRows)
private def box29675_9_gram8_run0 : Option (Grid 12) := box29675_9_gram8_run0Rows.map Grid.ofRows
private theorem box29675_9_gram8_run0_eq : (box29675_9_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06276807082608287408720)) = box29675_9_gram8_run0 := by decide +kernel

private theorem box29675_9_gram8_run : box29675_9_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06276807082608287408720) = box29675_9_gram8_run0 :=
  box29675_9_gram8_run0_eq

private def box29675_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram8_run0 0 0 1 8 (-103427988558199) false).map Grid.toRows)
private def box29675_9_gram8_left : Option (Grid 12) := box29675_9_gram8_leftRows.map Grid.ofRows
private theorem box29675_9_gram8_left_eq : splitChild? row29675Orientation.signs box29675_9_gram8_run0 0 0 1 8 (-103427988558199) false = box29675_9_gram8_left := by decide +kernel

private def box29675_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram8_run0 0 0 1 8 (-103427988558199) true).map Grid.toRows)
private def box29675_9_gram8_right : Option (Grid 12) := box29675_9_gram8_rightRows.map Grid.ofRows
private theorem box29675_9_gram8_right_eq : splitChild? row29675Orientation.signs box29675_9_gram8_run0 0 0 1 8 (-103427988558199) true = box29675_9_gram8_right := by decide +kernel

private def box29675_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram8_left.bind (run row29675Orientation.signs 27 0x4321438021308320321042b721b7b7a6b485b781b261b8514251ba4021306187b485b185b09471846183b89154819081b85132808310))).map Grid.toRows)
private def box29675_9_gram9_run0 : Option (Grid 12) := box29675_9_gram9_run0Rows.map Grid.ofRows
private theorem box29675_9_gram9_run0_eq : (box29675_9_gram8_left.bind (run row29675Orientation.signs 27 0x4321438021308320321042b721b7b7a6b485b781b261b8514251ba4021306187b485b185b09471846183b89154819081b85132808310)) = box29675_9_gram9_run0 := by decide +kernel

private theorem box29675_9_gram9_run : box29675_9_gram8_left.bind (run row29675Orientation.signs 27 0x4321438021308320321042b721b7b7a6b485b781b261b8514251ba4021306187b485b185b09471846183b89154819081b85132808310) = box29675_9_gram9_run0 :=
  box29675_9_gram9_run0_eq

def box29675_9_gram9 : Tree 12 := .close 27 0x4321438021308320321042b721b7b7a6b485b781b261b8514251ba4021306187b485b185b09471846183b89154819081b85132808310
private theorem box29675_9_gram9_checked : box29675_9_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram9_run (by decide +kernel)

private def box29675_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram8_right.bind (run row29675Orientation.signs 28 0x10a6a0b4b0746072b062b081b871b470a470b7406087b7a6b485b185b09471847082b781b8717680ba408740b485b094718454814081b851))).map Grid.toRows)
private def box29675_9_gram10_run0 : Option (Grid 12) := box29675_9_gram10_run0Rows.map Grid.ofRows
private theorem box29675_9_gram10_run0_eq : (box29675_9_gram8_right.bind (run row29675Orientation.signs 28 0x10a6a0b4b0746072b062b081b871b470a470b7406087b7a6b485b185b09471847082b781b8717680ba408740b485b094718454814081b851)) = box29675_9_gram10_run0 := by decide +kernel

private theorem box29675_9_gram10_run : box29675_9_gram8_right.bind (run row29675Orientation.signs 28 0x10a6a0b4b0746072b062b081b871b470a470b7406087b7a6b485b185b09471847082b781b8717680ba408740b485b094718454814081b851) = box29675_9_gram10_run0 :=
  box29675_9_gram10_run0_eq

def box29675_9_gram10 : Tree 12 := .close 28 0x10a6a0b4b0746072b062b081b871b470a470b7406087b7a6b485b185b09471847082b781b8717680ba408740b485b094718454814081b851
private theorem box29675_9_gram10_checked : box29675_9_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram10_run (by decide +kernel)

def box29675_9_gram8 : Tree 12 := .split 8 0xb7a6ba40b06276807082608287408720 1 8 (-103427988558199) box29675_9_gram9 box29675_9_gram10
private theorem box29675_9_gram8_checked : box29675_9_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram8_run box29675_9_gram8_left_eq box29675_9_gram8_right_eq box29675_9_gram9_checked box29675_9_gram10_checked

private def box29675_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram7_right.bind (run row29675Orientation.signs 3 0x435090815081))).map Grid.toRows)
private def box29675_9_gram11_run0 : Option (Grid 12) := box29675_9_gram11_run0Rows.map Grid.ofRows
private theorem box29675_9_gram11_run0_eq : (box29675_9_gram7_right.bind (run row29675Orientation.signs 3 0x435090815081)) = box29675_9_gram11_run0 := by decide +kernel

private theorem box29675_9_gram11_run : box29675_9_gram7_right.bind (run row29675Orientation.signs 3 0x435090815081) = box29675_9_gram11_run0 :=
  box29675_9_gram11_run0_eq

private def box29675_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram11_run0 0 0 1 8 (-103427988558199) false).map Grid.toRows)
private def box29675_9_gram11_left : Option (Grid 12) := box29675_9_gram11_leftRows.map Grid.ofRows
private theorem box29675_9_gram11_left_eq : splitChild? row29675Orientation.signs box29675_9_gram11_run0 0 0 1 8 (-103427988558199) false = box29675_9_gram11_left := by decide +kernel

private def box29675_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram11_run0 0 0 1 8 (-103427988558199) true).map Grid.toRows)
private def box29675_9_gram11_right : Option (Grid 12) := box29675_9_gram11_rightRows.map Grid.ofRows
private theorem box29675_9_gram11_right_eq : splitChild? row29675Orientation.signs box29675_9_gram11_run0 0 0 1 8 (-103427988558199) true = box29675_9_gram11_right := by decide +kernel

private def box29675_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram11_left.bind (run row29675Orientation.signs 25 0xb7507540b7a6b0a4b052b7817681b081b851b45150414031b7a0ba40b485b185b09471846183b89154814381508187218310))).map Grid.toRows)
private def box29675_9_gram12_run0 : Option (Grid 12) := box29675_9_gram12_run0Rows.map Grid.ofRows
private theorem box29675_9_gram12_run0_eq : (box29675_9_gram11_left.bind (run row29675Orientation.signs 25 0xb7507540b7a6b0a4b052b7817681b081b851b45150414031b7a0ba40b485b185b09471846183b89154814381508187218310)) = box29675_9_gram12_run0 := by decide +kernel

private theorem box29675_9_gram12_run : box29675_9_gram11_left.bind (run row29675Orientation.signs 25 0xb7507540b7a6b0a4b052b7817681b081b851b45150414031b7a0ba40b485b185b09471846183b89154814381508187218310) = box29675_9_gram12_run0 :=
  box29675_9_gram12_run0_eq

def box29675_9_gram12 : Tree 12 := .close 25 0xb7507540b7a6b0a4b052b7817681b081b851b45150414031b7a0ba40b485b185b09471846183b89154814381508187218310
private theorem box29675_9_gram12_checked : box29675_9_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram12_run (by decide +kernel)

private def box29675_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram11_right.bind (run row29675Orientation.signs 9 0x40314350ba40b094b485548143815081b851))).map Grid.toRows)
private def box29675_9_gram13_run0 : Option (Grid 12) := box29675_9_gram13_run0Rows.map Grid.ofRows
private theorem box29675_9_gram13_run0_eq : (box29675_9_gram11_right.bind (run row29675Orientation.signs 9 0x40314350ba40b094b485548143815081b851)) = box29675_9_gram13_run0 := by decide +kernel

private theorem box29675_9_gram13_run : box29675_9_gram11_right.bind (run row29675Orientation.signs 9 0x40314350ba40b094b485548143815081b851) = box29675_9_gram13_run0 :=
  box29675_9_gram13_run0_eq

private def box29675_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram13_run0 0 0 0 8 (104549541786895) false).map Grid.toRows)
private def box29675_9_gram13_left : Option (Grid 12) := box29675_9_gram13_leftRows.map Grid.ofRows
private theorem box29675_9_gram13_left_eq : splitChild? row29675Orientation.signs box29675_9_gram13_run0 0 0 0 8 (104549541786895) false = box29675_9_gram13_left := by decide +kernel

private def box29675_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram13_run0 0 0 0 8 (104549541786895) true).map Grid.toRows)
private def box29675_9_gram13_right : Option (Grid 12) := box29675_9_gram13_rightRows.map Grid.ofRows
private theorem box29675_9_gram13_right_eq : splitChild? row29675Orientation.signs box29675_9_gram13_run0 0 0 0 8 (104549541786895) true = box29675_9_gram13_right := by decide +kernel

private def box29675_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram13_left.bind (run row29675Orientation.signs 26 0x41b5b485b185b854b4a0b870b075b074b470a470b740b485b781b8718740b7a6b094758471844031768070824381874087208310))).map Grid.toRows)
private def box29675_9_gram14_run0 : Option (Grid 12) := box29675_9_gram14_run0Rows.map Grid.ofRows
private theorem box29675_9_gram14_run0_eq : (box29675_9_gram13_left.bind (run row29675Orientation.signs 26 0x41b5b485b185b854b4a0b870b075b074b470a470b740b485b781b8718740b7a6b094758471844031768070824381874087208310)) = box29675_9_gram14_run0 := by decide +kernel

private theorem box29675_9_gram14_run : box29675_9_gram13_left.bind (run row29675Orientation.signs 26 0x41b5b485b185b854b4a0b870b075b074b470a470b740b485b781b8718740b7a6b094758471844031768070824381874087208310) = box29675_9_gram14_run0 :=
  box29675_9_gram14_run0_eq

def box29675_9_gram14 : Tree 12 := .close 26 0x41b5b485b185b854b4a0b870b075b074b470a470b740b485b781b8718740b7a6b094758471844031768070824381874087208310
private theorem box29675_9_gram14_checked : box29675_9_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram14_run (by decide +kernel)

private def box29675_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram13_right.bind (run row29675Orientation.signs 27 0xb572b27175b0b7a0b250b7407540b075b0945283b052b7815341504140317540b7a67584718421834381908150817680328087408310))).map Grid.toRows)
private def box29675_9_gram15_run0 : Option (Grid 12) := box29675_9_gram15_run0Rows.map Grid.ofRows
private theorem box29675_9_gram15_run0_eq : (box29675_9_gram13_right.bind (run row29675Orientation.signs 27 0xb572b27175b0b7a0b250b7407540b075b0945283b052b7815341504140317540b7a67584718421834381908150817680328087408310)) = box29675_9_gram15_run0 := by decide +kernel

private theorem box29675_9_gram15_run : box29675_9_gram13_right.bind (run row29675Orientation.signs 27 0xb572b27175b0b7a0b250b7407540b075b0945283b052b7815341504140317540b7a67584718421834381908150817680328087408310) = box29675_9_gram15_run0 :=
  box29675_9_gram15_run0_eq

def box29675_9_gram15 : Tree 12 := .close 27 0xb572b27175b0b7a0b250b7407540b075b0945283b052b7815341504140317540b7a67584718421834381908150817680328087408310
private theorem box29675_9_gram15_checked : box29675_9_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram15_run (by decide +kernel)

def box29675_9_gram13 : Tree 12 := .split 9 0x40314350ba40b094b485548143815081b851 0 8 (104549541786895) box29675_9_gram14 box29675_9_gram15
private theorem box29675_9_gram13_checked : box29675_9_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram13_run box29675_9_gram13_left_eq box29675_9_gram13_right_eq box29675_9_gram14_checked box29675_9_gram15_checked

def box29675_9_gram11 : Tree 12 := .split 3 0x435090815081 1 8 (-103427988558199) box29675_9_gram12 box29675_9_gram13
private theorem box29675_9_gram11_checked : box29675_9_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram11_run box29675_9_gram11_left_eq box29675_9_gram11_right_eq box29675_9_gram12_checked box29675_9_gram13_checked

def box29675_9_gram7 : Tree 12 := .split 8 0xb094b451b18575846182b89154819081 0 8 (93553163810495) box29675_9_gram8 box29675_9_gram11
private theorem box29675_9_gram7_checked : box29675_9_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram7_run box29675_9_gram7_left_eq box29675_9_gram7_right_eq box29675_9_gram8_checked box29675_9_gram11_checked

private def box29675_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram6_right.bind (run row29675Orientation.signs 2 0x95415481))).map Grid.toRows)
private def box29675_9_gram16_run0 : Option (Grid 12) := box29675_9_gram16_run0Rows.map Grid.ofRows
private theorem box29675_9_gram16_run0_eq : (box29675_9_gram6_right.bind (run row29675Orientation.signs 2 0x95415481)) = box29675_9_gram16_run0 := by decide +kernel

private theorem box29675_9_gram16_run : box29675_9_gram6_right.bind (run row29675Orientation.signs 2 0x95415481) = box29675_9_gram16_run0 :=
  box29675_9_gram16_run0_eq

private def box29675_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram16_run0 0 0 0 8 (93553163810495) false).map Grid.toRows)
private def box29675_9_gram16_left : Option (Grid 12) := box29675_9_gram16_leftRows.map Grid.ofRows
private theorem box29675_9_gram16_left_eq : splitChild? row29675Orientation.signs box29675_9_gram16_run0 0 0 0 8 (93553163810495) false = box29675_9_gram16_left := by decide +kernel

private def box29675_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram16_run0 0 0 0 8 (93553163810495) true).map Grid.toRows)
private def box29675_9_gram16_right : Option (Grid 12) := box29675_9_gram16_rightRows.map Grid.ofRows
private theorem box29675_9_gram16_right_eq : splitChild? row29675Orientation.signs box29675_9_gram16_run0 0 0 0 8 (93553163810495) true = box29675_9_gram16_right := by decide +kernel

private def box29675_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram16_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_9_gram17_run0 : Option (Grid 12) := box29675_9_gram17_run0Rows.map Grid.ofRows
private theorem box29675_9_gram17_run0_eq : (box29675_9_gram16_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_9_gram17_run0 := by decide +kernel

private theorem box29675_9_gram17_run : box29675_9_gram16_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_9_gram17_run0 :=
  box29675_9_gram17_run0_eq

private def box29675_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram17_run0 0 0 1 8 (-80539250930689) false).map Grid.toRows)
private def box29675_9_gram17_left : Option (Grid 12) := box29675_9_gram17_leftRows.map Grid.ofRows
private theorem box29675_9_gram17_left_eq : splitChild? row29675Orientation.signs box29675_9_gram17_run0 0 0 1 8 (-80539250930689) false = box29675_9_gram17_left := by decide +kernel

private def box29675_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram17_run0 0 0 1 8 (-80539250930689) true).map Grid.toRows)
private def box29675_9_gram17_right : Option (Grid 12) := box29675_9_gram17_rightRows.map Grid.ofRows
private theorem box29675_9_gram17_right_eq : splitChild? row29675Orientation.signs box29675_9_gram17_run0 0 0 1 8 (-80539250930689) true = box29675_9_gram17_right := by decide +kernel

private def box29675_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081))).map Grid.toRows)
private def box29675_9_gram18_run0 : Option (Grid 12) := box29675_9_gram18_run0Rows.map Grid.ofRows
private theorem box29675_9_gram18_run0_eq : (box29675_9_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081)) = box29675_9_gram18_run0 := by decide +kernel

private theorem box29675_9_gram18_run : box29675_9_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081) = box29675_9_gram18_run0 :=
  box29675_9_gram18_run0_eq

def box29675_9_gram18 : Tree 12 := .close 6 0x106360727082768087404081
private theorem box29675_9_gram18_checked : box29675_9_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram18_run (by decide +kernel)

private def box29675_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081))).map Grid.toRows)
private def box29675_9_gram19_run0 : Option (Grid 12) := box29675_9_gram19_run0Rows.map Grid.ofRows
private theorem box29675_9_gram19_run0_eq : (box29675_9_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081)) = box29675_9_gram19_run0 := by decide +kernel

private theorem box29675_9_gram19_run : box29675_9_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081) = box29675_9_gram19_run0 :=
  box29675_9_gram19_run0_eq

def box29675_9_gram19 : Tree 12 := .close 6 0x106360727082768087404081
private theorem box29675_9_gram19_checked : box29675_9_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram19_run (by decide +kernel)

def box29675_9_gram17 : Tree 12 := .split 1 0x6082 1 8 (-80539250930689) box29675_9_gram18 box29675_9_gram19
private theorem box29675_9_gram17_checked : box29675_9_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram17_run box29675_9_gram17_left_eq box29675_9_gram17_right_eq box29675_9_gram18_checked box29675_9_gram19_checked

private def box29675_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram16_right.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_9_gram20_run0 : Option (Grid 12) := box29675_9_gram20_run0Rows.map Grid.ofRows
private theorem box29675_9_gram20_run0_eq : (box29675_9_gram16_right.bind (run row29675Orientation.signs 1 0x9081)) = box29675_9_gram20_run0 := by decide +kernel

private theorem box29675_9_gram20_run : box29675_9_gram16_right.bind (run row29675Orientation.signs 1 0x9081) = box29675_9_gram20_run0 :=
  box29675_9_gram20_run0_eq

private def box29675_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram20_run0 0 0 1 8 (-80539250930689) false).map Grid.toRows)
private def box29675_9_gram20_left : Option (Grid 12) := box29675_9_gram20_leftRows.map Grid.ofRows
private theorem box29675_9_gram20_left_eq : splitChild? row29675Orientation.signs box29675_9_gram20_run0 0 0 1 8 (-80539250930689) false = box29675_9_gram20_left := by decide +kernel

private def box29675_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram20_run0 0 0 1 8 (-80539250930689) true).map Grid.toRows)
private def box29675_9_gram20_right : Option (Grid 12) := box29675_9_gram20_rightRows.map Grid.ofRows
private theorem box29675_9_gram20_right_eq : splitChild? row29675Orientation.signs box29675_9_gram20_run0 0 0 1 8 (-80539250930689) true = box29675_9_gram20_right := by decide +kernel

private def box29675_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram20_left.bind (run row29675Orientation.signs 9 0xa541b485b185b89154814381928190815081))).map Grid.toRows)
private def box29675_9_gram21_run0 : Option (Grid 12) := box29675_9_gram21_run0Rows.map Grid.ofRows
private theorem box29675_9_gram21_run0_eq : (box29675_9_gram20_left.bind (run row29675Orientation.signs 9 0xa541b485b185b89154814381928190815081)) = box29675_9_gram21_run0 := by decide +kernel

private theorem box29675_9_gram21_run : box29675_9_gram20_left.bind (run row29675Orientation.signs 9 0xa541b485b185b89154814381928190815081) = box29675_9_gram21_run0 :=
  box29675_9_gram21_run0_eq

private def box29675_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram21_run0 0 0 0 8 (104549541786895) false).map Grid.toRows)
private def box29675_9_gram21_left : Option (Grid 12) := box29675_9_gram21_leftRows.map Grid.ofRows
private theorem box29675_9_gram21_left_eq : splitChild? row29675Orientation.signs box29675_9_gram21_run0 0 0 0 8 (104549541786895) false = box29675_9_gram21_left := by decide +kernel

private def box29675_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram21_run0 0 0 0 8 (104549541786895) true).map Grid.toRows)
private def box29675_9_gram21_right : Option (Grid 12) := box29675_9_gram21_rightRows.map Grid.ofRows
private theorem box29675_9_gram21_right_eq : splitChild? row29675Orientation.signs box29675_9_gram21_run0 0 0 0 8 (104549541786895) true = box29675_9_gram21_right := by decide +kernel

private def box29675_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram21_left.bind (run row29675Orientation.signs 32 0x21b6b275b175618475a0b740a540a5b6b7a6b4a66572b062b78176806480ba406087b7a661b575847184708265726472613252814281425176802180a470ba4087402130b094758465324081328087208310))).map Grid.toRows)
private def box29675_9_gram22_run0 : Option (Grid 12) := box29675_9_gram22_run0Rows.map Grid.ofRows
private theorem box29675_9_gram22_run0_eq : (box29675_9_gram21_left.bind (run row29675Orientation.signs 32 0x21b6b275b175618475a0b740a540a5b6b7a6b4a66572b062b78176806480ba406087b7a661b575847184708265726472613252814281425176802180a470ba4087402130b094758465324081328087208310)) = box29675_9_gram22_run0 := by decide +kernel

private def box29675_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram22_run0.bind (run row29675Orientation.signs 9 0x21b6b275b175618475a0b740a540a5b6b7a6))).map Grid.toRows)
private def box29675_9_gram22_run32 : Option (Grid 12) := box29675_9_gram22_run32Rows.map Grid.ofRows
private theorem box29675_9_gram22_run32_eq : (box29675_9_gram22_run0.bind (run row29675Orientation.signs 9 0x21b6b275b175618475a0b740a540a5b6b7a6)) = box29675_9_gram22_run32 := by decide +kernel

private theorem box29675_9_gram22_run : box29675_9_gram21_left.bind (run row29675Orientation.signs 41 0x21b6b275b175618475a0b740a540a5b6b7a6b4a66572b062b78176806480ba406087b7a661b575847184708265726472613252814281425176802180a470ba4087402130b094758465324081328087208310) = box29675_9_gram22_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0x21b6b275b175618475a0b740a540a5b6b7a6b4a66572b062b78176806480ba406087b7a661b575847184708265726472613252814281425176802180a470ba4087402130b094758465324081328087208310 box29675_9_gram22_run0_eq (box29675_9_gram22_run32_eq)

def box29675_9_gram22 : Tree 12 := .close 41 0x21b6b275b175618475a0b740a540a5b6b7a6b4a66572b062b78176806480ba406087b7a661b575847184708265726472613252814281425176802180a470ba4087402130b094758465324081328087208310
private theorem box29675_9_gram22_checked : box29675_9_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram22_run (by decide +kernel)

private def box29675_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram21_right.bind (run row29675Orientation.signs 9 0x9782a8708740a85340314350a54090815081))).map Grid.toRows)
private def box29675_9_gram23_run0 : Option (Grid 12) := box29675_9_gram23_run0Rows.map Grid.ofRows
private theorem box29675_9_gram23_run0_eq : (box29675_9_gram21_right.bind (run row29675Orientation.signs 9 0x9782a8708740a85340314350a54090815081)) = box29675_9_gram23_run0 := by decide +kernel

private theorem box29675_9_gram23_run : box29675_9_gram21_right.bind (run row29675Orientation.signs 9 0x9782a8708740a85340314350a54090815081) = box29675_9_gram23_run0 :=
  box29675_9_gram23_run0_eq

private def box29675_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram23_run0 0 0 1 8 (-86261435337567) false).map Grid.toRows)
private def box29675_9_gram23_left : Option (Grid 12) := box29675_9_gram23_leftRows.map Grid.ofRows
private theorem box29675_9_gram23_left_eq : splitChild? row29675Orientation.signs box29675_9_gram23_run0 0 0 1 8 (-86261435337567) false = box29675_9_gram23_left := by decide +kernel

private def box29675_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram23_run0 0 0 1 8 (-86261435337567) true).map Grid.toRows)
private def box29675_9_gram23_right : Option (Grid 12) := box29675_9_gram23_rightRows.map Grid.ofRows
private theorem box29675_9_gram23_right_eq : splitChild? row29675Orientation.signs box29675_9_gram23_run0 0 0 1 8 (-86261435337567) true = box29675_9_gram23_right := by decide +kernel

private def box29675_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram23_left.bind (run row29675Orientation.signs 32 0x875475b2b75275b0b7a0b280ba40b840b740b075b094b470b7a6b094b052b78176808740754050414031b7a0ba40b485b185b09475847184b89194815481438190815081b8518310))).map Grid.toRows)
private def box29675_9_gram24_run0 : Option (Grid 12) := box29675_9_gram24_run0Rows.map Grid.ofRows
private theorem box29675_9_gram24_run0_eq : (box29675_9_gram23_left.bind (run row29675Orientation.signs 32 0x875475b2b75275b0b7a0b280ba40b840b740b075b094b470b7a6b094b052b78176808740754050414031b7a0ba40b485b185b09475847184b89194815481438190815081b8518310)) = box29675_9_gram24_run0 := by decide +kernel

private def box29675_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram24_run0.bind (run row29675Orientation.signs 4 0x875475b2b75275b0))).map Grid.toRows)
private def box29675_9_gram24_run32 : Option (Grid 12) := box29675_9_gram24_run32Rows.map Grid.ofRows
private theorem box29675_9_gram24_run32_eq : (box29675_9_gram24_run0.bind (run row29675Orientation.signs 4 0x875475b2b75275b0)) = box29675_9_gram24_run32 := by decide +kernel

private theorem box29675_9_gram24_run : box29675_9_gram23_left.bind (run row29675Orientation.signs 36 0x875475b2b75275b0b7a0b280ba40b840b740b075b094b470b7a6b094b052b78176808740754050414031b7a0ba40b485b185b09475847184b89194815481438190815081b8518310) = box29675_9_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0x875475b2b75275b0b7a0b280ba40b840b740b075b094b470b7a6b094b052b78176808740754050414031b7a0ba40b485b185b09475847184b89194815481438190815081b8518310 box29675_9_gram24_run0_eq (box29675_9_gram24_run32_eq)

def box29675_9_gram24 : Tree 12 := .close 36 0x875475b2b75275b0b7a0b280ba40b840b740b075b094b470b7a6b094b052b78176808740754050414031b7a0ba40b485b185b09475847184b89194815481438190815081b8518310
private theorem box29675_9_gram24_checked : box29675_9_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram24_run (by decide +kernel)

private def box29675_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram23_right.bind (run row29675Orientation.signs 32 0x519895b7b7a697a376a2b781b871b85175a0a940a5b6b7a673a5a275b17576a26572b78175a0a450a5b6b7a6a27576a2657275a0a5b6a27576a26572978175a07350a5b6a2757584718465727680a280ba40a8408740a540a5b670826572735250417680a470ba4097408740408153414031b485b0947584653295819481548143815081b85132808310))).map Grid.toRows)
private def box29675_9_gram25_run0 : Option (Grid 12) := box29675_9_gram25_run0Rows.map Grid.ofRows
private theorem box29675_9_gram25_run0_eq : (box29675_9_gram23_right.bind (run row29675Orientation.signs 32 0x519895b7b7a697a376a2b781b871b85175a0a940a5b6b7a673a5a275b17576a26572b78175a0a450a5b6b7a6a27576a2657275a0a5b6a27576a26572978175a07350a5b6a2757584718465727680a280ba40a8408740a540a5b670826572735250417680a470ba4097408740408153414031b485b0947584653295819481548143815081b85132808310)) = box29675_9_gram25_run0 := by decide +kernel

private def box29675_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram25_run0.bind (run row29675Orientation.signs 32 0x519895b7b7a697a376a2b781b871b85175a0a940a5b6b7a673a5a275b17576a26572b78175a0a450a5b6b7a6a27576a2657275a0a5b6a27576a26572978175a07350a5b6a27575847184))).map Grid.toRows)
private def box29675_9_gram25_run32 : Option (Grid 12) := box29675_9_gram25_run32Rows.map Grid.ofRows
private theorem box29675_9_gram25_run32_eq : (box29675_9_gram25_run0.bind (run row29675Orientation.signs 32 0x519895b7b7a697a376a2b781b871b85175a0a940a5b6b7a673a5a275b17576a26572b78175a0a450a5b6b7a6a27576a2657275a0a5b6a27576a26572978175a07350a5b6a27575847184)) = box29675_9_gram25_run32 := by decide +kernel

private def box29675_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram25_run32.bind (run row29675Orientation.signs 5 0x519895b7b7a697a376a2))).map Grid.toRows)
private def box29675_9_gram25_run64 : Option (Grid 12) := box29675_9_gram25_run64Rows.map Grid.ofRows
private theorem box29675_9_gram25_run64_eq : (box29675_9_gram25_run32.bind (run row29675Orientation.signs 5 0x519895b7b7a697a376a2)) = box29675_9_gram25_run64 := by decide +kernel

private theorem box29675_9_gram25_run : box29675_9_gram23_right.bind (run row29675Orientation.signs 69 0x519895b7b7a697a376a2b781b871b85175a0a940a5b6b7a673a5a275b17576a26572b78175a0a450a5b6b7a6a27576a2657275a0a5b6a27576a26572978175a07350a5b6a2757584718465727680a280ba40a8408740a540a5b670826572735250417680a470ba4097408740408153414031b485b0947584653295819481548143815081b85132808310) = box29675_9_gram25_run64 :=
  run_from_eq row29675Orientation.signs 32 37 0x519895b7b7a697a376a2b781b871b85175a0a940a5b6b7a673a5a275b17576a26572b78175a0a450a5b6b7a6a27576a2657275a0a5b6a27576a26572978175a07350a5b6a2757584718465727680a280ba40a8408740a540a5b670826572735250417680a470ba4097408740408153414031b485b0947584653295819481548143815081b85132808310 box29675_9_gram25_run0_eq (run_from_eq row29675Orientation.signs 32 5 0x519895b7b7a697a376a2b781b871b85175a0a940a5b6b7a673a5a275b17576a26572b78175a0a450a5b6b7a6a27576a2657275a0a5b6a27576a26572978175a07350a5b6a27575847184 box29675_9_gram25_run32_eq (box29675_9_gram25_run64_eq))

def box29675_9_gram25 : Tree 12 := .close 69 0x519895b7b7a697a376a2b781b871b85175a0a940a5b6b7a673a5a275b17576a26572b78175a0a450a5b6b7a6a27576a2657275a0a5b6a27576a26572978175a07350a5b6a2757584718465727680a280ba40a8408740a540a5b670826572735250417680a470ba4097408740408153414031b485b0947584653295819481548143815081b85132808310
private theorem box29675_9_gram25_checked : box29675_9_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram25_run (by decide +kernel)

def box29675_9_gram23 : Tree 12 := .split 9 0x9782a8708740a85340314350a54090815081 1 8 (-86261435337567) box29675_9_gram24 box29675_9_gram25
private theorem box29675_9_gram23_checked : box29675_9_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram23_run box29675_9_gram23_left_eq box29675_9_gram23_right_eq box29675_9_gram24_checked box29675_9_gram25_checked

def box29675_9_gram21 : Tree 12 := .split 9 0xa541b485b185b89154814381928190815081 0 8 (104549541786895) box29675_9_gram22 box29675_9_gram23
private theorem box29675_9_gram21_checked : box29675_9_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram21_run box29675_9_gram21_left_eq box29675_9_gram21_right_eq box29675_9_gram22_checked box29675_9_gram23_checked

private def box29675_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481))).map Grid.toRows)
private def box29675_9_gram26_run0 : Option (Grid 12) := box29675_9_gram26_run0Rows.map Grid.ofRows
private theorem box29675_9_gram26_run0_eq : (box29675_9_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481)) = box29675_9_gram26_run0 := by decide +kernel

private theorem box29675_9_gram26_run : box29675_9_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481) = box29675_9_gram26_run0 :=
  box29675_9_gram26_run0_eq

private def box29675_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram26_run0 0 0 0 8 (104549541786895) false).map Grid.toRows)
private def box29675_9_gram26_left : Option (Grid 12) := box29675_9_gram26_leftRows.map Grid.ofRows
private theorem box29675_9_gram26_left_eq : splitChild? row29675Orientation.signs box29675_9_gram26_run0 0 0 0 8 (104549541786895) false = box29675_9_gram26_left := by decide +kernel

private def box29675_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram26_run0 0 0 0 8 (104549541786895) true).map Grid.toRows)
private def box29675_9_gram26_right : Option (Grid 12) := box29675_9_gram26_rightRows.map Grid.ofRows
private theorem box29675_9_gram26_right_eq : splitChild? row29675Orientation.signs box29675_9_gram26_run0 0 0 0 8 (104549541786895) true = box29675_9_gram26_right := by decide +kernel

private def box29675_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram26_left.bind (run row29675Orientation.signs 32 0x21b6b275b1657584618486726572613287a06480b75064a7b7a661857584a893b792708265726472928152815081a490a9809780768042802180ba40a840874042302130b09475845084a874658390839782438140813280874087208310))).map Grid.toRows)
private def box29675_9_gram27_run0 : Option (Grid 12) := box29675_9_gram27_run0Rows.map Grid.ofRows
private theorem box29675_9_gram27_run0_eq : (box29675_9_gram26_left.bind (run row29675Orientation.signs 32 0x21b6b275b1657584618486726572613287a06480b75064a7b7a661857584a893b792708265726472928152815081a490a9809780768042802180ba40a840874042302130b09475845084a874658390839782438140813280874087208310)) = box29675_9_gram27_run0 := by decide +kernel

private def box29675_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram27_run0.bind (run row29675Orientation.signs 15 0x21b6b275b1657584618486726572613287a06480b75064a7b7a661857584))).map Grid.toRows)
private def box29675_9_gram27_run32 : Option (Grid 12) := box29675_9_gram27_run32Rows.map Grid.ofRows
private theorem box29675_9_gram27_run32_eq : (box29675_9_gram27_run0.bind (run row29675Orientation.signs 15 0x21b6b275b1657584618486726572613287a06480b75064a7b7a661857584)) = box29675_9_gram27_run32 := by decide +kernel

private theorem box29675_9_gram27_run : box29675_9_gram26_left.bind (run row29675Orientation.signs 47 0x21b6b275b1657584618486726572613287a06480b75064a7b7a661857584a893b792708265726472928152815081a490a9809780768042802180ba40a840874042302130b09475845084a874658390839782438140813280874087208310) = box29675_9_gram27_run32 :=
  run_from_eq row29675Orientation.signs 32 15 0x21b6b275b1657584618486726572613287a06480b75064a7b7a661857584a893b792708265726472928152815081a490a9809780768042802180ba40a840874042302130b09475845084a874658390839782438140813280874087208310 box29675_9_gram27_run0_eq (box29675_9_gram27_run32_eq)

def box29675_9_gram27 : Tree 12 := .close 47 0x21b6b275b1657584618486726572613287a06480b75064a7b7a661857584a893b792708265726472928152815081a490a9809780768042802180ba40a840874042302130b09475845084a874658390839782438140813280874087208310
private theorem box29675_9_gram27_checked : box29675_9_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram27_run (by decide +kernel)

private def box29675_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram26_right.bind (run row29675Orientation.signs 32 0xa5b6b7a6a27576a2657275a0ba40a5b6b4a6a2756572648175a06480ba406087a5b6618486726572647275a076a2a275a5b6657276a2a275a5b67584a280a470ba40a9408740a5406187a58661857184a874708265727680a47087407540b094758461325281428140814251403121804350213090836532438190815081328087408310))).map Grid.toRows)
private def box29675_9_gram28_run0 : Option (Grid 12) := box29675_9_gram28_run0Rows.map Grid.ofRows
private theorem box29675_9_gram28_run0_eq : (box29675_9_gram26_right.bind (run row29675Orientation.signs 32 0xa5b6b7a6a27576a2657275a0ba40a5b6b4a6a2756572648175a06480ba406087a5b6618486726572647275a076a2a275a5b6657276a2a275a5b67584a280a470ba40a9408740a5406187a58661857184a874708265727680a47087407540b094758461325281428140814251403121804350213090836532438190815081328087408310)) = box29675_9_gram28_run0 := by decide +kernel

private def box29675_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram28_run0.bind (run row29675Orientation.signs 32 0xa5b6b7a6a27576a2657275a0ba40a5b6b4a6a2756572648175a06480ba406087a5b6618486726572647275a076a2a275a5b6657276a2a275a5b67584a280a470ba40a940))).map Grid.toRows)
private def box29675_9_gram28_run32 : Option (Grid 12) := box29675_9_gram28_run32Rows.map Grid.ofRows
private theorem box29675_9_gram28_run32_eq : (box29675_9_gram28_run0.bind (run row29675Orientation.signs 32 0xa5b6b7a6a27576a2657275a0ba40a5b6b4a6a2756572648175a06480ba406087a5b6618486726572647275a076a2a275a5b6657276a2a275a5b67584a280a470ba40a940)) = box29675_9_gram28_run32 := by decide +kernel

private def box29675_9_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram28_run32.bind (run row29675Orientation.signs 2 0xa5b6b7a6))).map Grid.toRows)
private def box29675_9_gram28_run64 : Option (Grid 12) := box29675_9_gram28_run64Rows.map Grid.ofRows
private theorem box29675_9_gram28_run64_eq : (box29675_9_gram28_run32.bind (run row29675Orientation.signs 2 0xa5b6b7a6)) = box29675_9_gram28_run64 := by decide +kernel

private theorem box29675_9_gram28_run : box29675_9_gram26_right.bind (run row29675Orientation.signs 66 0xa5b6b7a6a27576a2657275a0ba40a5b6b4a6a2756572648175a06480ba406087a5b6618486726572647275a076a2a275a5b6657276a2a275a5b67584a280a470ba40a9408740a5406187a58661857184a874708265727680a47087407540b094758461325281428140814251403121804350213090836532438190815081328087408310) = box29675_9_gram28_run64 :=
  run_from_eq row29675Orientation.signs 32 34 0xa5b6b7a6a27576a2657275a0ba40a5b6b4a6a2756572648175a06480ba406087a5b6618486726572647275a076a2a275a5b6657276a2a275a5b67584a280a470ba40a9408740a5406187a58661857184a874708265727680a47087407540b094758461325281428140814251403121804350213090836532438190815081328087408310 box29675_9_gram28_run0_eq (run_from_eq row29675Orientation.signs 32 2 0xa5b6b7a6a27576a2657275a0ba40a5b6b4a6a2756572648175a06480ba406087a5b6618486726572647275a076a2a275a5b6657276a2a275a5b67584a280a470ba40a940 box29675_9_gram28_run32_eq (box29675_9_gram28_run64_eq))

private def box29675_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram28_run64 0 0 1 8 (-74817066523812) false).map Grid.toRows)
private def box29675_9_gram28_left : Option (Grid 12) := box29675_9_gram28_leftRows.map Grid.ofRows
private theorem box29675_9_gram28_left_eq : splitChild? row29675Orientation.signs box29675_9_gram28_run64 0 0 1 8 (-74817066523812) false = box29675_9_gram28_left := by decide +kernel

private def box29675_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_9_gram28_run64 0 0 1 8 (-74817066523812) true).map Grid.toRows)
private def box29675_9_gram28_right : Option (Grid 12) := box29675_9_gram28_rightRows.map Grid.ofRows
private theorem box29675_9_gram28_right_eq : splitChild? row29675Orientation.signs box29675_9_gram28_run64 0 0 1 8 (-74817066523812) true = box29675_9_gram28_right := by decide +kernel

private def box29675_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram28_left.bind (run row29675Orientation.signs 18 0x20b5b275b0757584508175a0b750b7408740b485b0945084948154815281908150814081))).map Grid.toRows)
private def box29675_9_gram29_run0 : Option (Grid 12) := box29675_9_gram29_run0Rows.map Grid.ofRows
private theorem box29675_9_gram29_run0_eq : (box29675_9_gram28_left.bind (run row29675Orientation.signs 18 0x20b5b275b0757584508175a0b750b7408740b485b0945084948154815281908150814081)) = box29675_9_gram29_run0 := by decide +kernel

private theorem box29675_9_gram29_run : box29675_9_gram28_left.bind (run row29675Orientation.signs 18 0x20b5b275b0757584508175a0b750b7408740b485b0945084948154815281908150814081) = box29675_9_gram29_run0 :=
  box29675_9_gram29_run0_eq

def box29675_9_gram29 : Tree 12 := .close 18 0x20b5b275b0757584508175a0b750b7408740b485b0945084948154815281908150814081
private theorem box29675_9_gram29_checked : box29675_9_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box29675_9_gram29_run (by decide +kernel)

private def box29675_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram28_right.bind (run row29675Orientation.signs 32 0xb064b054b072b261b470b750b450754050b7b7a670b5ba85b165b0947584618460845084a8936583908376a265726472613294815481528142815081408132802180a840a5408310))).map Grid.toRows)
private def box29675_9_gram30_run0 : Option (Grid 12) := box29675_9_gram30_run0Rows.map Grid.ofRows
private theorem box29675_9_gram30_run0_eq : (box29675_9_gram28_right.bind (run row29675Orientation.signs 32 0xb064b054b072b261b470b750b450754050b7b7a670b5ba85b165b0947584618460845084a8936583908376a265726472613294815481528142815081408132802180a840a5408310)) = box29675_9_gram30_run0 := by decide +kernel

private def box29675_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram30_run0.bind (run row29675Orientation.signs 4 0xb064b054b072b261))).map Grid.toRows)
private def box29675_9_gram30_run32 : Option (Grid 12) := box29675_9_gram30_run32Rows.map Grid.ofRows
private theorem box29675_9_gram30_run32_eq : (box29675_9_gram30_run0.bind (run row29675Orientation.signs 4 0xb064b054b072b261)) = box29675_9_gram30_run32 := by decide +kernel

private theorem box29675_9_gram30_run : box29675_9_gram28_right.bind (run row29675Orientation.signs 36 0xb064b054b072b261b470b750b450754050b7b7a670b5ba85b165b0947584618460845084a8936583908376a265726472613294815481528142815081408132802180a840a5408310) = box29675_9_gram30_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0xb064b054b072b261b470b750b450754050b7b7a670b5ba85b165b0947584618460845084a8936583908376a265726472613294815481528142815081408132802180a840a5408310 box29675_9_gram30_run0_eq (box29675_9_gram30_run32_eq)

def box29675_9_gram30 : Tree 12 := .close 36 0xb064b054b072b261b470b750b450754050b7b7a670b5ba85b165b0947584618460845084a8936583908376a265726472613294815481528142815081408132802180a840a5408310
private theorem box29675_9_gram30_checked : box29675_9_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram30_run (by decide +kernel)

def box29675_9_gram28 : Tree 12 := .split 66 0xa5b6b7a6a27576a2657275a0ba40a5b6b4a6a2756572648175a06480ba406087a5b6618486726572647275a076a2a275a5b6657276a2a275a5b67584a280a470ba40a9408740a5406187a58661857184a874708265727680a47087407540b094758461325281428140814251403121804350213090836532438190815081328087408310 1 8 (-74817066523812) box29675_9_gram29 box29675_9_gram30
private theorem box29675_9_gram28_checked : box29675_9_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram28_run box29675_9_gram28_left_eq box29675_9_gram28_right_eq box29675_9_gram29_checked box29675_9_gram30_checked

def box29675_9_gram26 : Tree 12 := .split 2 0xb4855481 0 8 (104549541786895) box29675_9_gram27 box29675_9_gram28
private theorem box29675_9_gram26_checked : box29675_9_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram26_run box29675_9_gram26_left_eq box29675_9_gram26_right_eq box29675_9_gram27_checked box29675_9_gram28_checked

def box29675_9_gram20 : Tree 12 := .split 1 0x9081 1 8 (-80539250930689) box29675_9_gram21 box29675_9_gram26
private theorem box29675_9_gram20_checked : box29675_9_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram20_run box29675_9_gram20_left_eq box29675_9_gram20_right_eq box29675_9_gram21_checked box29675_9_gram26_checked

def box29675_9_gram16 : Tree 12 := .split 2 0x95415481 0 8 (93553163810495) box29675_9_gram17 box29675_9_gram20
private theorem box29675_9_gram16_checked : box29675_9_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram16_run box29675_9_gram16_left_eq box29675_9_gram16_right_eq box29675_9_gram17_checked box29675_9_gram20_checked

def box29675_9_gram6 : Tree 12 := .split 0 0x0 1 8 (-91983619744444) box29675_9_gram7 box29675_9_gram16
private theorem box29675_9_gram6_checked : box29675_9_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_9_gram6_run box29675_9_gram6_left_eq box29675_9_gram6_right_eq box29675_9_gram7_checked box29675_9_gram16_checked

def box29675_9_gram4 : Tree 12 := .split 1 0xb891 0 8 (71560407857695) box29675_9_gram5 box29675_9_gram6
private theorem box29675_9_gram4_checked : box29675_9_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram4_run box29675_9_gram4_left_eq box29675_9_gram4_right_eq box29675_9_gram5_checked box29675_9_gram6_checked

private def box29675_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_9_gram3_right.bind (run row29675Orientation.signs 11 0x54818154548181545481815454818154548181545481))).map Grid.toRows)
private def box29675_9_gram31_run0 : Option (Grid 12) := box29675_9_gram31_run0Rows.map Grid.ofRows
private theorem box29675_9_gram31_run0_eq : (box29675_9_gram3_right.bind (run row29675Orientation.signs 11 0x54818154548181545481815454818154548181545481)) = box29675_9_gram31_run0 := by decide +kernel

private theorem box29675_9_gram31_run : box29675_9_gram3_right.bind (run row29675Orientation.signs 11 0x54818154548181545481815454818154548181545481) = box29675_9_gram31_run0 :=
  box29675_9_gram31_run0_eq

def box29675_9_gram31 : Tree 12 := .close 11 0x54818154548181545481815454818154548181545481
private theorem box29675_9_gram31_checked : box29675_9_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_9_gram31_run (by decide +kernel)

def box29675_9_gram3 : Tree 12 := .split 1 0x6082 1 8 (-69094882116934) box29675_9_gram4 box29675_9_gram31
theorem box29675_9_gram3_checked : box29675_9_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box29675_9_gram3_run box29675_9_gram3_left_eq box29675_9_gram3_right_eq box29675_9_gram4_checked box29675_9_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
