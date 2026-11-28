module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box11.Bounds

/-! # Gram checks for row 29675 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram2_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_11_gram3_run0 : Option (Grid 12) := box29675_11_gram3_run0Rows.map Grid.ofRows
private theorem box29675_11_gram3_run0_eq : (box29675_11_gram2_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_11_gram3_run0 := by decide +kernel

private theorem box29675_11_gram3_run : box29675_11_gram2_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_11_gram3_run0 :=
  box29675_11_gram3_run0_eq

private def box29675_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram3_run0 0 0 1 8 (-69936830080711) false).map Grid.toRows)
private def box29675_11_gram3_left : Option (Grid 12) := box29675_11_gram3_leftRows.map Grid.ofRows
private theorem box29675_11_gram3_left_eq : splitChild? row29675Orientation.signs box29675_11_gram3_run0 0 0 1 8 (-69936830080711) false = box29675_11_gram3_left := by decide +kernel

private def box29675_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram3_run0 0 0 1 8 (-69936830080711) true).map Grid.toRows)
private def box29675_11_gram3_right : Option (Grid 12) := box29675_11_gram3_rightRows.map Grid.ofRows
private theorem box29675_11_gram3_right_eq : splitChild? row29675Orientation.signs box29675_11_gram3_run0 0 0 1 8 (-69936830080711) true = box29675_11_gram3_right := by decide +kernel

private def box29675_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram3_left.bind (run row29675Orientation.signs 2 0xb8919281))).map Grid.toRows)
private def box29675_11_gram4_run0 : Option (Grid 12) := box29675_11_gram4_run0Rows.map Grid.ofRows
private theorem box29675_11_gram4_run0_eq : (box29675_11_gram3_left.bind (run row29675Orientation.signs 2 0xb8919281)) = box29675_11_gram4_run0 := by decide +kernel

private theorem box29675_11_gram4_run : box29675_11_gram3_left.bind (run row29675Orientation.signs 2 0xb8919281) = box29675_11_gram4_run0 :=
  box29675_11_gram4_run0_eq

private def box29675_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram4_run0 0 0 0 8 (72656125637078) false).map Grid.toRows)
private def box29675_11_gram4_left : Option (Grid 12) := box29675_11_gram4_leftRows.map Grid.ofRows
private theorem box29675_11_gram4_left_eq : splitChild? row29675Orientation.signs box29675_11_gram4_run0 0 0 0 8 (72656125637078) false = box29675_11_gram4_left := by decide +kernel

private def box29675_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram4_run0 0 0 0 8 (72656125637078) true).map Grid.toRows)
private def box29675_11_gram4_right : Option (Grid 12) := box29675_11_gram4_rightRows.map Grid.ofRows
private theorem box29675_11_gram4_right_eq : splitChild? row29675Orientation.signs box29675_11_gram4_run0 0 0 0 8 (72656125637078) true = box29675_11_gram4_right := by decide +kernel

private def box29675_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740))).map Grid.toRows)
private def box29675_11_gram5_run0 : Option (Grid 12) := box29675_11_gram5_run0Rows.map Grid.ofRows
private theorem box29675_11_gram5_run0_eq : (box29675_11_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740)) = box29675_11_gram5_run0 := by decide +kernel

private theorem box29675_11_gram5_run : box29675_11_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740) = box29675_11_gram5_run0 :=
  box29675_11_gram5_run0_eq

def box29675_11_gram5 : Tree 12 := .close 6 0x106360727082608276808740
private theorem box29675_11_gram5_checked : box29675_11_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram5_run (by decide +kernel)

private theorem box29675_11_gram6_run : box29675_11_gram4_right.bind (run row29675Orientation.signs 0 0x0) = box29675_11_gram4_right :=
  run_from_zero row29675Orientation.signs 0 box29675_11_gram4_right

private def box29675_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram4_right 0 0 1 8 (-92157259918517) false).map Grid.toRows)
private def box29675_11_gram6_left : Option (Grid 12) := box29675_11_gram6_leftRows.map Grid.ofRows
private theorem box29675_11_gram6_left_eq : splitChild? row29675Orientation.signs box29675_11_gram4_right 0 0 1 8 (-92157259918517) false = box29675_11_gram6_left := by decide +kernel

private def box29675_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram4_right 0 0 1 8 (-92157259918517) true).map Grid.toRows)
private def box29675_11_gram6_right : Option (Grid 12) := box29675_11_gram6_rightRows.map Grid.ofRows
private theorem box29675_11_gram6_right_eq : splitChild? row29675Orientation.signs box29675_11_gram4_right 0 0 1 8 (-92157259918517) true = box29675_11_gram6_right := by decide +kernel

private def box29675_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram6_left.bind (run row29675Orientation.signs 7 0xb094b451b1856182b89154819081))).map Grid.toRows)
private def box29675_11_gram7_run0 : Option (Grid 12) := box29675_11_gram7_run0Rows.map Grid.ofRows
private theorem box29675_11_gram7_run0_eq : (box29675_11_gram6_left.bind (run row29675Orientation.signs 7 0xb094b451b1856182b89154819081)) = box29675_11_gram7_run0 := by decide +kernel

private theorem box29675_11_gram7_run : box29675_11_gram6_left.bind (run row29675Orientation.signs 7 0xb094b451b1856182b89154819081) = box29675_11_gram7_run0 :=
  box29675_11_gram7_run0_eq

private def box29675_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram7_run0 0 0 0 8 (94172143994236) false).map Grid.toRows)
private def box29675_11_gram7_left : Option (Grid 12) := box29675_11_gram7_leftRows.map Grid.ofRows
private theorem box29675_11_gram7_left_eq : splitChild? row29675Orientation.signs box29675_11_gram7_run0 0 0 0 8 (94172143994236) false = box29675_11_gram7_left := by decide +kernel

private def box29675_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram7_run0 0 0 0 8 (94172143994236) true).map Grid.toRows)
private def box29675_11_gram7_right : Option (Grid 12) := box29675_11_gram7_rightRows.map Grid.ofRows
private theorem box29675_11_gram7_right_eq : splitChild? row29675Orientation.signs box29675_11_gram7_run0 0 0 0 8 (94172143994236) true = box29675_11_gram7_right := by decide +kernel

private def box29675_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06276808720708260828740))).map Grid.toRows)
private def box29675_11_gram8_run0 : Option (Grid 12) := box29675_11_gram8_run0Rows.map Grid.ofRows
private theorem box29675_11_gram8_run0_eq : (box29675_11_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06276808720708260828740)) = box29675_11_gram8_run0 := by decide +kernel

private theorem box29675_11_gram8_run : box29675_11_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06276808720708260828740) = box29675_11_gram8_run0 :=
  box29675_11_gram8_run0_eq

private def box29675_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram8_run0 0 0 1 8 (-103267474837420) false).map Grid.toRows)
private def box29675_11_gram8_left : Option (Grid 12) := box29675_11_gram8_leftRows.map Grid.ofRows
private theorem box29675_11_gram8_left_eq : splitChild? row29675Orientation.signs box29675_11_gram8_run0 0 0 1 8 (-103267474837420) false = box29675_11_gram8_left := by decide +kernel

private def box29675_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram8_run0 0 0 1 8 (-103267474837420) true).map Grid.toRows)
private def box29675_11_gram8_right : Option (Grid 12) := box29675_11_gram8_rightRows.map Grid.ofRows
private theorem box29675_11_gram8_right_eq : splitChild? row29675Orientation.signs box29675_11_gram8_run0 0 0 1 8 (-103267474837420) true = box29675_11_gram8_right := by decide +kernel

private def box29675_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram8_left.bind (run row29675Orientation.signs 32 0x4321428043502130321042b721b750b740b7b7a6b485b094b7817681b851b4514251ba402130b2986187b485b185b094758471846183b8915481928190815081b85132808310))).map Grid.toRows)
private def box29675_11_gram9_run0 : Option (Grid 12) := box29675_11_gram9_run0Rows.map Grid.ofRows
private theorem box29675_11_gram9_run0_eq : (box29675_11_gram8_left.bind (run row29675Orientation.signs 32 0x4321428043502130321042b721b750b740b7b7a6b485b094b7817681b851b4514251ba402130b2986187b485b185b094758471846183b8915481928190815081b85132808310)) = box29675_11_gram9_run0 := by decide +kernel

private def box29675_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram9_run0.bind (run row29675Orientation.signs 3 0x432142804350))).map Grid.toRows)
private def box29675_11_gram9_run32 : Option (Grid 12) := box29675_11_gram9_run32Rows.map Grid.ofRows
private theorem box29675_11_gram9_run32_eq : (box29675_11_gram9_run0.bind (run row29675Orientation.signs 3 0x432142804350)) = box29675_11_gram9_run32 := by decide +kernel

private theorem box29675_11_gram9_run : box29675_11_gram8_left.bind (run row29675Orientation.signs 35 0x4321428043502130321042b721b750b740b7b7a6b485b094b7817681b851b4514251ba402130b2986187b485b185b094758471846183b8915481928190815081b85132808310) = box29675_11_gram9_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0x4321428043502130321042b721b750b740b7b7a6b485b094b7817681b851b4514251ba402130b2986187b485b185b094758471846183b8915481928190815081b85132808310 box29675_11_gram9_run0_eq (box29675_11_gram9_run32_eq)

def box29675_11_gram9 : Tree 12 := .close 35 0x4321428043502130321042b721b750b740b7b7a6b485b094b7817681b851b4514251ba402130b2986187b485b185b094758471846183b8915481928190815081b85132808310
private theorem box29675_11_gram9_checked : box29675_11_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram9_run (by decide +kernel)

private def box29675_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram8_right.bind (run row29675Orientation.signs 26 0x20b5b274b074b470b740b7a6b485b87176804280ba404287b7a6b09471847082b7817680a470ba408740b485718454814081b851))).map Grid.toRows)
private def box29675_11_gram10_run0 : Option (Grid 12) := box29675_11_gram10_run0Rows.map Grid.ofRows
private theorem box29675_11_gram10_run0_eq : (box29675_11_gram8_right.bind (run row29675Orientation.signs 26 0x20b5b274b074b470b740b7a6b485b87176804280ba404287b7a6b09471847082b7817680a470ba408740b485718454814081b851)) = box29675_11_gram10_run0 := by decide +kernel

private theorem box29675_11_gram10_run : box29675_11_gram8_right.bind (run row29675Orientation.signs 26 0x20b5b274b074b470b740b7a6b485b87176804280ba404287b7a6b09471847082b7817680a470ba408740b485718454814081b851) = box29675_11_gram10_run0 :=
  box29675_11_gram10_run0_eq

def box29675_11_gram10 : Tree 12 := .close 26 0x20b5b274b074b470b740b7a6b485b87176804280ba404287b7a6b09471847082b7817680a470ba408740b485718454814081b851
private theorem box29675_11_gram10_checked : box29675_11_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram10_run (by decide +kernel)

def box29675_11_gram8 : Tree 12 := .split 8 0xb7a6ba40b06276808720708260828740 1 8 (-103267474837420) box29675_11_gram9 box29675_11_gram10
private theorem box29675_11_gram8_checked : box29675_11_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram8_run box29675_11_gram8_left_eq box29675_11_gram8_right_eq box29675_11_gram9_checked box29675_11_gram10_checked

private def box29675_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram7_right.bind (run row29675Orientation.signs 5 0x43507184908150818740))).map Grid.toRows)
private def box29675_11_gram11_run0 : Option (Grid 12) := box29675_11_gram11_run0Rows.map Grid.ofRows
private theorem box29675_11_gram11_run0_eq : (box29675_11_gram7_right.bind (run row29675Orientation.signs 5 0x43507184908150818740)) = box29675_11_gram11_run0 := by decide +kernel

private theorem box29675_11_gram11_run : box29675_11_gram7_right.bind (run row29675Orientation.signs 5 0x43507184908150818740) = box29675_11_gram11_run0 :=
  box29675_11_gram11_run0_eq

private def box29675_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram11_run0 0 0 1 8 (-103267474837420) false).map Grid.toRows)
private def box29675_11_gram11_left : Option (Grid 12) := box29675_11_gram11_leftRows.map Grid.ofRows
private theorem box29675_11_gram11_left_eq : splitChild? row29675Orientation.signs box29675_11_gram11_run0 0 0 1 8 (-103267474837420) false = box29675_11_gram11_left := by decide +kernel

private def box29675_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram11_run0 0 0 1 8 (-103267474837420) true).map Grid.toRows)
private def box29675_11_gram11_right : Option (Grid 12) := box29675_11_gram11_rightRows.map Grid.ofRows
private theorem box29675_11_gram11_right_eq : splitChild? row29675Orientation.signs box29675_11_gram11_run0 0 0 1 8 (-103267474837420) true = box29675_11_gram11_right := by decide +kernel

private def box29675_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram11_left.bind (run row29675Orientation.signs 27 0xb74040b7b7a6b485b0a4b094b052b7817681b851b45150414031b7a0b4a0ba40b185b094718461836182b89154814381908187218310))).map Grid.toRows)
private def box29675_11_gram12_run0 : Option (Grid 12) := box29675_11_gram12_run0Rows.map Grid.ofRows
private theorem box29675_11_gram12_run0_eq : (box29675_11_gram11_left.bind (run row29675Orientation.signs 27 0xb74040b7b7a6b485b0a4b094b052b7817681b851b45150414031b7a0b4a0ba40b185b094718461836182b89154814381908187218310)) = box29675_11_gram12_run0 := by decide +kernel

private theorem box29675_11_gram12_run : box29675_11_gram11_left.bind (run row29675Orientation.signs 27 0xb74040b7b7a6b485b0a4b094b052b7817681b851b45150414031b7a0b4a0ba40b185b094718461836182b89154814381908187218310) = box29675_11_gram12_run0 :=
  box29675_11_gram12_run0_eq

def box29675_11_gram12 : Tree 12 := .close 27 0xb74040b7b7a6b485b0a4b094b052b7817681b851b45150414031b7a0b4a0ba40b185b094718461836182b89154814381908187218310
private theorem box29675_11_gram12_checked : box29675_11_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram12_run (by decide +kernel)

private def box29675_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram11_right.bind (run row29675Orientation.signs 18 0x7540b7a653417680a470ba408740b0944031435040314350b4857584548143815081b851))).map Grid.toRows)
private def box29675_11_gram13_run0 : Option (Grid 12) := box29675_11_gram13_run0Rows.map Grid.ofRows
private theorem box29675_11_gram13_run0_eq : (box29675_11_gram11_right.bind (run row29675Orientation.signs 18 0x7540b7a653417680a470ba408740b0944031435040314350b4857584548143815081b851)) = box29675_11_gram13_run0 := by decide +kernel

private theorem box29675_11_gram13_run : box29675_11_gram11_right.bind (run row29675Orientation.signs 18 0x7540b7a653417680a470ba408740b0944031435040314350b4857584548143815081b851) = box29675_11_gram13_run0 :=
  box29675_11_gram13_run0_eq

private def box29675_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram13_run0 0 0 0 8 (104930153172815) false).map Grid.toRows)
private def box29675_11_gram13_left : Option (Grid 12) := box29675_11_gram13_leftRows.map Grid.ofRows
private theorem box29675_11_gram13_left_eq : splitChild? row29675Orientation.signs box29675_11_gram13_run0 0 0 0 8 (104930153172815) false = box29675_11_gram13_left := by decide +kernel

private def box29675_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram13_run0 0 0 0 8 (104930153172815) true).map Grid.toRows)
private def box29675_11_gram13_right : Option (Grid 12) := box29675_11_gram13_rightRows.map Grid.ofRows
private theorem box29675_11_gram13_right_eq : splitChild? row29675Orientation.signs box29675_11_gram13_run0 0 0 0 8 (104930153172815) true = box29675_11_gram13_right := by decide +kernel

private def box29675_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram13_left.bind (run row29675Orientation.signs 25 0x42b7b485b84142b0b4a0b2804280b870a470b7408740b075758442314031b74021308720b7a6b78143817680328087408310))).map Grid.toRows)
private def box29675_11_gram14_run0 : Option (Grid 12) := box29675_11_gram14_run0Rows.map Grid.ofRows
private theorem box29675_11_gram14_run0_eq : (box29675_11_gram13_left.bind (run row29675Orientation.signs 25 0x42b7b485b84142b0b4a0b2804280b870a470b7408740b075758442314031b74021308720b7a6b78143817680328087408310)) = box29675_11_gram14_run0 := by decide +kernel

private theorem box29675_11_gram14_run : box29675_11_gram13_left.bind (run row29675Orientation.signs 25 0x42b7b485b84142b0b4a0b2804280b870a470b7408740b075758442314031b74021308720b7a6b78143817680328087408310) = box29675_11_gram14_run0 :=
  box29675_11_gram14_run0_eq

def box29675_11_gram14 : Tree 12 := .close 25 0x42b7b485b84142b0b4a0b2804280b870a470b7408740b075758442314031b74021308720b7a6b78143817680328087408310
private theorem box29675_11_gram14_checked : box29675_11_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram14_run (by decide +kernel)

private def box29675_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram13_right.bind (run row29675Orientation.signs 32 0xb572b27175b0b7a0b250b7407540b185b0755283b052b84153415041403175b0b7a0b4a07540b075b09475847184528321835083b781438190815081328087408310))).map Grid.toRows)
private def box29675_11_gram15_run0 : Option (Grid 12) := box29675_11_gram15_run0Rows.map Grid.ofRows
private theorem box29675_11_gram15_run0_eq : (box29675_11_gram13_right.bind (run row29675Orientation.signs 32 0xb572b27175b0b7a0b250b7407540b185b0755283b052b84153415041403175b0b7a0b4a07540b075b09475847184528321835083b781438190815081328087408310)) = box29675_11_gram15_run0 := by decide +kernel

private def box29675_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram15_run0.bind (run row29675Orientation.signs 1 0xb572))).map Grid.toRows)
private def box29675_11_gram15_run32 : Option (Grid 12) := box29675_11_gram15_run32Rows.map Grid.ofRows
private theorem box29675_11_gram15_run32_eq : (box29675_11_gram15_run0.bind (run row29675Orientation.signs 1 0xb572)) = box29675_11_gram15_run32 := by decide +kernel

private theorem box29675_11_gram15_run : box29675_11_gram13_right.bind (run row29675Orientation.signs 33 0xb572b27175b0b7a0b250b7407540b185b0755283b052b84153415041403175b0b7a0b4a07540b075b09475847184528321835083b781438190815081328087408310) = box29675_11_gram15_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0xb572b27175b0b7a0b250b7407540b185b0755283b052b84153415041403175b0b7a0b4a07540b075b09475847184528321835083b781438190815081328087408310 box29675_11_gram15_run0_eq (box29675_11_gram15_run32_eq)

def box29675_11_gram15 : Tree 12 := .close 33 0xb572b27175b0b7a0b250b7407540b185b0755283b052b84153415041403175b0b7a0b4a07540b075b09475847184528321835083b781438190815081328087408310
private theorem box29675_11_gram15_checked : box29675_11_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram15_run (by decide +kernel)

def box29675_11_gram13 : Tree 12 := .split 18 0x7540b7a653417680a470ba408740b0944031435040314350b4857584548143815081b851 0 8 (104930153172815) box29675_11_gram14 box29675_11_gram15
private theorem box29675_11_gram13_checked : box29675_11_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram13_run box29675_11_gram13_left_eq box29675_11_gram13_right_eq box29675_11_gram14_checked box29675_11_gram15_checked

def box29675_11_gram11 : Tree 12 := .split 5 0x43507184908150818740 1 8 (-103267474837420) box29675_11_gram12 box29675_11_gram13
private theorem box29675_11_gram11_checked : box29675_11_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram11_run box29675_11_gram11_left_eq box29675_11_gram11_right_eq box29675_11_gram12_checked box29675_11_gram13_checked

def box29675_11_gram7 : Tree 12 := .split 7 0xb094b451b1856182b89154819081 0 8 (94172143994236) box29675_11_gram8 box29675_11_gram11
private theorem box29675_11_gram7_checked : box29675_11_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram7_run box29675_11_gram7_left_eq box29675_11_gram7_right_eq box29675_11_gram8_checked box29675_11_gram11_checked

private theorem box29675_11_gram16_run : box29675_11_gram6_right.bind (run row29675Orientation.signs 0 0x0) = box29675_11_gram6_right :=
  run_from_zero row29675Orientation.signs 0 box29675_11_gram6_right

private def box29675_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram6_right 0 0 0 8 (94172143994236) false).map Grid.toRows)
private def box29675_11_gram16_left : Option (Grid 12) := box29675_11_gram16_leftRows.map Grid.ofRows
private theorem box29675_11_gram16_left_eq : splitChild? row29675Orientation.signs box29675_11_gram6_right 0 0 0 8 (94172143994236) false = box29675_11_gram16_left := by decide +kernel

private def box29675_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram6_right 0 0 0 8 (94172143994236) true).map Grid.toRows)
private def box29675_11_gram16_right : Option (Grid 12) := box29675_11_gram16_rightRows.map Grid.ofRows
private theorem box29675_11_gram16_right_eq : splitChild? row29675Orientation.signs box29675_11_gram6_right 0 0 0 8 (94172143994236) true = box29675_11_gram16_right := by decide +kernel

private def box29675_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram16_left.bind (run row29675Orientation.signs 5 0x70826082874087204081))).map Grid.toRows)
private def box29675_11_gram17_run0 : Option (Grid 12) := box29675_11_gram17_run0Rows.map Grid.ofRows
private theorem box29675_11_gram17_run0_eq : (box29675_11_gram16_left.bind (run row29675Orientation.signs 5 0x70826082874087204081)) = box29675_11_gram17_run0 := by decide +kernel

private theorem box29675_11_gram17_run : box29675_11_gram16_left.bind (run row29675Orientation.signs 5 0x70826082874087204081) = box29675_11_gram17_run0 :=
  box29675_11_gram17_run0_eq

private def box29675_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram17_run0 0 0 1 8 (-81047044999614) false).map Grid.toRows)
private def box29675_11_gram17_left : Option (Grid 12) := box29675_11_gram17_leftRows.map Grid.ofRows
private theorem box29675_11_gram17_left_eq : splitChild? row29675Orientation.signs box29675_11_gram17_run0 0 0 1 8 (-81047044999614) false = box29675_11_gram17_left := by decide +kernel

private def box29675_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram17_run0 0 0 1 8 (-81047044999614) true).map Grid.toRows)
private def box29675_11_gram17_right : Option (Grid 12) := box29675_11_gram17_rightRows.map Grid.ofRows
private theorem box29675_11_gram17_right_eq : splitChild? row29675Orientation.signs box29675_11_gram17_run0 0 0 1 8 (-81047044999614) true = box29675_11_gram17_right := by decide +kernel

private def box29675_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081))).map Grid.toRows)
private def box29675_11_gram18_run0 : Option (Grid 12) := box29675_11_gram18_run0Rows.map Grid.ofRows
private theorem box29675_11_gram18_run0_eq : (box29675_11_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081)) = box29675_11_gram18_run0 := by decide +kernel

private theorem box29675_11_gram18_run : box29675_11_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081) = box29675_11_gram18_run0 :=
  box29675_11_gram18_run0_eq

def box29675_11_gram18 : Tree 12 := .close 6 0x106360727082768087404081
private theorem box29675_11_gram18_checked : box29675_11_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram18_run (by decide +kernel)

private def box29675_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081))).map Grid.toRows)
private def box29675_11_gram19_run0 : Option (Grid 12) := box29675_11_gram19_run0Rows.map Grid.ofRows
private theorem box29675_11_gram19_run0_eq : (box29675_11_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081)) = box29675_11_gram19_run0 := by decide +kernel

private theorem box29675_11_gram19_run : box29675_11_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081) = box29675_11_gram19_run0 :=
  box29675_11_gram19_run0_eq

def box29675_11_gram19 : Tree 12 := .close 6 0x106360727082768087404081
private theorem box29675_11_gram19_checked : box29675_11_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram19_run (by decide +kernel)

def box29675_11_gram17 : Tree 12 := .split 5 0x70826082874087204081 1 8 (-81047044999614) box29675_11_gram18 box29675_11_gram19
private theorem box29675_11_gram17_checked : box29675_11_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram17_run box29675_11_gram17_left_eq box29675_11_gram17_right_eq box29675_11_gram18_checked box29675_11_gram19_checked

private def box29675_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram16_right.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_11_gram20_run0 : Option (Grid 12) := box29675_11_gram20_run0Rows.map Grid.ofRows
private theorem box29675_11_gram20_run0_eq : (box29675_11_gram16_right.bind (run row29675Orientation.signs 1 0x9081)) = box29675_11_gram20_run0 := by decide +kernel

private theorem box29675_11_gram20_run : box29675_11_gram16_right.bind (run row29675Orientation.signs 1 0x9081) = box29675_11_gram20_run0 :=
  box29675_11_gram20_run0_eq

private def box29675_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram20_run0 0 0 1 8 (-81047044999614) false).map Grid.toRows)
private def box29675_11_gram20_left : Option (Grid 12) := box29675_11_gram20_leftRows.map Grid.ofRows
private theorem box29675_11_gram20_left_eq : splitChild? row29675Orientation.signs box29675_11_gram20_run0 0 0 1 8 (-81047044999614) false = box29675_11_gram20_left := by decide +kernel

private def box29675_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram20_run0 0 0 1 8 (-81047044999614) true).map Grid.toRows)
private def box29675_11_gram20_right : Option (Grid 12) := box29675_11_gram20_rightRows.map Grid.ofRows
private theorem box29675_11_gram20_right_eq : splitChild? row29675Orientation.signs box29675_11_gram20_run0 0 0 1 8 (-81047044999614) true = box29675_11_gram20_right := by decide +kernel

private def box29675_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram20_left.bind (run row29675Orientation.signs 8 0x95414350b485b1856182b89154815081))).map Grid.toRows)
private def box29675_11_gram21_run0 : Option (Grid 12) := box29675_11_gram21_run0Rows.map Grid.ofRows
private theorem box29675_11_gram21_run0_eq : (box29675_11_gram20_left.bind (run row29675Orientation.signs 8 0x95414350b485b1856182b89154815081)) = box29675_11_gram21_run0 := by decide +kernel

private theorem box29675_11_gram21_run : box29675_11_gram20_left.bind (run row29675Orientation.signs 8 0x95414350b485b1856182b89154815081) = box29675_11_gram21_run0 :=
  box29675_11_gram21_run0_eq

private def box29675_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram21_run0 0 0 0 8 (104930153172815) false).map Grid.toRows)
private def box29675_11_gram21_left : Option (Grid 12) := box29675_11_gram21_leftRows.map Grid.ofRows
private theorem box29675_11_gram21_left_eq : splitChild? row29675Orientation.signs box29675_11_gram21_run0 0 0 0 8 (104930153172815) false = box29675_11_gram21_left := by decide +kernel

private def box29675_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram21_run0 0 0 0 8 (104930153172815) true).map Grid.toRows)
private def box29675_11_gram21_right : Option (Grid 12) := box29675_11_gram21_rightRows.map Grid.ofRows
private theorem box29675_11_gram21_right_eq : splitChild? row29675Orientation.signs box29675_11_gram21_run0 0 0 0 8 (104930153172815) true = box29675_11_gram21_right := by decide +kernel

private def box29675_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram21_left.bind (run row29675Orientation.signs 6 0x768021307184328087208310))).map Grid.toRows)
private def box29675_11_gram22_run0 : Option (Grid 12) := box29675_11_gram22_run0Rows.map Grid.ofRows
private theorem box29675_11_gram22_run0_eq : (box29675_11_gram21_left.bind (run row29675Orientation.signs 6 0x768021307184328087208310)) = box29675_11_gram22_run0 := by decide +kernel

private theorem box29675_11_gram22_run : box29675_11_gram21_left.bind (run row29675Orientation.signs 6 0x768021307184328087208310) = box29675_11_gram22_run0 :=
  box29675_11_gram22_run0_eq

private def box29675_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram22_run0 0 0 1 8 (-86602152459066) false).map Grid.toRows)
private def box29675_11_gram22_left : Option (Grid 12) := box29675_11_gram22_leftRows.map Grid.ofRows
private theorem box29675_11_gram22_left_eq : splitChild? row29675Orientation.signs box29675_11_gram22_run0 0 0 1 8 (-86602152459066) false = box29675_11_gram22_left := by decide +kernel

private def box29675_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram22_run0 0 0 1 8 (-86602152459066) true).map Grid.toRows)
private def box29675_11_gram22_right : Option (Grid 12) := box29675_11_gram22_rightRows.map Grid.ofRows
private theorem box29675_11_gram22_right_eq : splitChild? row29675Orientation.signs box29675_11_gram22_run0 0 0 1 8 (-86602152459066) true = box29675_11_gram22_right := by decide +kernel

private def box29675_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram22_left.bind (run row29675Orientation.signs 32 0x705475b2b7525281b271b2612180b740b7a675847184618421846472b0526432b781b7a076804280ba408740b485b185b0945084618342536182b89154814381908150814081))).map Grid.toRows)
private def box29675_11_gram23_run0 : Option (Grid 12) := box29675_11_gram23_run0Rows.map Grid.ofRows
private theorem box29675_11_gram23_run0_eq : (box29675_11_gram22_left.bind (run row29675Orientation.signs 32 0x705475b2b7525281b271b2612180b740b7a675847184618421846472b0526432b781b7a076804280ba408740b485b185b0945084618342536182b89154814381908150814081)) = box29675_11_gram23_run0 := by decide +kernel

private def box29675_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram23_run0.bind (run row29675Orientation.signs 3 0x705475b2b752))).map Grid.toRows)
private def box29675_11_gram23_run32 : Option (Grid 12) := box29675_11_gram23_run32Rows.map Grid.ofRows
private theorem box29675_11_gram23_run32_eq : (box29675_11_gram23_run0.bind (run row29675Orientation.signs 3 0x705475b2b752)) = box29675_11_gram23_run32 := by decide +kernel

private theorem box29675_11_gram23_run : box29675_11_gram22_left.bind (run row29675Orientation.signs 35 0x705475b2b7525281b271b2612180b740b7a675847184618421846472b0526432b781b7a076804280ba408740b485b185b0945084618342536182b89154814381908150814081) = box29675_11_gram23_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0x705475b2b7525281b271b2612180b740b7a675847184618421846472b0526432b781b7a076804280ba408740b485b185b0945084618342536182b89154814381908150814081 box29675_11_gram23_run0_eq (box29675_11_gram23_run32_eq)

def box29675_11_gram23 : Tree 12 := .close 35 0x705475b2b7525281b271b2612180b740b7a675847184618421846472b0526432b781b7a076804280ba408740b485b185b0945084618342536182b89154814381908150814081
private theorem box29675_11_gram23_checked : box29675_11_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram23_run (by decide +kernel)

private def box29675_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram22_right.bind (run row29675Orientation.signs 32 0x95b7b7a6758497a37352b78176215321978076807380ba40a940874075408720b485b0947584618450849083b792978290827082647271626432613295819481548192815281428140814251b8218721328021808310))).map Grid.toRows)
private def box29675_11_gram24_run0 : Option (Grid 12) := box29675_11_gram24_run0Rows.map Grid.ofRows
private theorem box29675_11_gram24_run0_eq : (box29675_11_gram22_right.bind (run row29675Orientation.signs 32 0x95b7b7a6758497a37352b78176215321978076807380ba40a940874075408720b485b0947584618450849083b792978290827082647271626432613295819481548192815281428140814251b8218721328021808310)) = box29675_11_gram24_run0 := by decide +kernel

private def box29675_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram24_run0.bind (run row29675Orientation.signs 11 0x95b7b7a6758497a37352b78176215321978076807380))).map Grid.toRows)
private def box29675_11_gram24_run32 : Option (Grid 12) := box29675_11_gram24_run32Rows.map Grid.ofRows
private theorem box29675_11_gram24_run32_eq : (box29675_11_gram24_run0.bind (run row29675Orientation.signs 11 0x95b7b7a6758497a37352b78176215321978076807380)) = box29675_11_gram24_run32 := by decide +kernel

private theorem box29675_11_gram24_run : box29675_11_gram22_right.bind (run row29675Orientation.signs 43 0x95b7b7a6758497a37352b78176215321978076807380ba40a940874075408720b485b0947584618450849083b792978290827082647271626432613295819481548192815281428140814251b8218721328021808310) = box29675_11_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0x95b7b7a6758497a37352b78176215321978076807380ba40a940874075408720b485b0947584618450849083b792978290827082647271626432613295819481548192815281428140814251b8218721328021808310 box29675_11_gram24_run0_eq (box29675_11_gram24_run32_eq)

def box29675_11_gram24 : Tree 12 := .close 43 0x95b7b7a6758497a37352b78176215321978076807380ba40a940874075408720b485b0947584618450849083b792978290827082647271626432613295819481548192815281428140814251b8218721328021808310
private theorem box29675_11_gram24_checked : box29675_11_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram24_run (by decide +kernel)

def box29675_11_gram22 : Tree 12 := .split 6 0x768021307184328087208310 1 8 (-86602152459066) box29675_11_gram23 box29675_11_gram24
private theorem box29675_11_gram22_checked : box29675_11_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram22_run box29675_11_gram22_left_eq box29675_11_gram22_right_eq box29675_11_gram23_checked box29675_11_gram24_checked

private def box29675_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram21_right.bind (run row29675Orientation.signs 6 0x874040314381908132808310))).map Grid.toRows)
private def box29675_11_gram25_run0 : Option (Grid 12) := box29675_11_gram25_run0Rows.map Grid.ofRows
private theorem box29675_11_gram25_run0_eq : (box29675_11_gram21_right.bind (run row29675Orientation.signs 6 0x874040314381908132808310)) = box29675_11_gram25_run0 := by decide +kernel

private theorem box29675_11_gram25_run : box29675_11_gram21_right.bind (run row29675Orientation.signs 6 0x874040314381908132808310) = box29675_11_gram25_run0 :=
  box29675_11_gram25_run0_eq

private def box29675_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram25_run0 0 0 1 8 (-86602152459066) false).map Grid.toRows)
private def box29675_11_gram25_left : Option (Grid 12) := box29675_11_gram25_leftRows.map Grid.ofRows
private theorem box29675_11_gram25_left_eq : splitChild? row29675Orientation.signs box29675_11_gram25_run0 0 0 1 8 (-86602152459066) false = box29675_11_gram25_left := by decide +kernel

private def box29675_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram25_run0 0 0 1 8 (-86602152459066) true).map Grid.toRows)
private def box29675_11_gram25_right : Option (Grid 12) := box29675_11_gram25_rightRows.map Grid.ofRows
private theorem box29675_11_gram25_right_eq : splitChild? row29675Orientation.signs box29675_11_gram25_run0 0 0 1 8 (-86602152459066) true = box29675_11_gram25_right := by decide +kernel

private def box29675_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram25_left.bind (run row29675Orientation.signs 32 0xb275b27442b0b7a0b4a0b250b740b075b05250314280a470b7407540b7a6b485b7817681b8515341504142314031b7a0ba40b485b185b094758471846183b891548143819081508121808310))).map Grid.toRows)
private def box29675_11_gram26_run0 : Option (Grid 12) := box29675_11_gram26_run0Rows.map Grid.ofRows
private theorem box29675_11_gram26_run0_eq : (box29675_11_gram25_left.bind (run row29675Orientation.signs 32 0xb275b27442b0b7a0b4a0b250b740b075b05250314280a470b7407540b7a6b485b7817681b8515341504142314031b7a0ba40b485b185b094758471846183b891548143819081508121808310)) = box29675_11_gram26_run0 := by decide +kernel

private def box29675_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram26_run0.bind (run row29675Orientation.signs 6 0xb275b27442b0b7a0b4a0b250))).map Grid.toRows)
private def box29675_11_gram26_run32 : Option (Grid 12) := box29675_11_gram26_run32Rows.map Grid.ofRows
private theorem box29675_11_gram26_run32_eq : (box29675_11_gram26_run0.bind (run row29675Orientation.signs 6 0xb275b27442b0b7a0b4a0b250)) = box29675_11_gram26_run32 := by decide +kernel

private theorem box29675_11_gram26_run : box29675_11_gram25_left.bind (run row29675Orientation.signs 38 0xb275b27442b0b7a0b4a0b250b740b075b05250314280a470b7407540b7a6b485b7817681b8515341504142314031b7a0ba40b485b185b094758471846183b891548143819081508121808310) = box29675_11_gram26_run32 :=
  run_from_eq row29675Orientation.signs 32 6 0xb275b27442b0b7a0b4a0b250b740b075b05250314280a470b7407540b7a6b485b7817681b8515341504142314031b7a0ba40b485b185b094758471846183b891548143819081508121808310 box29675_11_gram26_run0_eq (box29675_11_gram26_run32_eq)

def box29675_11_gram26 : Tree 12 := .close 38 0xb275b27442b0b7a0b4a0b250b740b075b05250314280a470b7407540b7a6b485b7817681b8515341504142314031b7a0ba40b485b185b094758471846183b891548143819081508121808310
private theorem box29675_11_gram26_checked : box29675_11_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram26_run (by decide +kernel)

private def box29675_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram25_right.bind (run row29675Orientation.signs 15 0xba40b7a671847680a470ba408740b094425353414031548143815081b851))).map Grid.toRows)
private def box29675_11_gram27_run0 : Option (Grid 12) := box29675_11_gram27_run0Rows.map Grid.ofRows
private theorem box29675_11_gram27_run0_eq : (box29675_11_gram25_right.bind (run row29675Orientation.signs 15 0xba40b7a671847680a470ba408740b094425353414031548143815081b851)) = box29675_11_gram27_run0 := by decide +kernel

private theorem box29675_11_gram27_run : box29675_11_gram25_right.bind (run row29675Orientation.signs 15 0xba40b7a671847680a470ba408740b094425353414031548143815081b851) = box29675_11_gram27_run0 :=
  box29675_11_gram27_run0_eq

private def box29675_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram27_run0 0 0 0 8 (110309157762104) false).map Grid.toRows)
private def box29675_11_gram27_left : Option (Grid 12) := box29675_11_gram27_leftRows.map Grid.ofRows
private theorem box29675_11_gram27_left_eq : splitChild? row29675Orientation.signs box29675_11_gram27_run0 0 0 0 8 (110309157762104) false = box29675_11_gram27_left := by decide +kernel

private def box29675_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram27_run0 0 0 0 8 (110309157762104) true).map Grid.toRows)
private def box29675_11_gram27_right : Option (Grid 12) := box29675_11_gram27_rightRows.map Grid.ofRows
private theorem box29675_11_gram27_right_eq : splitChild? row29675Orientation.signs box29675_11_gram27_run0 0 0 0 8 (110309157762104) true = box29675_11_gram27_right := by decide +kernel

private def box29675_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram27_left.bind (run row29675Orientation.signs 29 0x507475b27062b75252815081b271b2612180b75075402130b7a6b094758461846084508461839083647264326032b78140817680428032808310))).map Grid.toRows)
private def box29675_11_gram28_run0 : Option (Grid 12) := box29675_11_gram28_run0Rows.map Grid.ofRows
private theorem box29675_11_gram28_run0_eq : (box29675_11_gram27_left.bind (run row29675Orientation.signs 29 0x507475b27062b75252815081b271b2612180b75075402130b7a6b094758461846084508461839083647264326032b78140817680428032808310)) = box29675_11_gram28_run0 := by decide +kernel

private theorem box29675_11_gram28_run : box29675_11_gram27_left.bind (run row29675Orientation.signs 29 0x507475b27062b75252815081b271b2612180b75075402130b7a6b094758461846084508461839083647264326032b78140817680428032808310) = box29675_11_gram28_run0 :=
  box29675_11_gram28_run0_eq

def box29675_11_gram28 : Tree 12 := .close 29 0x507475b27062b75252815081b271b2612180b75075402130b7a6b094758461846084508461839083647264326032b78140817680428032808310
private theorem box29675_11_gram28_checked : box29675_11_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram28_run (by decide +kernel)

private def box29675_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram27_right.bind (run row29675Orientation.signs 30 0xb274b472b7a0b280b840b740b485b0757584b4a04280b8708740b7a6b075b09440317680b750b7a675846032b7814381908150817680328087408310))).map Grid.toRows)
private def box29675_11_gram29_run0 : Option (Grid 12) := box29675_11_gram29_run0Rows.map Grid.ofRows
private theorem box29675_11_gram29_run0_eq : (box29675_11_gram27_right.bind (run row29675Orientation.signs 30 0xb274b472b7a0b280b840b740b485b0757584b4a04280b8708740b7a6b075b09440317680b750b7a675846032b7814381908150817680328087408310)) = box29675_11_gram29_run0 := by decide +kernel

private theorem box29675_11_gram29_run : box29675_11_gram27_right.bind (run row29675Orientation.signs 30 0xb274b472b7a0b280b840b740b485b0757584b4a04280b8708740b7a6b075b09440317680b750b7a675846032b7814381908150817680328087408310) = box29675_11_gram29_run0 :=
  box29675_11_gram29_run0_eq

def box29675_11_gram29 : Tree 12 := .close 30 0xb274b472b7a0b280b840b740b485b0757584b4a04280b8708740b7a6b075b09440317680b750b7a675846032b7814381908150817680328087408310
private theorem box29675_11_gram29_checked : box29675_11_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram29_run (by decide +kernel)

def box29675_11_gram27 : Tree 12 := .split 15 0xba40b7a671847680a470ba408740b094425353414031548143815081b851 0 8 (110309157762104) box29675_11_gram28 box29675_11_gram29
private theorem box29675_11_gram27_checked : box29675_11_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram27_run box29675_11_gram27_left_eq box29675_11_gram27_right_eq box29675_11_gram28_checked box29675_11_gram29_checked

def box29675_11_gram25 : Tree 12 := .split 6 0x874040314381908132808310 1 8 (-86602152459066) box29675_11_gram26 box29675_11_gram27
private theorem box29675_11_gram25_checked : box29675_11_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram25_run box29675_11_gram25_left_eq box29675_11_gram25_right_eq box29675_11_gram26_checked box29675_11_gram27_checked

def box29675_11_gram21 : Tree 12 := .split 8 0x95414350b485b1856182b89154815081 0 8 (104930153172815) box29675_11_gram22 box29675_11_gram25
private theorem box29675_11_gram21_checked : box29675_11_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram21_run box29675_11_gram21_left_eq box29675_11_gram21_right_eq box29675_11_gram22_checked box29675_11_gram25_checked

private def box29675_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481))).map Grid.toRows)
private def box29675_11_gram30_run0 : Option (Grid 12) := box29675_11_gram30_run0Rows.map Grid.ofRows
private theorem box29675_11_gram30_run0_eq : (box29675_11_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481)) = box29675_11_gram30_run0 := by decide +kernel

private theorem box29675_11_gram30_run : box29675_11_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481) = box29675_11_gram30_run0 :=
  box29675_11_gram30_run0_eq

private def box29675_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram30_run0 0 0 0 8 (104930153172815) false).map Grid.toRows)
private def box29675_11_gram30_left : Option (Grid 12) := box29675_11_gram30_leftRows.map Grid.ofRows
private theorem box29675_11_gram30_left_eq : splitChild? row29675Orientation.signs box29675_11_gram30_run0 0 0 0 8 (104930153172815) false = box29675_11_gram30_left := by decide +kernel

private def box29675_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram30_run0 0 0 0 8 (104930153172815) true).map Grid.toRows)
private def box29675_11_gram30_right : Option (Grid 12) := box29675_11_gram30_rightRows.map Grid.ofRows
private theorem box29675_11_gram30_right_eq : splitChild? row29675Orientation.signs box29675_11_gram30_run0 0 0 0 8 (104930153172815) true = box29675_11_gram30_right := by decide +kernel

private def box29675_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram30_left.bind (run row29675Orientation.signs 32 0x21b6b275b165758461846572b75064a7b7a67680a4806480ba40a84087407584a893b792708261526432613292815281428150812180a470a940974087402130b09450846583908342539782608243814081328087208310))).map Grid.toRows)
private def box29675_11_gram31_run0 : Option (Grid 12) := box29675_11_gram31_run0Rows.map Grid.ofRows
private theorem box29675_11_gram31_run0_eq : (box29675_11_gram30_left.bind (run row29675Orientation.signs 32 0x21b6b275b165758461846572b75064a7b7a67680a4806480ba40a84087407584a893b792708261526432613292815281428150812180a470a940974087402130b09450846583908342539782608243814081328087208310)) = box29675_11_gram31_run0 := by decide +kernel

private def box29675_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram31_run0.bind (run row29675Orientation.signs 12 0x21b6b275b165758461846572b75064a7b7a67680a4806480))).map Grid.toRows)
private def box29675_11_gram31_run32 : Option (Grid 12) := box29675_11_gram31_run32Rows.map Grid.ofRows
private theorem box29675_11_gram31_run32_eq : (box29675_11_gram31_run0.bind (run row29675Orientation.signs 12 0x21b6b275b165758461846572b75064a7b7a67680a4806480)) = box29675_11_gram31_run32 := by decide +kernel

private theorem box29675_11_gram31_run : box29675_11_gram30_left.bind (run row29675Orientation.signs 44 0x21b6b275b165758461846572b75064a7b7a67680a4806480ba40a84087407584a893b792708261526432613292815281428150812180a470a940974087402130b09450846583908342539782608243814081328087208310) = box29675_11_gram31_run32 :=
  run_from_eq row29675Orientation.signs 32 12 0x21b6b275b165758461846572b75064a7b7a67680a4806480ba40a84087407584a893b792708261526432613292815281428150812180a470a940974087402130b09450846583908342539782608243814081328087208310 box29675_11_gram31_run0_eq (box29675_11_gram31_run32_eq)

def box29675_11_gram31 : Tree 12 := .close 44 0x21b6b275b165758461846572b75064a7b7a67680a4806480ba40a84087407584a893b792708261526432613292815281428150812180a470a940974087402130b09450846583908342539782608243814081328087208310
private theorem box29675_11_gram31_checked : box29675_11_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram31_run (by decide +kernel)

private def box29675_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram30_right.bind (run row29675Orientation.signs 8 0xa4704031435021304381508132808310))).map Grid.toRows)
private def box29675_11_gram32_run0 : Option (Grid 12) := box29675_11_gram32_run0Rows.map Grid.ofRows
private theorem box29675_11_gram32_run0_eq : (box29675_11_gram30_right.bind (run row29675Orientation.signs 8 0xa4704031435021304381508132808310)) = box29675_11_gram32_run0 := by decide +kernel

private theorem box29675_11_gram32_run : box29675_11_gram30_right.bind (run row29675Orientation.signs 8 0xa4704031435021304381508132808310) = box29675_11_gram32_run0 :=
  box29675_11_gram32_run0_eq

private def box29675_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram32_run0 0 0 1 8 (-75491937540163) false).map Grid.toRows)
private def box29675_11_gram32_left : Option (Grid 12) := box29675_11_gram32_leftRows.map Grid.ofRows
private theorem box29675_11_gram32_left_eq : splitChild? row29675Orientation.signs box29675_11_gram32_run0 0 0 1 8 (-75491937540163) false = box29675_11_gram32_left := by decide +kernel

private def box29675_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_11_gram32_run0 0 0 1 8 (-75491937540163) true).map Grid.toRows)
private def box29675_11_gram32_right : Option (Grid 12) := box29675_11_gram32_rightRows.map Grid.ofRows
private theorem box29675_11_gram32_right_eq : splitChild? row29675Orientation.signs box29675_11_gram32_run0 0 0 1 8 (-75491937540163) true = box29675_11_gram32_right := by decide +kernel

private def box29675_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram32_left.bind (run row29675Orientation.signs 32 0x21b6b275b175618475a0b740a5b6b7a6b4a66572b7815281768064802180ba406185b0947584718421846084b754708265726472643276804280a47087407540b485b185758465836183908354814381908150814081423132808310))).map Grid.toRows)
private def box29675_11_gram33_run0 : Option (Grid 12) := box29675_11_gram33_run0Rows.map Grid.ofRows
private theorem box29675_11_gram33_run0_eq : (box29675_11_gram32_left.bind (run row29675Orientation.signs 32 0x21b6b275b175618475a0b740a5b6b7a6b4a66572b7815281768064802180ba406185b0947584718421846084b754708265726472643276804280a47087407540b485b185758465836183908354814381908150814081423132808310)) = box29675_11_gram33_run0 := by decide +kernel

private def box29675_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram33_run0.bind (run row29675Orientation.signs 14 0x21b6b275b175618475a0b740a5b6b7a6b4a66572b781528176806480))).map Grid.toRows)
private def box29675_11_gram33_run32 : Option (Grid 12) := box29675_11_gram33_run32Rows.map Grid.ofRows
private theorem box29675_11_gram33_run32_eq : (box29675_11_gram33_run0.bind (run row29675Orientation.signs 14 0x21b6b275b175618475a0b740a5b6b7a6b4a66572b781528176806480)) = box29675_11_gram33_run32 := by decide +kernel

private theorem box29675_11_gram33_run : box29675_11_gram32_left.bind (run row29675Orientation.signs 46 0x21b6b275b175618475a0b740a5b6b7a6b4a66572b7815281768064802180ba406185b0947584718421846084b754708265726472643276804280a47087407540b485b185758465836183908354814381908150814081423132808310) = box29675_11_gram33_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0x21b6b275b175618475a0b740a5b6b7a6b4a66572b7815281768064802180ba406185b0947584718421846084b754708265726472643276804280a47087407540b485b185758465836183908354814381908150814081423132808310 box29675_11_gram33_run0_eq (box29675_11_gram33_run32_eq)

def box29675_11_gram33 : Tree 12 := .close 46 0x21b6b275b175618475a0b740a5b6b7a6b4a66572b7815281768064802180ba406185b0947584718421846084b754708265726472643276804280a47087407540b485b185758465836183908354814381908150814081423132808310
private theorem box29675_11_gram33_checked : box29675_11_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box29675_11_gram33_run (by decide +kernel)

private def box29675_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram32_right.bind (run row29675Orientation.signs 32 0x20b5b275b0757584b7508740b7a6b0947584b792708250817680ba4097408740b485b094508490839782908270828742948154819281528142814081425121808310))).map Grid.toRows)
private def box29675_11_gram34_run0 : Option (Grid 12) := box29675_11_gram34_run0Rows.map Grid.ofRows
private theorem box29675_11_gram34_run0_eq : (box29675_11_gram32_right.bind (run row29675Orientation.signs 32 0x20b5b275b0757584b7508740b7a6b0947584b792708250817680ba4097408740b485b094508490839782908270828742948154819281528142814081425121808310)) = box29675_11_gram34_run0 := by decide +kernel

private def box29675_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram34_run0.bind (run row29675Orientation.signs 1 0x20b5))).map Grid.toRows)
private def box29675_11_gram34_run32 : Option (Grid 12) := box29675_11_gram34_run32Rows.map Grid.ofRows
private theorem box29675_11_gram34_run32_eq : (box29675_11_gram34_run0.bind (run row29675Orientation.signs 1 0x20b5)) = box29675_11_gram34_run32 := by decide +kernel

private theorem box29675_11_gram34_run : box29675_11_gram32_right.bind (run row29675Orientation.signs 33 0x20b5b275b0757584b7508740b7a6b0947584b792708250817680ba4097408740b485b094508490839782908270828742948154819281528142814081425121808310) = box29675_11_gram34_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0x20b5b275b0757584b7508740b7a6b0947584b792708250817680ba4097408740b485b094508490839782908270828742948154819281528142814081425121808310 box29675_11_gram34_run0_eq (box29675_11_gram34_run32_eq)

def box29675_11_gram34 : Tree 12 := .close 33 0x20b5b275b0757584b7508740b7a6b0947584b792708250817680ba4097408740b485b094508490839782908270828742948154819281528142814081425121808310
private theorem box29675_11_gram34_checked : box29675_11_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram34_run (by decide +kernel)

def box29675_11_gram32 : Tree 12 := .split 8 0xa4704031435021304381508132808310 1 8 (-75491937540163) box29675_11_gram33 box29675_11_gram34
private theorem box29675_11_gram32_checked : box29675_11_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram32_run box29675_11_gram32_left_eq box29675_11_gram32_right_eq box29675_11_gram33_checked box29675_11_gram34_checked

def box29675_11_gram30 : Tree 12 := .split 2 0xb4855481 0 8 (104930153172815) box29675_11_gram31 box29675_11_gram32
private theorem box29675_11_gram30_checked : box29675_11_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram30_run box29675_11_gram30_left_eq box29675_11_gram30_right_eq box29675_11_gram31_checked box29675_11_gram32_checked

def box29675_11_gram20 : Tree 12 := .split 1 0x9081 1 8 (-81047044999614) box29675_11_gram21 box29675_11_gram30
private theorem box29675_11_gram20_checked : box29675_11_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram20_run box29675_11_gram20_left_eq box29675_11_gram20_right_eq box29675_11_gram21_checked box29675_11_gram30_checked

def box29675_11_gram16 : Tree 12 := .split 0 0x0 0 8 (94172143994236) box29675_11_gram17 box29675_11_gram20
private theorem box29675_11_gram16_checked : box29675_11_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram16_run box29675_11_gram16_left_eq box29675_11_gram16_right_eq box29675_11_gram17_checked box29675_11_gram20_checked

def box29675_11_gram6 : Tree 12 := .split 0 0x0 1 8 (-92157259918517) box29675_11_gram7 box29675_11_gram16
private theorem box29675_11_gram6_checked : box29675_11_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_11_gram6_run box29675_11_gram6_left_eq box29675_11_gram6_right_eq box29675_11_gram7_checked box29675_11_gram16_checked

def box29675_11_gram4 : Tree 12 := .split 2 0xb8919281 0 8 (72656125637078) box29675_11_gram5 box29675_11_gram6
private theorem box29675_11_gram4_checked : box29675_11_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram4_run box29675_11_gram4_left_eq box29675_11_gram4_right_eq box29675_11_gram5_checked box29675_11_gram6_checked

private def box29675_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_11_gram3_right.bind (run row29675Orientation.signs 4 0x5184548181545481))).map Grid.toRows)
private def box29675_11_gram35_run0 : Option (Grid 12) := box29675_11_gram35_run0Rows.map Grid.ofRows
private theorem box29675_11_gram35_run0_eq : (box29675_11_gram3_right.bind (run row29675Orientation.signs 4 0x5184548181545481)) = box29675_11_gram35_run0 := by decide +kernel

private theorem box29675_11_gram35_run : box29675_11_gram3_right.bind (run row29675Orientation.signs 4 0x5184548181545481) = box29675_11_gram35_run0 :=
  box29675_11_gram35_run0_eq

def box29675_11_gram35 : Tree 12 := .close 4 0x5184548181545481
private theorem box29675_11_gram35_checked : box29675_11_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_11_gram35_run (by decide +kernel)

def box29675_11_gram3 : Tree 12 := .split 1 0x6082 1 8 (-69936830080711) box29675_11_gram4 box29675_11_gram35
theorem box29675_11_gram3_checked : box29675_11_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box29675_11_gram3_run box29675_11_gram3_left_eq box29675_11_gram3_right_eq box29675_11_gram4_checked box29675_11_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
