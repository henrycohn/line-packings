module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.Bounds

/-! # Gram checks for row 29675 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram2_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_10_gram3_run0 : Option (Grid 12) := box29675_10_gram3_run0Rows.map Grid.ofRows
private theorem box29675_10_gram3_run0_eq : (box29675_10_gram2_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_10_gram3_run0 := by decide +kernel

private theorem box29675_10_gram3_run : box29675_10_gram2_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_10_gram3_run0 :=
  box29675_10_gram3_run0_eq

private def box29675_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram3_run0 0 0 1 8 (-69578412410119) false).map Grid.toRows)
private def box29675_10_gram3_left : Option (Grid 12) := box29675_10_gram3_leftRows.map Grid.ofRows
private theorem box29675_10_gram3_left_eq : splitChild? row29675Orientation.signs box29675_10_gram3_run0 0 0 1 8 (-69578412410119) false = box29675_10_gram3_left := by decide +kernel

private def box29675_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram3_run0 0 0 1 8 (-69578412410119) true).map Grid.toRows)
private def box29675_10_gram3_right : Option (Grid 12) := box29675_10_gram3_rightRows.map Grid.ofRows
private theorem box29675_10_gram3_right_eq : splitChild? row29675Orientation.signs box29675_10_gram3_run0 0 0 1 8 (-69578412410119) true = box29675_10_gram3_right := by decide +kernel

private def box29675_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram3_left.bind (run row29675Orientation.signs 1 0xb891))).map Grid.toRows)
private def box29675_10_gram4_run0 : Option (Grid 12) := box29675_10_gram4_run0Rows.map Grid.ofRows
private theorem box29675_10_gram4_run0_eq : (box29675_10_gram3_left.bind (run row29675Orientation.signs 1 0xb891)) = box29675_10_gram4_run0 := by decide +kernel

private theorem box29675_10_gram4_run : box29675_10_gram3_left.bind (run row29675Orientation.signs 1 0xb891) = box29675_10_gram4_run0 :=
  box29675_10_gram4_run0_eq

private def box29675_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram4_run0 0 0 0 8 (72108931745805) false).map Grid.toRows)
private def box29675_10_gram4_left : Option (Grid 12) := box29675_10_gram4_leftRows.map Grid.ofRows
private theorem box29675_10_gram4_left_eq : splitChild? row29675Orientation.signs box29675_10_gram4_run0 0 0 0 8 (72108931745805) false = box29675_10_gram4_left := by decide +kernel

private def box29675_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram4_run0 0 0 0 8 (72108931745805) true).map Grid.toRows)
private def box29675_10_gram4_right : Option (Grid 12) := box29675_10_gram4_rightRows.map Grid.ofRows
private theorem box29675_10_gram4_right_eq : splitChild? row29675Orientation.signs box29675_10_gram4_run0 0 0 0 8 (72108931745805) true = box29675_10_gram4_right := by decide +kernel

private def box29675_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740))).map Grid.toRows)
private def box29675_10_gram5_run0 : Option (Grid 12) := box29675_10_gram5_run0Rows.map Grid.ofRows
private theorem box29675_10_gram5_run0_eq : (box29675_10_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740)) = box29675_10_gram5_run0 := by decide +kernel

private theorem box29675_10_gram5_run : box29675_10_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740) = box29675_10_gram5_run0 :=
  box29675_10_gram5_run0_eq

def box29675_10_gram5 : Tree 12 := .close 6 0x106360727082608276808740
private theorem box29675_10_gram5_checked : box29675_10_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram5_run (by decide +kernel)

private theorem box29675_10_gram6_run : box29675_10_gram4_right.bind (run row29675Orientation.signs 0 0x0) = box29675_10_gram4_right :=
  run_from_zero row29675Orientation.signs 0 box29675_10_gram4_right

private def box29675_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram4_right 0 0 1 8 (-92164759183054) false).map Grid.toRows)
private def box29675_10_gram6_left : Option (Grid 12) := box29675_10_gram6_leftRows.map Grid.ofRows
private theorem box29675_10_gram6_left_eq : splitChild? row29675Orientation.signs box29675_10_gram4_right 0 0 1 8 (-92164759183054) false = box29675_10_gram6_left := by decide +kernel

private def box29675_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram4_right 0 0 1 8 (-92164759183054) true).map Grid.toRows)
private def box29675_10_gram6_right : Option (Grid 12) := box29675_10_gram6_rightRows.map Grid.ofRows
private theorem box29675_10_gram6_right_eq : splitChild? row29675Orientation.signs box29675_10_gram4_right 0 0 1 8 (-92164759183054) true = box29675_10_gram6_right := by decide +kernel

private def box29675_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram6_left.bind (run row29675Orientation.signs 7 0xb094b451b1856182b89154819081))).map Grid.toRows)
private def box29675_10_gram7_run0 : Option (Grid 12) := box29675_10_gram7_run0Rows.map Grid.ofRows
private theorem box29675_10_gram7_run0_eq : (box29675_10_gram6_left.bind (run row29675Orientation.signs 7 0xb094b451b1856182b89154819081)) = box29675_10_gram7_run0 := by decide +kernel

private theorem box29675_10_gram7_run : box29675_10_gram6_left.bind (run row29675Orientation.signs 7 0xb094b451b1856182b89154819081) = box29675_10_gram7_run0 :=
  box29675_10_gram7_run0_eq

private def box29675_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram7_run0 0 0 0 8 (93864307418536) false).map Grid.toRows)
private def box29675_10_gram7_left : Option (Grid 12) := box29675_10_gram7_leftRows.map Grid.ofRows
private theorem box29675_10_gram7_left_eq : splitChild? row29675Orientation.signs box29675_10_gram7_run0 0 0 0 8 (93864307418536) false = box29675_10_gram7_left := by decide +kernel

private def box29675_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram7_run0 0 0 0 8 (93864307418536) true).map Grid.toRows)
private def box29675_10_gram7_right : Option (Grid 12) := box29675_10_gram7_rightRows.map Grid.ofRows
private theorem box29675_10_gram7_right_eq : splitChild? row29675Orientation.signs box29675_10_gram7_run0 0 0 0 8 (93864307418536) true = box29675_10_gram7_right := by decide +kernel

private def box29675_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram7_left.bind (run row29675Orientation.signs 11 0xb7a6ba40b06276802130872070826082328087408310))).map Grid.toRows)
private def box29675_10_gram8_run0 : Option (Grid 12) := box29675_10_gram8_run0Rows.map Grid.ofRows
private theorem box29675_10_gram8_run0_eq : (box29675_10_gram7_left.bind (run row29675Orientation.signs 11 0xb7a6ba40b06276802130872070826082328087408310)) = box29675_10_gram8_run0 := by decide +kernel

private theorem box29675_10_gram8_run : box29675_10_gram7_left.bind (run row29675Orientation.signs 11 0xb7a6ba40b06276802130872070826082328087408310) = box29675_10_gram8_run0 :=
  box29675_10_gram8_run0_eq

private def box29675_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram8_run0 0 0 1 8 (-103457932569521) false).map Grid.toRows)
private def box29675_10_gram8_left : Option (Grid 12) := box29675_10_gram8_leftRows.map Grid.ofRows
private theorem box29675_10_gram8_left_eq : splitChild? row29675Orientation.signs box29675_10_gram8_run0 0 0 1 8 (-103457932569521) false = box29675_10_gram8_left := by decide +kernel

private def box29675_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram8_run0 0 0 1 8 (-103457932569521) true).map Grid.toRows)
private def box29675_10_gram8_right : Option (Grid 12) := box29675_10_gram8_rightRows.map Grid.ofRows
private theorem box29675_10_gram8_right_eq : splitChild? row29675Orientation.signs box29675_10_gram8_run0 0 0 1 8 (-103457932569521) true = box29675_10_gram8_right := by decide +kernel

private def box29675_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram8_left.bind (run row29675Orientation.signs 28 0x43214380428021308320321042b721b7b7a6b781b261b851b4514251ba4021306187b485b185b09471846183b89154819081b85132808310))).map Grid.toRows)
private def box29675_10_gram9_run0 : Option (Grid 12) := box29675_10_gram9_run0Rows.map Grid.ofRows
private theorem box29675_10_gram9_run0_eq : (box29675_10_gram8_left.bind (run row29675Orientation.signs 28 0x43214380428021308320321042b721b7b7a6b781b261b851b4514251ba4021306187b485b185b09471846183b89154819081b85132808310)) = box29675_10_gram9_run0 := by decide +kernel

private theorem box29675_10_gram9_run : box29675_10_gram8_left.bind (run row29675Orientation.signs 28 0x43214380428021308320321042b721b7b7a6b781b261b851b4514251ba4021306187b485b185b09471846183b89154819081b85132808310) = box29675_10_gram9_run0 :=
  box29675_10_gram9_run0_eq

def box29675_10_gram9 : Tree 12 := .close 28 0x43214380428021308320321042b721b7b7a6b781b261b851b4514251ba4021306187b485b185b09471846183b89154819081b85132808310
private theorem box29675_10_gram9_checked : box29675_10_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram9_run (by decide +kernel)

private def box29675_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram8_right.bind (run row29675Orientation.signs 30 0x412042b7b7a6b485b781b281b871b85176804280ba4042876087b7a6b485b185b09471847082b8717680a470ba408740b485b094718454814081b851))).map Grid.toRows)
private def box29675_10_gram10_run0 : Option (Grid 12) := box29675_10_gram10_run0Rows.map Grid.ofRows
private theorem box29675_10_gram10_run0_eq : (box29675_10_gram8_right.bind (run row29675Orientation.signs 30 0x412042b7b7a6b485b781b281b871b85176804280ba4042876087b7a6b485b185b09471847082b8717680a470ba408740b485b094718454814081b851)) = box29675_10_gram10_run0 := by decide +kernel

private theorem box29675_10_gram10_run : box29675_10_gram8_right.bind (run row29675Orientation.signs 30 0x412042b7b7a6b485b781b281b871b85176804280ba4042876087b7a6b485b185b09471847082b8717680a470ba408740b485b094718454814081b851) = box29675_10_gram10_run0 :=
  box29675_10_gram10_run0_eq

def box29675_10_gram10 : Tree 12 := .close 30 0x412042b7b7a6b485b781b281b871b85176804280ba4042876087b7a6b485b185b09471847082b8717680a470ba408740b485b094718454814081b851
private theorem box29675_10_gram10_checked : box29675_10_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram10_run (by decide +kernel)

def box29675_10_gram8 : Tree 12 := .split 11 0xb7a6ba40b06276802130872070826082328087408310 1 8 (-103457932569521) box29675_10_gram9 box29675_10_gram10
private theorem box29675_10_gram8_checked : box29675_10_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram8_run box29675_10_gram8_left_eq box29675_10_gram8_right_eq box29675_10_gram9_checked box29675_10_gram10_checked

private def box29675_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram7_right.bind (run row29675Orientation.signs 5 0x43507184908150818740))).map Grid.toRows)
private def box29675_10_gram11_run0 : Option (Grid 12) := box29675_10_gram11_run0Rows.map Grid.ofRows
private theorem box29675_10_gram11_run0_eq : (box29675_10_gram7_right.bind (run row29675Orientation.signs 5 0x43507184908150818740)) = box29675_10_gram11_run0 := by decide +kernel

private theorem box29675_10_gram11_run : box29675_10_gram7_right.bind (run row29675Orientation.signs 5 0x43507184908150818740) = box29675_10_gram11_run0 :=
  box29675_10_gram11_run0_eq

private def box29675_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram11_run0 0 0 1 8 (-103457932569521) false).map Grid.toRows)
private def box29675_10_gram11_left : Option (Grid 12) := box29675_10_gram11_leftRows.map Grid.ofRows
private theorem box29675_10_gram11_left_eq : splitChild? row29675Orientation.signs box29675_10_gram11_run0 0 0 1 8 (-103457932569521) false = box29675_10_gram11_left := by decide +kernel

private def box29675_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram11_run0 0 0 1 8 (-103457932569521) true).map Grid.toRows)
private def box29675_10_gram11_right : Option (Grid 12) := box29675_10_gram11_rightRows.map Grid.ofRows
private theorem box29675_10_gram11_right_eq : splitChild? row29675Orientation.signs box29675_10_gram11_run0 0 0 1 8 (-103457932569521) true = box29675_10_gram11_right := by decide +kernel

private def box29675_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram11_left.bind (run row29675Orientation.signs 24 0xb740b710b7a6b485b0a4b094b0527681b851b45150414031b4a0ba40b185b09471846183b89154814381908187218310))).map Grid.toRows)
private def box29675_10_gram12_run0 : Option (Grid 12) := box29675_10_gram12_run0Rows.map Grid.ofRows
private theorem box29675_10_gram12_run0_eq : (box29675_10_gram11_left.bind (run row29675Orientation.signs 24 0xb740b710b7a6b485b0a4b094b0527681b851b45150414031b4a0ba40b185b09471846183b89154814381908187218310)) = box29675_10_gram12_run0 := by decide +kernel

private theorem box29675_10_gram12_run : box29675_10_gram11_left.bind (run row29675Orientation.signs 24 0xb740b710b7a6b485b0a4b094b0527681b851b45150414031b4a0ba40b185b09471846183b89154814381908187218310) = box29675_10_gram12_run0 :=
  box29675_10_gram12_run0_eq

def box29675_10_gram12 : Tree 12 := .close 24 0xb740b710b7a6b485b0a4b094b0527681b851b45150414031b4a0ba40b185b09471846183b89154814381908187218310
private theorem box29675_10_gram12_checked : box29675_10_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram12_run (by decide +kernel)

private def box29675_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram11_right.bind (run row29675Orientation.signs 13 0xb7a6403176804350ba40b09440314350b485548143815081b851))).map Grid.toRows)
private def box29675_10_gram13_run0 : Option (Grid 12) := box29675_10_gram13_run0Rows.map Grid.ofRows
private theorem box29675_10_gram13_run0_eq : (box29675_10_gram11_right.bind (run row29675Orientation.signs 13 0xb7a6403176804350ba40b09440314350b485548143815081b851)) = box29675_10_gram13_run0 := by decide +kernel

private theorem box29675_10_gram13_run : box29675_10_gram11_right.bind (run row29675Orientation.signs 13 0xb7a6403176804350ba40b09440314350b485548143815081b851) = box29675_10_gram13_run0 :=
  box29675_10_gram13_run0_eq

private def box29675_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram13_run0 0 0 0 8 (104741995254902) false).map Grid.toRows)
private def box29675_10_gram13_left : Option (Grid 12) := box29675_10_gram13_leftRows.map Grid.ofRows
private theorem box29675_10_gram13_left_eq : splitChild? row29675Orientation.signs box29675_10_gram13_run0 0 0 0 8 (104741995254902) false = box29675_10_gram13_left := by decide +kernel

private def box29675_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram13_run0 0 0 0 8 (104741995254902) true).map Grid.toRows)
private def box29675_10_gram13_right : Option (Grid 12) := box29675_10_gram13_rightRows.map Grid.ofRows
private theorem box29675_10_gram13_right_eq : splitChild? row29675Orientation.signs box29675_10_gram13_run0 0 0 0 8 (104741995254902) true = box29675_10_gram13_right := by decide +kernel

private def box29675_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram13_left.bind (run row29675Orientation.signs 25 0x42b7b485b84142b0b4a0b2804280b870a470b740b0757584b0744231b470b74021308720b7a6b78143817680328087408310))).map Grid.toRows)
private def box29675_10_gram14_run0 : Option (Grid 12) := box29675_10_gram14_run0Rows.map Grid.ofRows
private theorem box29675_10_gram14_run0_eq : (box29675_10_gram13_left.bind (run row29675Orientation.signs 25 0x42b7b485b84142b0b4a0b2804280b870a470b740b0757584b0744231b470b74021308720b7a6b78143817680328087408310)) = box29675_10_gram14_run0 := by decide +kernel

private theorem box29675_10_gram14_run : box29675_10_gram13_left.bind (run row29675Orientation.signs 25 0x42b7b485b84142b0b4a0b2804280b870a470b740b0757584b0744231b470b74021308720b7a6b78143817680328087408310) = box29675_10_gram14_run0 :=
  box29675_10_gram14_run0_eq

def box29675_10_gram14 : Tree 12 := .close 25 0x42b7b485b84142b0b4a0b2804280b870a470b740b0757584b0744231b470b74021308720b7a6b78143817680328087408310
private theorem box29675_10_gram14_checked : box29675_10_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram14_run (by decide +kernel)

private def box29675_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram13_right.bind (run row29675Orientation.signs 26 0xb572b75275b0b7a0b2507540b0755283b05253415041403175b0b7407540b7a6b0947584b7814381908150817680328087408310))).map Grid.toRows)
private def box29675_10_gram15_run0 : Option (Grid 12) := box29675_10_gram15_run0Rows.map Grid.ofRows
private theorem box29675_10_gram15_run0_eq : (box29675_10_gram13_right.bind (run row29675Orientation.signs 26 0xb572b75275b0b7a0b2507540b0755283b05253415041403175b0b7407540b7a6b0947584b7814381908150817680328087408310)) = box29675_10_gram15_run0 := by decide +kernel

private theorem box29675_10_gram15_run : box29675_10_gram13_right.bind (run row29675Orientation.signs 26 0xb572b75275b0b7a0b2507540b0755283b05253415041403175b0b7407540b7a6b0947584b7814381908150817680328087408310) = box29675_10_gram15_run0 :=
  box29675_10_gram15_run0_eq

def box29675_10_gram15 : Tree 12 := .close 26 0xb572b75275b0b7a0b2507540b0755283b05253415041403175b0b7407540b7a6b0947584b7814381908150817680328087408310
private theorem box29675_10_gram15_checked : box29675_10_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram15_run (by decide +kernel)

def box29675_10_gram13 : Tree 12 := .split 13 0xb7a6403176804350ba40b09440314350b485548143815081b851 0 8 (104741995254902) box29675_10_gram14 box29675_10_gram15
private theorem box29675_10_gram13_checked : box29675_10_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram13_run box29675_10_gram13_left_eq box29675_10_gram13_right_eq box29675_10_gram14_checked box29675_10_gram15_checked

def box29675_10_gram11 : Tree 12 := .split 5 0x43507184908150818740 1 8 (-103457932569521) box29675_10_gram12 box29675_10_gram13
private theorem box29675_10_gram11_checked : box29675_10_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram11_run box29675_10_gram11_left_eq box29675_10_gram11_right_eq box29675_10_gram12_checked box29675_10_gram13_checked

def box29675_10_gram7 : Tree 12 := .split 7 0xb094b451b1856182b89154819081 0 8 (93864307418536) box29675_10_gram8 box29675_10_gram11
private theorem box29675_10_gram7_checked : box29675_10_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram7_run box29675_10_gram7_left_eq box29675_10_gram7_right_eq box29675_10_gram8_checked box29675_10_gram11_checked

private theorem box29675_10_gram16_run : box29675_10_gram6_right.bind (run row29675Orientation.signs 0 0x0) = box29675_10_gram6_right :=
  run_from_zero row29675Orientation.signs 0 box29675_10_gram6_right

private def box29675_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram6_right 0 0 0 8 (93864307418536) false).map Grid.toRows)
private def box29675_10_gram16_left : Option (Grid 12) := box29675_10_gram16_leftRows.map Grid.ofRows
private theorem box29675_10_gram16_left_eq : splitChild? row29675Orientation.signs box29675_10_gram6_right 0 0 0 8 (93864307418536) false = box29675_10_gram16_left := by decide +kernel

private def box29675_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram6_right 0 0 0 8 (93864307418536) true).map Grid.toRows)
private def box29675_10_gram16_right : Option (Grid 12) := box29675_10_gram16_rightRows.map Grid.ofRows
private theorem box29675_10_gram16_right_eq : splitChild? row29675Orientation.signs box29675_10_gram6_right 0 0 0 8 (93864307418536) true = box29675_10_gram16_right := by decide +kernel

private def box29675_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram16_left.bind (run row29675Orientation.signs 3 0x708260828740))).map Grid.toRows)
private def box29675_10_gram17_run0 : Option (Grid 12) := box29675_10_gram17_run0Rows.map Grid.ofRows
private theorem box29675_10_gram17_run0_eq : (box29675_10_gram16_left.bind (run row29675Orientation.signs 3 0x708260828740)) = box29675_10_gram17_run0 := by decide +kernel

private theorem box29675_10_gram17_run : box29675_10_gram16_left.bind (run row29675Orientation.signs 3 0x708260828740) = box29675_10_gram17_run0 :=
  box29675_10_gram17_run0_eq

private def box29675_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram17_run0 0 0 1 8 (-80871585796587) false).map Grid.toRows)
private def box29675_10_gram17_left : Option (Grid 12) := box29675_10_gram17_leftRows.map Grid.ofRows
private theorem box29675_10_gram17_left_eq : splitChild? row29675Orientation.signs box29675_10_gram17_run0 0 0 1 8 (-80871585796587) false = box29675_10_gram17_left := by decide +kernel

private def box29675_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram17_run0 0 0 1 8 (-80871585796587) true).map Grid.toRows)
private def box29675_10_gram17_right : Option (Grid 12) := box29675_10_gram17_rightRows.map Grid.ofRows
private theorem box29675_10_gram17_right_eq : splitChild? row29675Orientation.signs box29675_10_gram17_run0 0 0 1 8 (-80871585796587) true = box29675_10_gram17_right := by decide +kernel

private def box29675_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081))).map Grid.toRows)
private def box29675_10_gram18_run0 : Option (Grid 12) := box29675_10_gram18_run0Rows.map Grid.ofRows
private theorem box29675_10_gram18_run0_eq : (box29675_10_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081)) = box29675_10_gram18_run0 := by decide +kernel

private theorem box29675_10_gram18_run : box29675_10_gram17_left.bind (run row29675Orientation.signs 6 0x106360727082768087404081) = box29675_10_gram18_run0 :=
  box29675_10_gram18_run0_eq

def box29675_10_gram18 : Tree 12 := .close 6 0x106360727082768087404081
private theorem box29675_10_gram18_checked : box29675_10_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram18_run (by decide +kernel)

private def box29675_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081))).map Grid.toRows)
private def box29675_10_gram19_run0 : Option (Grid 12) := box29675_10_gram19_run0Rows.map Grid.ofRows
private theorem box29675_10_gram19_run0_eq : (box29675_10_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081)) = box29675_10_gram19_run0 := by decide +kernel

private theorem box29675_10_gram19_run : box29675_10_gram17_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081) = box29675_10_gram19_run0 :=
  box29675_10_gram19_run0_eq

def box29675_10_gram19 : Tree 12 := .close 6 0x106360727082768087404081
private theorem box29675_10_gram19_checked : box29675_10_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram19_run (by decide +kernel)

def box29675_10_gram17 : Tree 12 := .split 3 0x708260828740 1 8 (-80871585796587) box29675_10_gram18 box29675_10_gram19
private theorem box29675_10_gram17_checked : box29675_10_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram17_run box29675_10_gram17_left_eq box29675_10_gram17_right_eq box29675_10_gram18_checked box29675_10_gram19_checked

private def box29675_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram16_right.bind (run row29675Orientation.signs 2 0xa9409081))).map Grid.toRows)
private def box29675_10_gram20_run0 : Option (Grid 12) := box29675_10_gram20_run0Rows.map Grid.ofRows
private theorem box29675_10_gram20_run0_eq : (box29675_10_gram16_right.bind (run row29675Orientation.signs 2 0xa9409081)) = box29675_10_gram20_run0 := by decide +kernel

private theorem box29675_10_gram20_run : box29675_10_gram16_right.bind (run row29675Orientation.signs 2 0xa9409081) = box29675_10_gram20_run0 :=
  box29675_10_gram20_run0_eq

private def box29675_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram20_run0 0 0 1 8 (-80871585796587) false).map Grid.toRows)
private def box29675_10_gram20_left : Option (Grid 12) := box29675_10_gram20_leftRows.map Grid.ofRows
private theorem box29675_10_gram20_left_eq : splitChild? row29675Orientation.signs box29675_10_gram20_run0 0 0 1 8 (-80871585796587) false = box29675_10_gram20_left := by decide +kernel

private def box29675_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram20_run0 0 0 1 8 (-80871585796587) true).map Grid.toRows)
private def box29675_10_gram20_right : Option (Grid 12) := box29675_10_gram20_rightRows.map Grid.ofRows
private theorem box29675_10_gram20_right_eq : splitChild? row29675Orientation.signs box29675_10_gram20_run0 0 0 1 8 (-80871585796587) true = box29675_10_gram20_right := by decide +kernel

private def box29675_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram20_left.bind (run row29675Orientation.signs 9 0xb485b8514350b1856182b891548190815081))).map Grid.toRows)
private def box29675_10_gram21_run0 : Option (Grid 12) := box29675_10_gram21_run0Rows.map Grid.ofRows
private theorem box29675_10_gram21_run0_eq : (box29675_10_gram20_left.bind (run row29675Orientation.signs 9 0xb485b8514350b1856182b891548190815081)) = box29675_10_gram21_run0 := by decide +kernel

private theorem box29675_10_gram21_run : box29675_10_gram20_left.bind (run row29675Orientation.signs 9 0xb485b8514350b1856182b891548190815081) = box29675_10_gram21_run0 :=
  box29675_10_gram21_run0_eq

private def box29675_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram21_run0 0 0 0 8 (104741995254902) false).map Grid.toRows)
private def box29675_10_gram21_left : Option (Grid 12) := box29675_10_gram21_leftRows.map Grid.ofRows
private theorem box29675_10_gram21_left_eq : splitChild? row29675Orientation.signs box29675_10_gram21_run0 0 0 0 8 (104741995254902) false = box29675_10_gram21_left := by decide +kernel

private def box29675_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram21_run0 0 0 0 8 (104741995254902) true).map Grid.toRows)
private def box29675_10_gram21_right : Option (Grid 12) := box29675_10_gram21_rightRows.map Grid.ofRows
private theorem box29675_10_gram21_right_eq : splitChild? row29675Orientation.signs box29675_10_gram21_run0 0 0 0 8 (104741995254902) true = box29675_10_gram21_right := by decide +kernel

private def box29675_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram21_left.bind (run row29675Orientation.signs 32 0xb752b271b72175a0a5b652b6b7a6b275b1756572b261762175a0ba40b740a540a5b6b7a6b4a67584718465726172b062b78176806480ba40872061876087b7a67584718470826472b05264327680a4708740b09450846132528142814081425140312180ba402130b09865324381328087208310))).map Grid.toRows)
private def box29675_10_gram22_run0 : Option (Grid 12) := box29675_10_gram22_run0Rows.map Grid.ofRows
private theorem box29675_10_gram22_run0_eq : (box29675_10_gram21_left.bind (run row29675Orientation.signs 32 0xb752b271b72175a0a5b652b6b7a6b275b1756572b261762175a0ba40b740a540a5b6b7a6b4a67584718465726172b062b78176806480ba40872061876087b7a67584718470826472b05264327680a4708740b09450846132528142814081425140312180ba402130b09865324381328087208310)) = box29675_10_gram22_run0 := by decide +kernel

private def box29675_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram22_run0.bind (run row29675Orientation.signs 26 0xb752b271b72175a0a5b652b6b7a6b275b1756572b261762175a0ba40b740a540a5b6b7a6b4a67584718465726172b062b7817680))).map Grid.toRows)
private def box29675_10_gram22_run32 : Option (Grid 12) := box29675_10_gram22_run32Rows.map Grid.ofRows
private theorem box29675_10_gram22_run32_eq : (box29675_10_gram22_run0.bind (run row29675Orientation.signs 26 0xb752b271b72175a0a5b652b6b7a6b275b1756572b261762175a0ba40b740a540a5b6b7a6b4a67584718465726172b062b7817680)) = box29675_10_gram22_run32 := by decide +kernel

private theorem box29675_10_gram22_run : box29675_10_gram21_left.bind (run row29675Orientation.signs 58 0xb752b271b72175a0a5b652b6b7a6b275b1756572b261762175a0ba40b740a540a5b6b7a6b4a67584718465726172b062b78176806480ba40872061876087b7a67584718470826472b05264327680a4708740b09450846132528142814081425140312180ba402130b09865324381328087208310) = box29675_10_gram22_run32 :=
  run_from_eq row29675Orientation.signs 32 26 0xb752b271b72175a0a5b652b6b7a6b275b1756572b261762175a0ba40b740a540a5b6b7a6b4a67584718465726172b062b78176806480ba40872061876087b7a67584718470826472b05264327680a4708740b09450846132528142814081425140312180ba402130b09865324381328087208310 box29675_10_gram22_run0_eq (box29675_10_gram22_run32_eq)

def box29675_10_gram22 : Tree 12 := .close 58 0xb752b271b72175a0a5b652b6b7a6b275b1756572b261762175a0ba40b740a540a5b6b7a6b4a67584718465726172b062b78176806480ba40872061876087b7a67584718470826472b05264327680a4708740b09450846132528142814081425140312180ba402130b09865324381328087208310
private theorem box29675_10_gram22_checked : box29675_10_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram22_run (by decide +kernel)

private def box29675_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram21_right.bind (run row29675Orientation.signs 8 0x87404031438143509081508132808310))).map Grid.toRows)
private def box29675_10_gram23_run0 : Option (Grid 12) := box29675_10_gram23_run0Rows.map Grid.ofRows
private theorem box29675_10_gram23_run0_eq : (box29675_10_gram21_right.bind (run row29675Orientation.signs 8 0x87404031438143509081508132808310)) = box29675_10_gram23_run0 := by decide +kernel

private theorem box29675_10_gram23_run : box29675_10_gram21_right.bind (run row29675Orientation.signs 8 0x87404031438143509081508132808310) = box29675_10_gram23_run0 :=
  box29675_10_gram23_run0_eq

private def box29675_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram23_run0 0 0 1 8 (-86518172489821) false).map Grid.toRows)
private def box29675_10_gram23_left : Option (Grid 12) := box29675_10_gram23_leftRows.map Grid.ofRows
private theorem box29675_10_gram23_left_eq : splitChild? row29675Orientation.signs box29675_10_gram23_run0 0 0 1 8 (-86518172489821) false = box29675_10_gram23_left := by decide +kernel

private def box29675_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram23_run0 0 0 1 8 (-86518172489821) true).map Grid.toRows)
private def box29675_10_gram23_right : Option (Grid 12) := box29675_10_gram23_rightRows.map Grid.ofRows
private theorem box29675_10_gram23_right_eq : splitChild? row29675Orientation.signs box29675_10_gram23_run0 0 0 1 8 (-86518172489821) true = box29675_10_gram23_right := by decide +kernel

private def box29675_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram23_left.bind (run row29675Orientation.signs 32 0xb27442b0b7a0b4a0b250b740b075b0524280a470b7407540b7a6b485b094b7817681b851504142314031b7a0ba40b485b185b0947584718461832183b89154814381908150818310))).map Grid.toRows)
private def box29675_10_gram24_run0 : Option (Grid 12) := box29675_10_gram24_run0Rows.map Grid.ofRows
private theorem box29675_10_gram24_run0_eq : (box29675_10_gram23_left.bind (run row29675Orientation.signs 32 0xb27442b0b7a0b4a0b250b740b075b0524280a470b7407540b7a6b485b094b7817681b851504142314031b7a0ba40b485b185b0947584718461832183b89154814381908150818310)) = box29675_10_gram24_run0 := by decide +kernel

private def box29675_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram24_run0.bind (run row29675Orientation.signs 4 0xb27442b0b7a0b4a0))).map Grid.toRows)
private def box29675_10_gram24_run32 : Option (Grid 12) := box29675_10_gram24_run32Rows.map Grid.ofRows
private theorem box29675_10_gram24_run32_eq : (box29675_10_gram24_run0.bind (run row29675Orientation.signs 4 0xb27442b0b7a0b4a0)) = box29675_10_gram24_run32 := by decide +kernel

private theorem box29675_10_gram24_run : box29675_10_gram23_left.bind (run row29675Orientation.signs 36 0xb27442b0b7a0b4a0b250b740b075b0524280a470b7407540b7a6b485b094b7817681b851504142314031b7a0ba40b485b185b0947584718461832183b89154814381908150818310) = box29675_10_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0xb27442b0b7a0b4a0b250b740b075b0524280a470b7407540b7a6b485b094b7817681b851504142314031b7a0ba40b485b185b0947584718461832183b89154814381908150818310 box29675_10_gram24_run0_eq (box29675_10_gram24_run32_eq)

def box29675_10_gram24 : Tree 12 := .close 36 0xb27442b0b7a0b4a0b250b740b075b0524280a470b7407540b7a6b485b094b7817681b851504142314031b7a0ba40b485b185b0947584718461832183b89154814381908150818310
private theorem box29675_10_gram24_checked : box29675_10_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram24_run (by decide +kernel)

private def box29675_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram23_right.bind (run row29675Orientation.signs 15 0xba406187b7a671847680a470ba408740b094425353414031948154814381))).map Grid.toRows)
private def box29675_10_gram25_run0 : Option (Grid 12) := box29675_10_gram25_run0Rows.map Grid.ofRows
private theorem box29675_10_gram25_run0_eq : (box29675_10_gram23_right.bind (run row29675Orientation.signs 15 0xba406187b7a671847680a470ba408740b094425353414031948154814381)) = box29675_10_gram25_run0 := by decide +kernel

private theorem box29675_10_gram25_run : box29675_10_gram23_right.bind (run row29675Orientation.signs 15 0xba406187b7a671847680a470ba408740b094425353414031948154814381) = box29675_10_gram25_run0 :=
  box29675_10_gram25_run0_eq

private def box29675_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram25_run0 0 0 0 8 (110180839173085) false).map Grid.toRows)
private def box29675_10_gram25_left : Option (Grid 12) := box29675_10_gram25_leftRows.map Grid.ofRows
private theorem box29675_10_gram25_left_eq : splitChild? row29675Orientation.signs box29675_10_gram25_run0 0 0 0 8 (110180839173085) false = box29675_10_gram25_left := by decide +kernel

private def box29675_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram25_run0 0 0 0 8 (110180839173085) true).map Grid.toRows)
private def box29675_10_gram25_right : Option (Grid 12) := box29675_10_gram25_rightRows.map Grid.ofRows
private theorem box29675_10_gram25_right_eq : splitChild? row29675Orientation.signs box29675_10_gram25_run0 0 0 0 8 (110180839173085) true = box29675_10_gram25_right := by decide +kernel

private def box29675_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram25_left.bind (run row29675Orientation.signs 26 0x875475b2b7525281b271b2612180b75087407540b7a6b0947584618461832183908364726432b781408176804280328087408310))).map Grid.toRows)
private def box29675_10_gram26_run0 : Option (Grid 12) := box29675_10_gram26_run0Rows.map Grid.ofRows
private theorem box29675_10_gram26_run0_eq : (box29675_10_gram25_left.bind (run row29675Orientation.signs 26 0x875475b2b7525281b271b2612180b75087407540b7a6b0947584618461832183908364726432b781408176804280328087408310)) = box29675_10_gram26_run0 := by decide +kernel

private theorem box29675_10_gram26_run : box29675_10_gram25_left.bind (run row29675Orientation.signs 26 0x875475b2b7525281b271b2612180b75087407540b7a6b0947584618461832183908364726432b781408176804280328087408310) = box29675_10_gram26_run0 :=
  box29675_10_gram26_run0_eq

def box29675_10_gram26 : Tree 12 := .close 26 0x875475b2b7525281b271b2612180b75087407540b7a6b0947584618461832183908364726432b781408176804280328087408310
private theorem box29675_10_gram26_checked : box29675_10_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram26_run (by decide +kernel)

private def box29675_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram25_right.bind (run row29675Orientation.signs 32 0xb572b752b2815281b84175b0b7a0b4a021b6b275b175b075b0947584718461842184ba646472648175a04280b470a470ba40b7408740a5407540a5b6b7a6b4a6b485b09465846184528364814081b851534140317680618461836472b152653264326032b7814381908150814280328021808310))).map Grid.toRows)
private def box29675_10_gram27_run0 : Option (Grid 12) := box29675_10_gram27_run0Rows.map Grid.ofRows
private theorem box29675_10_gram27_run0_eq : (box29675_10_gram25_right.bind (run row29675Orientation.signs 32 0xb572b752b2815281b84175b0b7a0b4a021b6b275b175b075b0947584718461842184ba646472648175a04280b470a470ba40b7408740a5407540a5b6b7a6b4a6b485b09465846184528364814081b851534140317680618461836472b152653264326032b7814381908150814280328021808310)) = box29675_10_gram27_run0 := by decide +kernel

private def box29675_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram27_run0.bind (run row29675Orientation.signs 26 0xb572b752b2815281b84175b0b7a0b4a021b6b275b175b075b0947584718461842184ba646472648175a04280b470a470ba40b740))).map Grid.toRows)
private def box29675_10_gram27_run32 : Option (Grid 12) := box29675_10_gram27_run32Rows.map Grid.ofRows
private theorem box29675_10_gram27_run32_eq : (box29675_10_gram27_run0.bind (run row29675Orientation.signs 26 0xb572b752b2815281b84175b0b7a0b4a021b6b275b175b075b0947584718461842184ba646472648175a04280b470a470ba40b740)) = box29675_10_gram27_run32 := by decide +kernel

private theorem box29675_10_gram27_run : box29675_10_gram25_right.bind (run row29675Orientation.signs 58 0xb572b752b2815281b84175b0b7a0b4a021b6b275b175b075b0947584718461842184ba646472648175a04280b470a470ba40b7408740a5407540a5b6b7a6b4a6b485b09465846184528364814081b851534140317680618461836472b152653264326032b7814381908150814280328021808310) = box29675_10_gram27_run32 :=
  run_from_eq row29675Orientation.signs 32 26 0xb572b752b2815281b84175b0b7a0b4a021b6b275b175b075b0947584718461842184ba646472648175a04280b470a470ba40b7408740a5407540a5b6b7a6b4a6b485b09465846184528364814081b851534140317680618461836472b152653264326032b7814381908150814280328021808310 box29675_10_gram27_run0_eq (box29675_10_gram27_run32_eq)

def box29675_10_gram27 : Tree 12 := .close 58 0xb572b752b2815281b84175b0b7a0b4a021b6b275b175b075b0947584718461842184ba646472648175a04280b470a470ba40b7408740a5407540a5b6b7a6b4a6b485b09465846184528364814081b851534140317680618461836472b152653264326032b7814381908150814280328021808310
private theorem box29675_10_gram27_checked : box29675_10_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram27_run (by decide +kernel)

def box29675_10_gram25 : Tree 12 := .split 15 0xba406187b7a671847680a470ba408740b094425353414031948154814381 0 8 (110180839173085) box29675_10_gram26 box29675_10_gram27
private theorem box29675_10_gram25_checked : box29675_10_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram25_run box29675_10_gram25_left_eq box29675_10_gram25_right_eq box29675_10_gram26_checked box29675_10_gram27_checked

def box29675_10_gram23 : Tree 12 := .split 8 0x87404031438143509081508132808310 1 8 (-86518172489821) box29675_10_gram24 box29675_10_gram25
private theorem box29675_10_gram23_checked : box29675_10_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram23_run box29675_10_gram23_left_eq box29675_10_gram23_right_eq box29675_10_gram24_checked box29675_10_gram25_checked

def box29675_10_gram21 : Tree 12 := .split 9 0xb485b8514350b1856182b891548190815081 0 8 (104741995254902) box29675_10_gram22 box29675_10_gram23
private theorem box29675_10_gram21_checked : box29675_10_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram21_run box29675_10_gram21_left_eq box29675_10_gram21_right_eq box29675_10_gram22_checked box29675_10_gram23_checked

private def box29675_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram20_right.bind (run row29675Orientation.signs 4 0x95819541b4855481))).map Grid.toRows)
private def box29675_10_gram28_run0 : Option (Grid 12) := box29675_10_gram28_run0Rows.map Grid.ofRows
private theorem box29675_10_gram28_run0_eq : (box29675_10_gram20_right.bind (run row29675Orientation.signs 4 0x95819541b4855481)) = box29675_10_gram28_run0 := by decide +kernel

private theorem box29675_10_gram28_run : box29675_10_gram20_right.bind (run row29675Orientation.signs 4 0x95819541b4855481) = box29675_10_gram28_run0 :=
  box29675_10_gram28_run0_eq

private def box29675_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram28_run0 0 0 0 8 (104741995254902) false).map Grid.toRows)
private def box29675_10_gram28_left : Option (Grid 12) := box29675_10_gram28_leftRows.map Grid.ofRows
private theorem box29675_10_gram28_left_eq : splitChild? row29675Orientation.signs box29675_10_gram28_run0 0 0 0 8 (104741995254902) false = box29675_10_gram28_left := by decide +kernel

private def box29675_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram28_run0 0 0 0 8 (104741995254902) true).map Grid.toRows)
private def box29675_10_gram28_right : Option (Grid 12) := box29675_10_gram28_rightRows.map Grid.ofRows
private theorem box29675_10_gram28_right_eq : splitChild? row29675Orientation.signs box29675_10_gram28_run0 0 0 0 8 (104741995254902) true = box29675_10_gram28_right := by decide +kernel

private def box29675_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram28_left.bind (run row29675Orientation.signs 32 0x95b7b7a6758497a087a097807680b750ba40a9407584608497a3a893a083b79270826472928142815081a980978076807380a870a47087402130b0945084a874a893908342539782438140813280874087208310))).map Grid.toRows)
private def box29675_10_gram29_run0 : Option (Grid 12) := box29675_10_gram29_run0Rows.map Grid.ofRows
private theorem box29675_10_gram29_run0_eq : (box29675_10_gram28_left.bind (run row29675Orientation.signs 32 0x95b7b7a6758497a087a097807680b750ba40a9407584608497a3a893a083b79270826472928142815081a980978076807380a870a47087402130b0945084a874a893908342539782438140813280874087208310)) = box29675_10_gram29_run0 := by decide +kernel

private def box29675_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram29_run0.bind (run row29675Orientation.signs 10 0x95b7b7a6758497a087a097807680b750ba40a940))).map Grid.toRows)
private def box29675_10_gram29_run32 : Option (Grid 12) := box29675_10_gram29_run32Rows.map Grid.ofRows
private theorem box29675_10_gram29_run32_eq : (box29675_10_gram29_run0.bind (run row29675Orientation.signs 10 0x95b7b7a6758497a087a097807680b750ba40a940)) = box29675_10_gram29_run32 := by decide +kernel

private theorem box29675_10_gram29_run : box29675_10_gram28_left.bind (run row29675Orientation.signs 42 0x95b7b7a6758497a087a097807680b750ba40a9407584608497a3a893a083b79270826472928142815081a980978076807380a870a47087402130b0945084a874a893908342539782438140813280874087208310) = box29675_10_gram29_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0x95b7b7a6758497a087a097807680b750ba40a9407584608497a3a893a083b79270826472928142815081a980978076807380a870a47087402130b0945084a874a893908342539782438140813280874087208310 box29675_10_gram29_run0_eq (box29675_10_gram29_run32_eq)

def box29675_10_gram29 : Tree 12 := .close 42 0x95b7b7a6758497a087a097807680b750ba40a9407584608497a3a893a083b79270826472928142815081a980978076807380a870a47087402130b0945084a874a893908342539782438140813280874087208310
private theorem box29675_10_gram29_checked : box29675_10_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram29_run (by decide +kernel)

private def box29675_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram28_right.bind (run row29675Orientation.signs 14 0x65727680a47087404231403143502130758443815081328087408310))).map Grid.toRows)
private def box29675_10_gram30_run0 : Option (Grid 12) := box29675_10_gram30_run0Rows.map Grid.ofRows
private theorem box29675_10_gram30_run0_eq : (box29675_10_gram28_right.bind (run row29675Orientation.signs 14 0x65727680a47087404231403143502130758443815081328087408310)) = box29675_10_gram30_run0 := by decide +kernel

private theorem box29675_10_gram30_run : box29675_10_gram28_right.bind (run row29675Orientation.signs 14 0x65727680a47087404231403143502130758443815081328087408310) = box29675_10_gram30_run0 :=
  box29675_10_gram30_run0_eq

private def box29675_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram30_run0 0 0 1 8 (-75224999103353) false).map Grid.toRows)
private def box29675_10_gram30_left : Option (Grid 12) := box29675_10_gram30_leftRows.map Grid.ofRows
private theorem box29675_10_gram30_left_eq : splitChild? row29675Orientation.signs box29675_10_gram30_run0 0 0 1 8 (-75224999103353) false = box29675_10_gram30_left := by decide +kernel

private def box29675_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram30_run0 0 0 1 8 (-75224999103353) true).map Grid.toRows)
private def box29675_10_gram30_right : Option (Grid 12) := box29675_10_gram30_rightRows.map Grid.ofRows
private theorem box29675_10_gram30_right_eq : splitChild? row29675Orientation.signs box29675_10_gram30_run0 0 0 1 8 (-75224999103353) true = box29675_10_gram30_right := by decide +kernel

private def box29675_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram30_left.bind (run row29675Orientation.signs 32 0xb572b752b271b26175a0b750a5b652b6b7a676a5b1757584718465b26572b781b26175a08740a540a5b6b7a6758471846184a09370826572647276806480a470ba40a94087407540b485b185b094758460845084658390836472615264326132b8919481548152814281908150814081328021808310))).map Grid.toRows)
private def box29675_10_gram31_run0 : Option (Grid 12) := box29675_10_gram31_run0Rows.map Grid.ofRows
private theorem box29675_10_gram31_run0_eq : (box29675_10_gram30_left.bind (run row29675Orientation.signs 32 0xb572b752b271b26175a0b750a5b652b6b7a676a5b1757584718465b26572b781b26175a08740a540a5b6b7a6758471846184a09370826572647276806480a470ba40a94087407540b485b185b094758460845084658390836472615264326132b8919481548152814281908150814081328021808310)) = box29675_10_gram31_run0 := by decide +kernel

private def box29675_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram31_run0.bind (run row29675Orientation.signs 27 0xb572b752b271b26175a0b750a5b652b6b7a676a5b1757584718465b26572b781b26175a08740a540a5b6b7a6758471846184a0937082))).map Grid.toRows)
private def box29675_10_gram31_run32 : Option (Grid 12) := box29675_10_gram31_run32Rows.map Grid.ofRows
private theorem box29675_10_gram31_run32_eq : (box29675_10_gram31_run0.bind (run row29675Orientation.signs 27 0xb572b752b271b26175a0b750a5b652b6b7a676a5b1757584718465b26572b781b26175a08740a540a5b6b7a6758471846184a0937082)) = box29675_10_gram31_run32 := by decide +kernel

private theorem box29675_10_gram31_run : box29675_10_gram30_left.bind (run row29675Orientation.signs 59 0xb572b752b271b26175a0b750a5b652b6b7a676a5b1757584718465b26572b781b26175a08740a540a5b6b7a6758471846184a09370826572647276806480a470ba40a94087407540b485b185b094758460845084658390836472615264326132b8919481548152814281908150814081328021808310) = box29675_10_gram31_run32 :=
  run_from_eq row29675Orientation.signs 32 27 0xb572b752b271b26175a0b750a5b652b6b7a676a5b1757584718465b26572b781b26175a08740a540a5b6b7a6758471846184a09370826572647276806480a470ba40a94087407540b485b185b094758460845084658390836472615264326132b8919481548152814281908150814081328021808310 box29675_10_gram31_run0_eq (box29675_10_gram31_run32_eq)

def box29675_10_gram31 : Tree 12 := .close 59 0xb572b752b271b26175a0b750a5b652b6b7a676a5b1757584718465b26572b781b26175a08740a540a5b6b7a6758471846184a09370826572647276806480a470ba40a94087407540b485b185b094758460845084658390836472615264326132b8919481548152814281908150814081328021808310
private theorem box29675_10_gram31_checked : box29675_10_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram31_run (by decide +kernel)

private def box29675_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram30_right.bind (run row29675Orientation.signs 31 0xb075b094758487a0b470b750b450a840b7a6b094a893a093b792708250817680ba40a94097408740b485b094508490839782908294815481928140818310))).map Grid.toRows)
private def box29675_10_gram32_run0 : Option (Grid 12) := box29675_10_gram32_run0Rows.map Grid.ofRows
private theorem box29675_10_gram32_run0_eq : (box29675_10_gram30_right.bind (run row29675Orientation.signs 31 0xb075b094758487a0b470b750b450a840b7a6b094a893a093b792708250817680ba40a94097408740b485b094508490839782908294815481928140818310)) = box29675_10_gram32_run0 := by decide +kernel

private theorem box29675_10_gram32_run : box29675_10_gram30_right.bind (run row29675Orientation.signs 31 0xb075b094758487a0b470b750b450a840b7a6b094a893a093b792708250817680ba40a94097408740b485b094508490839782908294815481928140818310) = box29675_10_gram32_run0 :=
  box29675_10_gram32_run0_eq

def box29675_10_gram32 : Tree 12 := .close 31 0xb075b094758487a0b470b750b450a840b7a6b094a893a093b792708250817680ba40a94097408740b485b094508490839782908294815481928140818310
private theorem box29675_10_gram32_checked : box29675_10_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram32_run (by decide +kernel)

def box29675_10_gram30 : Tree 12 := .split 14 0x65727680a47087404231403143502130758443815081328087408310 1 8 (-75224999103353) box29675_10_gram31 box29675_10_gram32
private theorem box29675_10_gram30_checked : box29675_10_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram30_run box29675_10_gram30_left_eq box29675_10_gram30_right_eq box29675_10_gram31_checked box29675_10_gram32_checked

def box29675_10_gram28 : Tree 12 := .split 4 0x95819541b4855481 0 8 (104741995254902) box29675_10_gram29 box29675_10_gram30
private theorem box29675_10_gram28_checked : box29675_10_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram28_run box29675_10_gram28_left_eq box29675_10_gram28_right_eq box29675_10_gram29_checked box29675_10_gram30_checked

def box29675_10_gram20 : Tree 12 := .split 2 0xa9409081 1 8 (-80871585796587) box29675_10_gram21 box29675_10_gram28
private theorem box29675_10_gram20_checked : box29675_10_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram20_run box29675_10_gram20_left_eq box29675_10_gram20_right_eq box29675_10_gram21_checked box29675_10_gram28_checked

def box29675_10_gram16 : Tree 12 := .split 0 0x0 0 8 (93864307418536) box29675_10_gram17 box29675_10_gram20
private theorem box29675_10_gram16_checked : box29675_10_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram16_run box29675_10_gram16_left_eq box29675_10_gram16_right_eq box29675_10_gram17_checked box29675_10_gram20_checked

def box29675_10_gram6 : Tree 12 := .split 0 0x0 1 8 (-92164759183054) box29675_10_gram7 box29675_10_gram16
private theorem box29675_10_gram6_checked : box29675_10_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram6_run box29675_10_gram6_left_eq box29675_10_gram6_right_eq box29675_10_gram7_checked box29675_10_gram16_checked

def box29675_10_gram4 : Tree 12 := .split 1 0xb891 0 8 (72108931745805) box29675_10_gram5 box29675_10_gram6
private theorem box29675_10_gram4_checked : box29675_10_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram4_run box29675_10_gram4_left_eq box29675_10_gram4_right_eq box29675_10_gram5_checked box29675_10_gram6_checked

private def box29675_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram3_right.bind (run row29675Orientation.signs 6 0x518454818154548181545481))).map Grid.toRows)
private def box29675_10_gram33_run0 : Option (Grid 12) := box29675_10_gram33_run0Rows.map Grid.ofRows
private theorem box29675_10_gram33_run0_eq : (box29675_10_gram3_right.bind (run row29675Orientation.signs 6 0x518454818154548181545481)) = box29675_10_gram33_run0 := by decide +kernel

private theorem box29675_10_gram33_run : box29675_10_gram3_right.bind (run row29675Orientation.signs 6 0x518454818154548181545481) = box29675_10_gram33_run0 :=
  box29675_10_gram33_run0_eq

def box29675_10_gram33 : Tree 12 := .close 6 0x518454818154548181545481
private theorem box29675_10_gram33_checked : box29675_10_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram33_run (by decide +kernel)

def box29675_10_gram3 : Tree 12 := .split 1 0x6082 1 8 (-69578412410119) box29675_10_gram4 box29675_10_gram33
theorem box29675_10_gram3_checked : box29675_10_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram3_run box29675_10_gram3_left_eq box29675_10_gram3_right_eq box29675_10_gram4_checked box29675_10_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
