module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box08.Bounds

/-! # Gram checks for row 29675 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram2_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_8_gram3_run0 : Option (Grid 12) := box29675_8_gram3_run0Rows.map Grid.ofRows
private theorem box29675_8_gram3_run0_eq : (box29675_8_gram2_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_8_gram3_run0 := by decide +kernel

private theorem box29675_8_gram3_run : box29675_8_gram2_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_8_gram3_run0 :=
  box29675_8_gram3_run0_eq

private def box29675_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram3_run0 0 0 1 8 (-68451477373796) false).map Grid.toRows)
private def box29675_8_gram3_left : Option (Grid 12) := box29675_8_gram3_leftRows.map Grid.ofRows
private theorem box29675_8_gram3_left_eq : splitChild? row29675Orientation.signs box29675_8_gram3_run0 0 0 1 8 (-68451477373796) false = box29675_8_gram3_left := by decide +kernel

private def box29675_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram3_run0 0 0 1 8 (-68451477373796) true).map Grid.toRows)
private def box29675_8_gram3_right : Option (Grid 12) := box29675_8_gram3_rightRows.map Grid.ofRows
private theorem box29675_8_gram3_right_eq : splitChild? row29675Orientation.signs box29675_8_gram3_run0 0 0 1 8 (-68451477373796) true = box29675_8_gram3_right := by decide +kernel

private def box29675_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram3_left.bind (run row29675Orientation.signs 2 0xb185b891))).map Grid.toRows)
private def box29675_8_gram4_run0 : Option (Grid 12) := box29675_8_gram4_run0Rows.map Grid.ofRows
private theorem box29675_8_gram4_run0_eq : (box29675_8_gram3_left.bind (run row29675Orientation.signs 2 0xb185b891)) = box29675_8_gram4_run0 := by decide +kernel

private theorem box29675_8_gram4_run : box29675_8_gram3_left.bind (run row29675Orientation.signs 2 0xb185b891) = box29675_8_gram4_run0 :=
  box29675_8_gram4_run0_eq

private def box29675_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram4_run0 0 0 0 8 (71010625505894) false).map Grid.toRows)
private def box29675_8_gram4_left : Option (Grid 12) := box29675_8_gram4_leftRows.map Grid.ofRows
private theorem box29675_8_gram4_left_eq : splitChild? row29675Orientation.signs box29675_8_gram4_run0 0 0 0 8 (71010625505894) false = box29675_8_gram4_left := by decide +kernel

private def box29675_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram4_run0 0 0 0 8 (71010625505894) true).map Grid.toRows)
private def box29675_8_gram4_right : Option (Grid 12) := box29675_8_gram4_rightRows.map Grid.ofRows
private theorem box29675_8_gram4_right_eq : splitChild? row29675Orientation.signs box29675_8_gram4_run0 0 0 0 8 (71010625505894) true = box29675_8_gram4_right := by decide +kernel

private def box29675_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram4_left.bind (run row29675Orientation.signs 11 0x87417180817087208710718470828072718087408720))).map Grid.toRows)
private def box29675_8_gram5_run0 : Option (Grid 12) := box29675_8_gram5_run0Rows.map Grid.ofRows
private theorem box29675_8_gram5_run0_eq : (box29675_8_gram4_left.bind (run row29675Orientation.signs 11 0x87417180817087208710718470828072718087408720)) = box29675_8_gram5_run0 := by decide +kernel

private theorem box29675_8_gram5_run : box29675_8_gram4_left.bind (run row29675Orientation.signs 11 0x87417180817087208710718470828072718087408720) = box29675_8_gram5_run0 :=
  box29675_8_gram5_run0_eq

def box29675_8_gram5 : Tree 12 := .close 11 0x87417180817087208710718470828072718087408720
private theorem box29675_8_gram5_checked : box29675_8_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram5_run (by decide +kernel)

private theorem box29675_8_gram6_run : box29675_8_gram4_right.bind (run row29675Orientation.signs 0 0x0) = box29675_8_gram4_right :=
  run_from_zero row29675Orientation.signs 0 box29675_8_gram4_right

private def box29675_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram4_right 0 0 1 8 (-91561698861648) false).map Grid.toRows)
private def box29675_8_gram6_left : Option (Grid 12) := box29675_8_gram6_leftRows.map Grid.ofRows
private theorem box29675_8_gram6_left_eq : splitChild? row29675Orientation.signs box29675_8_gram4_right 0 0 1 8 (-91561698861648) false = box29675_8_gram6_left := by decide +kernel

private def box29675_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram4_right 0 0 1 8 (-91561698861648) true).map Grid.toRows)
private def box29675_8_gram6_right : Option (Grid 12) := box29675_8_gram6_rightRows.map Grid.ofRows
private theorem box29675_8_gram6_right_eq : splitChild? row29675Orientation.signs box29675_8_gram4_right 0 0 1 8 (-91561698861648) true = box29675_8_gram6_right := by decide +kernel

private def box29675_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram6_left.bind (run row29675Orientation.signs 8 0xb094b451b18575846182b89154819081))).map Grid.toRows)
private def box29675_8_gram7_run0 : Option (Grid 12) := box29675_8_gram7_run0Rows.map Grid.ofRows
private theorem box29675_8_gram7_run0_eq : (box29675_8_gram6_left.bind (run row29675Orientation.signs 8 0xb094b451b18575846182b89154819081)) = box29675_8_gram7_run0 := by decide +kernel

private theorem box29675_8_gram7_run : box29675_8_gram6_left.bind (run row29675Orientation.signs 8 0xb094b451b18575846182b89154819081) = box29675_8_gram7_run0 :=
  box29675_8_gram7_run0_eq

private def box29675_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram7_run0 0 0 0 8 (93238818459880) false).map Grid.toRows)
private def box29675_8_gram7_left : Option (Grid 12) := box29675_8_gram7_leftRows.map Grid.ofRows
private theorem box29675_8_gram7_left_eq : splitChild? row29675Orientation.signs box29675_8_gram7_run0 0 0 0 8 (93238818459880) false = box29675_8_gram7_left := by decide +kernel

private def box29675_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram7_run0 0 0 0 8 (93238818459880) true).map Grid.toRows)
private def box29675_8_gram7_right : Option (Grid 12) := box29675_8_gram7_rightRows.map Grid.ofRows
private theorem box29675_8_gram7_right_eq : splitChild? row29675Orientation.signs box29675_8_gram7_run0 0 0 0 8 (93238818459880) true = box29675_8_gram7_right := by decide +kernel

private def box29675_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram7_left.bind (run row29675Orientation.signs 17 0xb7a6b062ba4060828672b0627680608286727680608286727680a470872070828740))).map Grid.toRows)
private def box29675_8_gram8_run0 : Option (Grid 12) := box29675_8_gram8_run0Rows.map Grid.ofRows
private theorem box29675_8_gram8_run0_eq : (box29675_8_gram7_left.bind (run row29675Orientation.signs 17 0xb7a6b062ba4060828672b0627680608286727680608286727680a470872070828740)) = box29675_8_gram8_run0 := by decide +kernel

private theorem box29675_8_gram8_run : box29675_8_gram7_left.bind (run row29675Orientation.signs 17 0xb7a6b062ba4060828672b0627680608286727680608286727680a470872070828740) = box29675_8_gram8_run0 :=
  box29675_8_gram8_run0_eq

private def box29675_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram8_run0 0 0 1 8 (-103116809605574) false).map Grid.toRows)
private def box29675_8_gram8_left : Option (Grid 12) := box29675_8_gram8_leftRows.map Grid.ofRows
private theorem box29675_8_gram8_left_eq : splitChild? row29675Orientation.signs box29675_8_gram8_run0 0 0 1 8 (-103116809605574) false = box29675_8_gram8_left := by decide +kernel

private def box29675_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram8_run0 0 0 1 8 (-103116809605574) true).map Grid.toRows)
private def box29675_8_gram8_right : Option (Grid 12) := box29675_8_gram8_rightRows.map Grid.ofRows
private theorem box29675_8_gram8_right_eq : splitChild? row29675Orientation.signs box29675_8_gram8_run0 0 0 1 8 (-103116809605574) true = box29675_8_gram8_right := by decide +kernel

private def box29675_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram8_left.bind (run row29675Orientation.signs 29 0x432142802130321042b721b7b7a6b485b781b8714371b261b8514251ba40213073106187b485b185b09471846183b89154819081b85132808310))).map Grid.toRows)
private def box29675_8_gram9_run0 : Option (Grid 12) := box29675_8_gram9_run0Rows.map Grid.ofRows
private theorem box29675_8_gram9_run0_eq : (box29675_8_gram8_left.bind (run row29675Orientation.signs 29 0x432142802130321042b721b7b7a6b485b781b8714371b261b8514251ba40213073106187b485b185b09471846183b89154819081b85132808310)) = box29675_8_gram9_run0 := by decide +kernel

private theorem box29675_8_gram9_run : box29675_8_gram8_left.bind (run row29675Orientation.signs 29 0x432142802130321042b721b7b7a6b485b781b8714371b261b8514251ba40213073106187b485b185b09471846183b89154819081b85132808310) = box29675_8_gram9_run0 :=
  box29675_8_gram9_run0_eq

def box29675_8_gram9 : Tree 12 := .close 29 0x432142802130321042b721b7b7a6b485b781b8714371b261b8514251ba40213073106187b485b185b09471846183b89154819081b85132808310
private theorem box29675_8_gram9_checked : box29675_8_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram9_run (by decide +kernel)

private def box29675_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram8_right.bind (run row29675Orientation.signs 25 0xb0a4b074b062b081b871b470a470b7406087b7a6b485b185b0947082b781b8717680ba408740b485b094718454814081b851))).map Grid.toRows)
private def box29675_8_gram10_run0 : Option (Grid 12) := box29675_8_gram10_run0Rows.map Grid.ofRows
private theorem box29675_8_gram10_run0_eq : (box29675_8_gram8_right.bind (run row29675Orientation.signs 25 0xb0a4b074b062b081b871b470a470b7406087b7a6b485b185b0947082b781b8717680ba408740b485b094718454814081b851)) = box29675_8_gram10_run0 := by decide +kernel

private theorem box29675_8_gram10_run : box29675_8_gram8_right.bind (run row29675Orientation.signs 25 0xb0a4b074b062b081b871b470a470b7406087b7a6b485b185b0947082b781b8717680ba408740b485b094718454814081b851) = box29675_8_gram10_run0 :=
  box29675_8_gram10_run0_eq

def box29675_8_gram10 : Tree 12 := .close 25 0xb0a4b074b062b081b871b470a470b7406087b7a6b485b185b0947082b781b8717680ba408740b485b094718454814081b851
private theorem box29675_8_gram10_checked : box29675_8_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram10_run (by decide +kernel)

def box29675_8_gram8 : Tree 12 := .split 17 0xb7a6b062ba4060828672b0627680608286727680608286727680a470872070828740 1 8 (-103116809605574) box29675_8_gram9 box29675_8_gram10
private theorem box29675_8_gram8_checked : box29675_8_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram8_run box29675_8_gram8_left_eq box29675_8_gram8_right_eq box29675_8_gram9_checked box29675_8_gram10_checked

private def box29675_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram7_right.bind (run row29675Orientation.signs 3 0x435090815081))).map Grid.toRows)
private def box29675_8_gram11_run0 : Option (Grid 12) := box29675_8_gram11_run0Rows.map Grid.ofRows
private theorem box29675_8_gram11_run0_eq : (box29675_8_gram7_right.bind (run row29675Orientation.signs 3 0x435090815081)) = box29675_8_gram11_run0 := by decide +kernel

private theorem box29675_8_gram11_run : box29675_8_gram7_right.bind (run row29675Orientation.signs 3 0x435090815081) = box29675_8_gram11_run0 :=
  box29675_8_gram11_run0_eq

private def box29675_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram11_run0 0 0 1 8 (-103116809605574) false).map Grid.toRows)
private def box29675_8_gram11_left : Option (Grid 12) := box29675_8_gram11_leftRows.map Grid.ofRows
private theorem box29675_8_gram11_left_eq : splitChild? row29675Orientation.signs box29675_8_gram11_run0 0 0 1 8 (-103116809605574) false = box29675_8_gram11_left := by decide +kernel

private def box29675_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram11_run0 0 0 1 8 (-103116809605574) true).map Grid.toRows)
private def box29675_8_gram11_right : Option (Grid 12) := box29675_8_gram11_rightRows.map Grid.ofRows
private theorem box29675_8_gram11_right_eq : splitChild? row29675Orientation.signs box29675_8_gram11_run0 0 0 1 8 (-103116809605574) true = box29675_8_gram11_right := by decide +kernel

private def box29675_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram11_left.bind (run row29675Orientation.signs 25 0xb7507540b7a6b0a4b052b7817681b081b851b45150414031b7a0ba40b485b18571846183b89154814381b081508187218310))).map Grid.toRows)
private def box29675_8_gram12_run0 : Option (Grid 12) := box29675_8_gram12_run0Rows.map Grid.ofRows
private theorem box29675_8_gram12_run0_eq : (box29675_8_gram11_left.bind (run row29675Orientation.signs 25 0xb7507540b7a6b0a4b052b7817681b081b851b45150414031b7a0ba40b485b18571846183b89154814381b081508187218310)) = box29675_8_gram12_run0 := by decide +kernel

private theorem box29675_8_gram12_run : box29675_8_gram11_left.bind (run row29675Orientation.signs 25 0xb7507540b7a6b0a4b052b7817681b081b851b45150414031b7a0ba40b485b18571846183b89154814381b081508187218310) = box29675_8_gram12_run0 :=
  box29675_8_gram12_run0_eq

def box29675_8_gram12 : Tree 12 := .close 25 0xb7507540b7a6b0a4b052b7817681b081b851b45150414031b7a0ba40b485b18571846183b89154814381b081508187218310
private theorem box29675_8_gram12_checked : box29675_8_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram12_run (by decide +kernel)

private def box29675_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram11_right.bind (run row29675Orientation.signs 10 0x40314350ba40b09440314350b485548143815081))).map Grid.toRows)
private def box29675_8_gram13_run0 : Option (Grid 12) := box29675_8_gram13_run0Rows.map Grid.ofRows
private theorem box29675_8_gram13_run0_eq : (box29675_8_gram11_right.bind (run row29675Orientation.signs 10 0x40314350ba40b09440314350b485548143815081)) = box29675_8_gram13_run0 := by decide +kernel

private theorem box29675_8_gram13_run : box29675_8_gram11_right.bind (run row29675Orientation.signs 10 0x40314350ba40b09440314350b485548143815081) = box29675_8_gram13_run0 :=
  box29675_8_gram13_run0_eq

private def box29675_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram13_run0 0 0 0 8 (104352914936873) false).map Grid.toRows)
private def box29675_8_gram13_left : Option (Grid 12) := box29675_8_gram13_leftRows.map Grid.ofRows
private theorem box29675_8_gram13_left_eq : splitChild? row29675Orientation.signs box29675_8_gram13_run0 0 0 0 8 (104352914936873) false = box29675_8_gram13_left := by decide +kernel

private def box29675_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram13_run0 0 0 0 8 (104352914936873) true).map Grid.toRows)
private def box29675_8_gram13_right : Option (Grid 12) := box29675_8_gram13_rightRows.map Grid.ofRows
private theorem box29675_8_gram13_right_eq : splitChild? row29675Orientation.signs box29675_8_gram13_run0 0 0 0 8 (104352914936873) true = box29675_8_gram13_right := by decide +kernel

private def box29675_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram13_left.bind (run row29675Orientation.signs 32 0x431040b9b0a7a0b4b0a4b094b074b470ba40b740b7a6b485b781b081b871b8517680a4708720b7a6b18571847082b87176808740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310))).map Grid.toRows)
private def box29675_8_gram14_run0 : Option (Grid 12) := box29675_8_gram14_run0Rows.map Grid.ofRows
private theorem box29675_8_gram14_run0_eq : (box29675_8_gram13_left.bind (run row29675Orientation.signs 32 0x431040b9b0a7a0b4b0a4b094b074b470ba40b740b7a6b485b781b081b871b8517680a4708720b7a6b18571847082b87176808740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310)) = box29675_8_gram14_run0 := by decide +kernel

private def box29675_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram14_run0.bind (run row29675Orientation.signs 11 0x431040b9b0a7a0b4b0a4b094b074b470ba40b740b7a6))).map Grid.toRows)
private def box29675_8_gram14_run32 : Option (Grid 12) := box29675_8_gram14_run32Rows.map Grid.ofRows
private theorem box29675_8_gram14_run32_eq : (box29675_8_gram14_run0.bind (run row29675Orientation.signs 11 0x431040b9b0a7a0b4b0a4b094b074b470ba40b740b7a6)) = box29675_8_gram14_run32 := by decide +kernel

private theorem box29675_8_gram14_run : box29675_8_gram13_left.bind (run row29675Orientation.signs 43 0x431040b9b0a7a0b4b0a4b094b074b470ba40b740b7a6b485b781b081b871b8517680a4708720b7a6b18571847082b87176808740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310) = box29675_8_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0x431040b9b0a7a0b4b0a4b094b074b470ba40b740b7a6b485b781b081b871b8517680a4708720b7a6b18571847082b87176808740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310 box29675_8_gram14_run0_eq (box29675_8_gram14_run32_eq)

def box29675_8_gram14 : Tree 12 := .close 43 0x431040b9b0a7a0b4b0a4b094b074b470ba40b740b7a6b485b781b081b871b8517680a4708720b7a6b18571847082b87176808740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310
private theorem box29675_8_gram14_checked : box29675_8_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram14_run (by decide +kernel)

private def box29675_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram13_right.bind (run row29675Orientation.signs 29 0xb75275b0b7a0b250ba40b740b0757540b7a6b0945283b052b78176815341504140316187b7a67584718461834381908150817680328087408310))).map Grid.toRows)
private def box29675_8_gram15_run0 : Option (Grid 12) := box29675_8_gram15_run0Rows.map Grid.ofRows
private theorem box29675_8_gram15_run0_eq : (box29675_8_gram13_right.bind (run row29675Orientation.signs 29 0xb75275b0b7a0b250ba40b740b0757540b7a6b0945283b052b78176815341504140316187b7a67584718461834381908150817680328087408310)) = box29675_8_gram15_run0 := by decide +kernel

private theorem box29675_8_gram15_run : box29675_8_gram13_right.bind (run row29675Orientation.signs 29 0xb75275b0b7a0b250ba40b740b0757540b7a6b0945283b052b78176815341504140316187b7a67584718461834381908150817680328087408310) = box29675_8_gram15_run0 :=
  box29675_8_gram15_run0_eq

def box29675_8_gram15 : Tree 12 := .close 29 0xb75275b0b7a0b250ba40b740b0757540b7a6b0945283b052b78176815341504140316187b7a67584718461834381908150817680328087408310
private theorem box29675_8_gram15_checked : box29675_8_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram15_run (by decide +kernel)

def box29675_8_gram13 : Tree 12 := .split 10 0x40314350ba40b09440314350b485548143815081 0 8 (104352914936873) box29675_8_gram14 box29675_8_gram15
private theorem box29675_8_gram13_checked : box29675_8_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram13_run box29675_8_gram13_left_eq box29675_8_gram13_right_eq box29675_8_gram14_checked box29675_8_gram15_checked

def box29675_8_gram11 : Tree 12 := .split 3 0x435090815081 1 8 (-103116809605574) box29675_8_gram12 box29675_8_gram13
private theorem box29675_8_gram11_checked : box29675_8_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram11_run box29675_8_gram11_left_eq box29675_8_gram11_right_eq box29675_8_gram12_checked box29675_8_gram13_checked

def box29675_8_gram7 : Tree 12 := .split 8 0xb094b451b18575846182b89154819081 0 8 (93238818459880) box29675_8_gram8 box29675_8_gram11
private theorem box29675_8_gram7_checked : box29675_8_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram7_run box29675_8_gram7_left_eq box29675_8_gram7_right_eq box29675_8_gram8_checked box29675_8_gram11_checked

private def box29675_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram6_right.bind (run row29675Orientation.signs 2 0x95415481))).map Grid.toRows)
private def box29675_8_gram16_run0 : Option (Grid 12) := box29675_8_gram16_run0Rows.map Grid.ofRows
private theorem box29675_8_gram16_run0_eq : (box29675_8_gram6_right.bind (run row29675Orientation.signs 2 0x95415481)) = box29675_8_gram16_run0 := by decide +kernel

private theorem box29675_8_gram16_run : box29675_8_gram6_right.bind (run row29675Orientation.signs 2 0x95415481) = box29675_8_gram16_run0 :=
  box29675_8_gram16_run0_eq

private def box29675_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram16_run0 0 0 0 8 (93238818459880) false).map Grid.toRows)
private def box29675_8_gram16_left : Option (Grid 12) := box29675_8_gram16_leftRows.map Grid.ofRows
private theorem box29675_8_gram16_left_eq : splitChild? row29675Orientation.signs box29675_8_gram16_run0 0 0 0 8 (93238818459880) false = box29675_8_gram16_left := by decide +kernel

private def box29675_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram16_run0 0 0 0 8 (93238818459880) true).map Grid.toRows)
private def box29675_8_gram16_right : Option (Grid 12) := box29675_8_gram16_rightRows.map Grid.ofRows
private theorem box29675_8_gram16_right_eq : splitChild? row29675Orientation.signs box29675_8_gram16_run0 0 0 0 8 (93238818459880) true = box29675_8_gram16_right := by decide +kernel

private def box29675_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram16_left.bind (run row29675Orientation.signs 32 0x6172768064806180731086726472607261326087708242814251a54176802180a870a9408740213087207184a874908397827082608240813280874087208310))).map Grid.toRows)
private def box29675_8_gram17_run0 : Option (Grid 12) := box29675_8_gram17_run0Rows.map Grid.ofRows
private theorem box29675_8_gram17_run0_eq : (box29675_8_gram16_left.bind (run row29675Orientation.signs 32 0x6172768064806180731086726472607261326087708242814251a54176802180a870a9408740213087207184a874908397827082608240813280874087208310)) = box29675_8_gram17_run0 := by decide +kernel

private theorem box29675_8_gram17_run : box29675_8_gram16_left.bind (run row29675Orientation.signs 32 0x6172768064806180731086726472607261326087708242814251a54176802180a870a9408740213087207184a874908397827082608240813280874087208310) = box29675_8_gram17_run0 :=
  box29675_8_gram17_run0_eq

private def box29675_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram17_run0 0 0 1 8 (-80006588117722) false).map Grid.toRows)
private def box29675_8_gram17_left : Option (Grid 12) := box29675_8_gram17_leftRows.map Grid.ofRows
private theorem box29675_8_gram17_left_eq : splitChild? row29675Orientation.signs box29675_8_gram17_run0 0 0 1 8 (-80006588117722) false = box29675_8_gram17_left := by decide +kernel

private def box29675_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram17_run0 0 0 1 8 (-80006588117722) true).map Grid.toRows)
private def box29675_8_gram17_right : Option (Grid 12) := box29675_8_gram17_rightRows.map Grid.ofRows
private theorem box29675_8_gram17_right_eq : splitChild? row29675Orientation.signs box29675_8_gram17_run0 0 0 1 8 (-80006588117722) true = box29675_8_gram17_right := by decide +kernel

private def box29675_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram17_left.bind (run row29675Orientation.signs 32 0x95b7b7a6758497a37352b7819781ba21762153219780a280a870a170a940874073103210b7a6a186b18575847184618464727162b891958154815281428190814081b2612180))).map Grid.toRows)
private def box29675_8_gram18_run0 : Option (Grid 12) := box29675_8_gram18_run0Rows.map Grid.ofRows
private theorem box29675_8_gram18_run0_eq : (box29675_8_gram17_left.bind (run row29675Orientation.signs 32 0x95b7b7a6758497a37352b7819781ba21762153219780a280a870a170a940874073103210b7a6a186b18575847184618464727162b891958154815281428190814081b2612180)) = box29675_8_gram18_run0 := by decide +kernel

private def box29675_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram18_run0.bind (run row29675Orientation.signs 3 0x95b7b7a67584))).map Grid.toRows)
private def box29675_8_gram18_run32 : Option (Grid 12) := box29675_8_gram18_run32Rows.map Grid.ofRows
private theorem box29675_8_gram18_run32_eq : (box29675_8_gram18_run0.bind (run row29675Orientation.signs 3 0x95b7b7a67584)) = box29675_8_gram18_run32 := by decide +kernel

private theorem box29675_8_gram18_run : box29675_8_gram17_left.bind (run row29675Orientation.signs 35 0x95b7b7a6758497a37352b7819781ba21762153219780a280a870a170a940874073103210b7a6a186b18575847184618464727162b891958154815281428190814081b2612180) = box29675_8_gram18_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0x95b7b7a6758497a37352b7819781ba21762153219780a280a870a170a940874073103210b7a6a186b18575847184618464727162b891958154815281428190814081b2612180 box29675_8_gram18_run0_eq (box29675_8_gram18_run32_eq)

def box29675_8_gram18 : Tree 12 := .close 35 0x95b7b7a6758497a37352b7819781ba21762153219780a280a870a170a940874073103210b7a6a186b18575847184618464727162b891958154815281428190814081b2612180
private theorem box29675_8_gram18_checked : box29675_8_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram18_run (by decide +kernel)

private def box29675_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram17_right.bind (run row29675Orientation.signs 32 0xb752b271b261b75075b971a8b097b7a6ba85b16590a4a5847584a184a89365b26572b781a5815281b861b2617621a52197a0a9809780a480a280a180a870a47087402130872083203210b7a6a186b18575846184508497a3a8939083ba63b853867264729581648154814281408176217380638032807180618021808310))).map Grid.toRows)
private def box29675_8_gram19_run0 : Option (Grid 12) := box29675_8_gram19_run0Rows.map Grid.ofRows
private theorem box29675_8_gram19_run0_eq : (box29675_8_gram17_right.bind (run row29675Orientation.signs 32 0xb752b271b261b75075b971a8b097b7a6ba85b16590a4a5847584a184a89365b26572b781a5815281b861b2617621a52197a0a9809780a480a280a180a870a47087402130872083203210b7a6a186b18575846184508497a3a8939083ba63b853867264729581648154814281408176217380638032807180618021808310)) = box29675_8_gram19_run0 := by decide +kernel

private def box29675_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram19_run0.bind (run row29675Orientation.signs 31 0xb752b271b261b75075b971a8b097b7a6ba85b16590a4a5847584a184a89365b26572b781a5815281b861b2617621a52197a0a9809780a480a280a180a870))).map Grid.toRows)
private def box29675_8_gram19_run32 : Option (Grid 12) := box29675_8_gram19_run32Rows.map Grid.ofRows
private theorem box29675_8_gram19_run32_eq : (box29675_8_gram19_run0.bind (run row29675Orientation.signs 31 0xb752b271b261b75075b971a8b097b7a6ba85b16590a4a5847584a184a89365b26572b781a5815281b861b2617621a52197a0a9809780a480a280a180a870)) = box29675_8_gram19_run32 := by decide +kernel

private theorem box29675_8_gram19_run : box29675_8_gram17_right.bind (run row29675Orientation.signs 63 0xb752b271b261b75075b971a8b097b7a6ba85b16590a4a5847584a184a89365b26572b781a5815281b861b2617621a52197a0a9809780a480a280a180a870a47087402130872083203210b7a6a186b18575846184508497a3a8939083ba63b853867264729581648154814281408176217380638032807180618021808310) = box29675_8_gram19_run32 :=
  run_from_eq row29675Orientation.signs 32 31 0xb752b271b261b75075b971a8b097b7a6ba85b16590a4a5847584a184a89365b26572b781a5815281b861b2617621a52197a0a9809780a480a280a180a870a47087402130872083203210b7a6a186b18575846184508497a3a8939083ba63b853867264729581648154814281408176217380638032807180618021808310 box29675_8_gram19_run0_eq (box29675_8_gram19_run32_eq)

def box29675_8_gram19 : Tree 12 := .close 63 0xb752b271b261b75075b971a8b097b7a6ba85b16590a4a5847584a184a89365b26572b781a5815281b861b2617621a52197a0a9809780a480a280a180a870a47087402130872083203210b7a6a186b18575846184508497a3a8939083ba63b853867264729581648154814281408176217380638032807180618021808310
private theorem box29675_8_gram19_checked : box29675_8_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram19_run (by decide +kernel)

def box29675_8_gram17 : Tree 12 := .split 32 0x6172768064806180731086726472607261326087708242814251a54176802180a870a9408740213087207184a874908397827082608240813280874087208310 1 8 (-80006588117722) box29675_8_gram18 box29675_8_gram19
private theorem box29675_8_gram17_checked : box29675_8_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram17_run box29675_8_gram17_left_eq box29675_8_gram17_right_eq box29675_8_gram18_checked box29675_8_gram19_checked

private def box29675_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram16_right.bind (run row29675Orientation.signs 3 0xa94090818740))).map Grid.toRows)
private def box29675_8_gram20_run0 : Option (Grid 12) := box29675_8_gram20_run0Rows.map Grid.ofRows
private theorem box29675_8_gram20_run0_eq : (box29675_8_gram16_right.bind (run row29675Orientation.signs 3 0xa94090818740)) = box29675_8_gram20_run0 := by decide +kernel

private theorem box29675_8_gram20_run : box29675_8_gram16_right.bind (run row29675Orientation.signs 3 0xa94090818740) = box29675_8_gram20_run0 :=
  box29675_8_gram20_run0_eq

private def box29675_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram20_run0 0 0 1 8 (-80006588117722) false).map Grid.toRows)
private def box29675_8_gram20_left : Option (Grid 12) := box29675_8_gram20_leftRows.map Grid.ofRows
private theorem box29675_8_gram20_left_eq : splitChild? row29675Orientation.signs box29675_8_gram20_run0 0 0 1 8 (-80006588117722) false = box29675_8_gram20_left := by decide +kernel

private def box29675_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram20_run0 0 0 1 8 (-80006588117722) true).map Grid.toRows)
private def box29675_8_gram20_right : Option (Grid 12) := box29675_8_gram20_rightRows.map Grid.ofRows
private theorem box29675_8_gram20_right_eq : splitChild? row29675Orientation.signs box29675_8_gram20_run0 0 0 1 8 (-80006588117722) true = box29675_8_gram20_right := by decide +kernel

private def box29675_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram20_left.bind (run row29675Orientation.signs 12 0xa853a540a541a174b485b18571846182b891548190815081))).map Grid.toRows)
private def box29675_8_gram21_run0 : Option (Grid 12) := box29675_8_gram21_run0Rows.map Grid.ofRows
private theorem box29675_8_gram21_run0_eq : (box29675_8_gram20_left.bind (run row29675Orientation.signs 12 0xa853a540a541a174b485b18571846182b891548190815081)) = box29675_8_gram21_run0 := by decide +kernel

private theorem box29675_8_gram21_run : box29675_8_gram20_left.bind (run row29675Orientation.signs 12 0xa853a540a541a174b485b18571846182b891548190815081) = box29675_8_gram21_run0 :=
  box29675_8_gram21_run0_eq

private def box29675_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram21_run0 0 0 0 8 (104352914936873) false).map Grid.toRows)
private def box29675_8_gram21_left : Option (Grid 12) := box29675_8_gram21_leftRows.map Grid.ofRows
private theorem box29675_8_gram21_left_eq : splitChild? row29675Orientation.signs box29675_8_gram21_run0 0 0 0 8 (104352914936873) false = box29675_8_gram21_left := by decide +kernel

private def box29675_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram21_run0 0 0 0 8 (104352914936873) true).map Grid.toRows)
private def box29675_8_gram21_right : Option (Grid 12) := box29675_8_gram21_rightRows.map Grid.ofRows
private theorem box29675_8_gram21_right_eq : splitChild? row29675Orientation.signs box29675_8_gram21_run0 0 0 0 8 (104352914936873) true = box29675_8_gram21_right := by decide +kernel

private def box29675_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram21_left.bind (run row29675Orientation.signs 32 0xb752b271b261b72175a0b750a5b6b7a6ba85b17575847184a08365b26572b062b781b871b26175a07680a840a54087206087a5b6b7a675847184a8937082657261726132528176802180a470ba40a9408740754021306187b0947584718450846532408176803280874087208310))).map Grid.toRows)
private def box29675_8_gram22_run0 : Option (Grid 12) := box29675_8_gram22_run0Rows.map Grid.ofRows
private theorem box29675_8_gram22_run0_eq : (box29675_8_gram21_left.bind (run row29675Orientation.signs 32 0xb752b271b261b72175a0b750a5b6b7a6ba85b17575847184a08365b26572b062b781b871b26175a07680a840a54087206087a5b6b7a675847184a8937082657261726132528176802180a470ba40a9408740754021306187b0947584718450846532408176803280874087208310)) = box29675_8_gram22_run0 := by decide +kernel

private def box29675_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram22_run0.bind (run row29675Orientation.signs 23 0xb752b271b261b72175a0b750a5b6b7a6ba85b17575847184a08365b26572b062b781b871b26175a07680a840a540))).map Grid.toRows)
private def box29675_8_gram22_run32 : Option (Grid 12) := box29675_8_gram22_run32Rows.map Grid.ofRows
private theorem box29675_8_gram22_run32_eq : (box29675_8_gram22_run0.bind (run row29675Orientation.signs 23 0xb752b271b261b72175a0b750a5b6b7a6ba85b17575847184a08365b26572b062b781b871b26175a07680a840a540)) = box29675_8_gram22_run32 := by decide +kernel

private theorem box29675_8_gram22_run : box29675_8_gram21_left.bind (run row29675Orientation.signs 55 0xb752b271b261b72175a0b750a5b6b7a6ba85b17575847184a08365b26572b062b781b871b26175a07680a840a54087206087a5b6b7a675847184a8937082657261726132528176802180a470ba40a9408740754021306187b0947584718450846532408176803280874087208310) = box29675_8_gram22_run32 :=
  run_from_eq row29675Orientation.signs 32 23 0xb752b271b261b72175a0b750a5b6b7a6ba85b17575847184a08365b26572b062b781b871b26175a07680a840a54087206087a5b6b7a675847184a8937082657261726132528176802180a470ba40a9408740754021306187b0947584718450846532408176803280874087208310 box29675_8_gram22_run0_eq (box29675_8_gram22_run32_eq)

def box29675_8_gram22 : Tree 12 := .close 55 0xb752b271b261b72175a0b750a5b6b7a6ba85b17575847184a08365b26572b062b781b871b26175a07680a840a54087206087a5b6b7a675847184a8937082657261726132528176802180a470ba40a9408740754021306187b0947584718450846532408176803280874087208310
private theorem box29675_8_gram22_checked : box29675_8_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram22_run (by decide +kernel)

private def box29675_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram21_right.bind (run row29675Orientation.signs 3 0x435090818740))).map Grid.toRows)
private def box29675_8_gram23_run0 : Option (Grid 12) := box29675_8_gram23_run0Rows.map Grid.ofRows
private theorem box29675_8_gram23_run0_eq : (box29675_8_gram21_right.bind (run row29675Orientation.signs 3 0x435090818740)) = box29675_8_gram23_run0 := by decide +kernel

private theorem box29675_8_gram23_run : box29675_8_gram21_right.bind (run row29675Orientation.signs 3 0x435090818740) = box29675_8_gram23_run0 :=
  box29675_8_gram23_run0_eq

private def box29675_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram23_run0 0 0 1 8 (-85784143489685) false).map Grid.toRows)
private def box29675_8_gram23_left : Option (Grid 12) := box29675_8_gram23_leftRows.map Grid.ofRows
private theorem box29675_8_gram23_left_eq : splitChild? row29675Orientation.signs box29675_8_gram23_run0 0 0 1 8 (-85784143489685) false = box29675_8_gram23_left := by decide +kernel

private def box29675_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram23_run0 0 0 1 8 (-85784143489685) true).map Grid.toRows)
private def box29675_8_gram23_right : Option (Grid 12) := box29675_8_gram23_rightRows.map Grid.ofRows
private theorem box29675_8_gram23_right_eq : splitChild? row29675Orientation.signs box29675_8_gram23_run0 0 0 1 8 (-85784143489685) true = box29675_8_gram23_right := by decide +kernel

private def box29675_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram23_left.bind (run row29675Orientation.signs 32 0xb572b75275b0b7a0b280b870b075b094b470b7407540b7a6b052b78150317680ba408740b485b094b754b85153414031b485b18575847184b891948154814381908150818310))).map Grid.toRows)
private def box29675_8_gram24_run0 : Option (Grid 12) := box29675_8_gram24_run0Rows.map Grid.ofRows
private theorem box29675_8_gram24_run0_eq : (box29675_8_gram23_left.bind (run row29675Orientation.signs 32 0xb572b75275b0b7a0b280b870b075b094b470b7407540b7a6b052b78150317680ba408740b485b094b754b85153414031b485b18575847184b891948154814381908150818310)) = box29675_8_gram24_run0 := by decide +kernel

private def box29675_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram24_run0.bind (run row29675Orientation.signs 3 0xb572b75275b0))).map Grid.toRows)
private def box29675_8_gram24_run32 : Option (Grid 12) := box29675_8_gram24_run32Rows.map Grid.ofRows
private theorem box29675_8_gram24_run32_eq : (box29675_8_gram24_run0.bind (run row29675Orientation.signs 3 0xb572b75275b0)) = box29675_8_gram24_run32 := by decide +kernel

private theorem box29675_8_gram24_run : box29675_8_gram23_left.bind (run row29675Orientation.signs 35 0xb572b75275b0b7a0b280b870b075b094b470b7407540b7a6b052b78150317680ba408740b485b094b754b85153414031b485b18575847184b891948154814381908150818310) = box29675_8_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0xb572b75275b0b7a0b280b870b075b094b470b7407540b7a6b052b78150317680ba408740b485b094b754b85153414031b485b18575847184b891948154814381908150818310 box29675_8_gram24_run0_eq (box29675_8_gram24_run32_eq)

def box29675_8_gram24 : Tree 12 := .close 35 0xb572b75275b0b7a0b280b870b075b094b470b7407540b7a6b052b78150317680ba408740b485b094b754b85153414031b485b18575847184b891948154814381908150818310
private theorem box29675_8_gram24_checked : box29675_8_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram24_run (by decide +kernel)

private def box29675_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram23_right.bind (run row29675Orientation.signs 32 0x21b6b275b175618475a0b74064a7a5b6b7a6ba85b485b781b8716451a45065a7a5b6b7a6758471846184657276808740a540618760877584218470826472b052643276804280a870a470ba408740b0945084425340814031a89361836532948154814381508132808310))).map Grid.toRows)
private def box29675_8_gram25_run0 : Option (Grid 12) := box29675_8_gram25_run0Rows.map Grid.ofRows
private theorem box29675_8_gram25_run0_eq : (box29675_8_gram23_right.bind (run row29675Orientation.signs 32 0x21b6b275b175618475a0b74064a7a5b6b7a6ba85b485b781b8716451a45065a7a5b6b7a6758471846184657276808740a540618760877584218470826472b052643276804280a870a470ba408740b0945084425340814031a89361836532948154814381508132808310)) = box29675_8_gram25_run0 := by decide +kernel

private def box29675_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram25_run0.bind (run row29675Orientation.signs 21 0x21b6b275b175618475a0b74064a7a5b6b7a6ba85b485b781b8716451a45065a7a5b6b7a6758471846184))).map Grid.toRows)
private def box29675_8_gram25_run32 : Option (Grid 12) := box29675_8_gram25_run32Rows.map Grid.ofRows
private theorem box29675_8_gram25_run32_eq : (box29675_8_gram25_run0.bind (run row29675Orientation.signs 21 0x21b6b275b175618475a0b74064a7a5b6b7a6ba85b485b781b8716451a45065a7a5b6b7a6758471846184)) = box29675_8_gram25_run32 := by decide +kernel

private theorem box29675_8_gram25_run : box29675_8_gram23_right.bind (run row29675Orientation.signs 53 0x21b6b275b175618475a0b74064a7a5b6b7a6ba85b485b781b8716451a45065a7a5b6b7a6758471846184657276808740a540618760877584218470826472b052643276804280a870a470ba408740b0945084425340814031a89361836532948154814381508132808310) = box29675_8_gram25_run32 :=
  run_from_eq row29675Orientation.signs 32 21 0x21b6b275b175618475a0b74064a7a5b6b7a6ba85b485b781b8716451a45065a7a5b6b7a6758471846184657276808740a540618760877584218470826472b052643276804280a870a470ba408740b0945084425340814031a89361836532948154814381508132808310 box29675_8_gram25_run0_eq (box29675_8_gram25_run32_eq)

def box29675_8_gram25 : Tree 12 := .close 53 0x21b6b275b175618475a0b74064a7a5b6b7a6ba85b485b781b8716451a45065a7a5b6b7a6758471846184657276808740a540618760877584218470826472b052643276804280a870a470ba408740b0945084425340814031a89361836532948154814381508132808310
private theorem box29675_8_gram25_checked : box29675_8_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram25_run (by decide +kernel)

def box29675_8_gram23 : Tree 12 := .split 3 0x435090818740 1 8 (-85784143489685) box29675_8_gram24 box29675_8_gram25
private theorem box29675_8_gram23_checked : box29675_8_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram23_run box29675_8_gram23_left_eq box29675_8_gram23_right_eq box29675_8_gram24_checked box29675_8_gram25_checked

def box29675_8_gram21 : Tree 12 := .split 12 0xa853a540a541a174b485b18571846182b891548190815081 0 8 (104352914936873) box29675_8_gram22 box29675_8_gram23
private theorem box29675_8_gram21_checked : box29675_8_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram21_run box29675_8_gram21_left_eq box29675_8_gram21_right_eq box29675_8_gram22_checked box29675_8_gram23_checked

private def box29675_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481))).map Grid.toRows)
private def box29675_8_gram26_run0 : Option (Grid 12) := box29675_8_gram26_run0Rows.map Grid.ofRows
private theorem box29675_8_gram26_run0_eq : (box29675_8_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481)) = box29675_8_gram26_run0 := by decide +kernel

private theorem box29675_8_gram26_run : box29675_8_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481) = box29675_8_gram26_run0 :=
  box29675_8_gram26_run0_eq

private def box29675_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram26_run0 0 0 0 8 (104352914936873) false).map Grid.toRows)
private def box29675_8_gram26_left : Option (Grid 12) := box29675_8_gram26_leftRows.map Grid.ofRows
private theorem box29675_8_gram26_left_eq : splitChild? row29675Orientation.signs box29675_8_gram26_run0 0 0 0 8 (104352914936873) false = box29675_8_gram26_left := by decide +kernel

private def box29675_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram26_run0 0 0 0 8 (104352914936873) true).map Grid.toRows)
private def box29675_8_gram26_right : Option (Grid 12) := box29675_8_gram26_rightRows.map Grid.ofRows
private theorem box29675_8_gram26_right_eq : splitChild? row29675Orientation.signs box29675_8_gram26_run0 0 0 0 8 (104352914936873) true = box29675_8_gram26_right := by decide +kernel

private def box29675_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram26_left.bind (run row29675Orientation.signs 16 0xa893a8708740831080a7a893a0837082a980a8708740a874a893408187408310))).map Grid.toRows)
private def box29675_8_gram27_run0 : Option (Grid 12) := box29675_8_gram27_run0Rows.map Grid.ofRows
private theorem box29675_8_gram27_run0_eq : (box29675_8_gram26_left.bind (run row29675Orientation.signs 16 0xa893a8708740831080a7a893a0837082a980a8708740a874a893408187408310)) = box29675_8_gram27_run0 := by decide +kernel

private theorem box29675_8_gram27_run : box29675_8_gram26_left.bind (run row29675Orientation.signs 16 0xa893a8708740831080a7a893a0837082a980a8708740a874a893408187408310) = box29675_8_gram27_run0 :=
  box29675_8_gram27_run0_eq

def box29675_8_gram27 : Tree 12 := .close 16 0xa893a8708740831080a7a893a0837082a980a8708740a874a893408187408310
private theorem box29675_8_gram27_checked : box29675_8_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram27_run (by decide +kernel)

private def box29675_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram26_right.bind (run row29675Orientation.signs 32 0x21b6b275b1756184b75050a864a7a5b6b7a676a2657275a0a5b6ba85a2756572643275a0a5b6ba85657275a0a840a540a5b6a480a470ba4075847184a0936572a9807680a840874061876087618575847184a874a293708265727680a470a9408740b09475845084a893613292815281428140814251403121804350a94021309083653243819081508132808310))).map Grid.toRows)
private def box29675_8_gram28_run0 : Option (Grid 12) := box29675_8_gram28_run0Rows.map Grid.ofRows
private theorem box29675_8_gram28_run0_eq : (box29675_8_gram26_right.bind (run row29675Orientation.signs 32 0x21b6b275b1756184b75050a864a7a5b6b7a676a2657275a0a5b6ba85a2756572643275a0a5b6ba85657275a0a840a540a5b6a480a470ba4075847184a0936572a9807680a840874061876087618575847184a874a293708265727680a470a9408740b09475845084a893613292815281428140814251403121804350a94021309083653243819081508132808310)) = box29675_8_gram28_run0 := by decide +kernel

private def box29675_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram28_run0.bind (run row29675Orientation.signs 32 0x21b6b275b1756184b75050a864a7a5b6b7a676a2657275a0a5b6ba85a2756572643275a0a5b6ba85657275a0a840a540a5b6a480a470ba4075847184a0936572a9807680a8408740618760876185))).map Grid.toRows)
private def box29675_8_gram28_run32 : Option (Grid 12) := box29675_8_gram28_run32Rows.map Grid.ofRows
private theorem box29675_8_gram28_run32_eq : (box29675_8_gram28_run0.bind (run row29675Orientation.signs 32 0x21b6b275b1756184b75050a864a7a5b6b7a676a2657275a0a5b6ba85a2756572643275a0a5b6ba85657275a0a840a540a5b6a480a470ba4075847184a0936572a9807680a8408740618760876185)) = box29675_8_gram28_run32 := by decide +kernel

private def box29675_8_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram28_run32.bind (run row29675Orientation.signs 7 0x21b6b275b1756184b75050a864a7))).map Grid.toRows)
private def box29675_8_gram28_run64 : Option (Grid 12) := box29675_8_gram28_run64Rows.map Grid.ofRows
private theorem box29675_8_gram28_run64_eq : (box29675_8_gram28_run32.bind (run row29675Orientation.signs 7 0x21b6b275b1756184b75050a864a7)) = box29675_8_gram28_run64 := by decide +kernel

private theorem box29675_8_gram28_run : box29675_8_gram26_right.bind (run row29675Orientation.signs 71 0x21b6b275b1756184b75050a864a7a5b6b7a676a2657275a0a5b6ba85a2756572643275a0a5b6ba85657275a0a840a540a5b6a480a470ba4075847184a0936572a9807680a840874061876087618575847184a874a293708265727680a470a9408740b09475845084a893613292815281428140814251403121804350a94021309083653243819081508132808310) = box29675_8_gram28_run64 :=
  run_from_eq row29675Orientation.signs 32 39 0x21b6b275b1756184b75050a864a7a5b6b7a676a2657275a0a5b6ba85a2756572643275a0a5b6ba85657275a0a840a540a5b6a480a470ba4075847184a0936572a9807680a840874061876087618575847184a874a293708265727680a470a9408740b09475845084a893613292815281428140814251403121804350a94021309083653243819081508132808310 box29675_8_gram28_run0_eq (run_from_eq row29675Orientation.signs 32 7 0x21b6b275b1756184b75050a864a7a5b6b7a676a2657275a0a5b6ba85a2756572643275a0a5b6ba85657275a0a840a540a5b6a480a470ba4075847184a0936572a9807680a8408740618760876185 box29675_8_gram28_run32_eq (box29675_8_gram28_run64_eq))

def box29675_8_gram28 : Tree 12 := .close 71 0x21b6b275b1756184b75050a864a7a5b6b7a676a2657275a0a5b6ba85a2756572643275a0a5b6ba85657275a0a840a540a5b6a480a470ba4075847184a0936572a9807680a840874061876087618575847184a874a293708265727680a470a9408740b09475845084a893613292815281428140814251403121804350a94021309083653243819081508132808310
private theorem box29675_8_gram28_checked : box29675_8_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram28_run (by decide +kernel)

def box29675_8_gram26 : Tree 12 := .split 2 0xb4855481 0 8 (104352914936873) box29675_8_gram27 box29675_8_gram28
private theorem box29675_8_gram26_checked : box29675_8_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram26_run box29675_8_gram26_left_eq box29675_8_gram26_right_eq box29675_8_gram27_checked box29675_8_gram28_checked

def box29675_8_gram20 : Tree 12 := .split 3 0xa94090818740 1 8 (-80006588117722) box29675_8_gram21 box29675_8_gram26
private theorem box29675_8_gram20_checked : box29675_8_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram20_run box29675_8_gram20_left_eq box29675_8_gram20_right_eq box29675_8_gram21_checked box29675_8_gram26_checked

def box29675_8_gram16 : Tree 12 := .split 2 0x95415481 0 8 (93238818459880) box29675_8_gram17 box29675_8_gram20
private theorem box29675_8_gram16_checked : box29675_8_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram16_run box29675_8_gram16_left_eq box29675_8_gram16_right_eq box29675_8_gram17_checked box29675_8_gram20_checked

def box29675_8_gram6 : Tree 12 := .split 0 0x0 1 8 (-91561698861648) box29675_8_gram7 box29675_8_gram16
private theorem box29675_8_gram6_checked : box29675_8_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram6_run box29675_8_gram6_left_eq box29675_8_gram6_right_eq box29675_8_gram7_checked box29675_8_gram16_checked

def box29675_8_gram4 : Tree 12 := .split 2 0xb185b891 0 8 (71010625505894) box29675_8_gram5 box29675_8_gram6
private theorem box29675_8_gram4_checked : box29675_8_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram4_run box29675_8_gram4_left_eq box29675_8_gram4_right_eq box29675_8_gram5_checked box29675_8_gram6_checked

private def box29675_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram3_right.bind (run row29675Orientation.signs 26 0x71848154548187208154805454818154548181545481815454818154548181545481815454818154548181545481954181545481))).map Grid.toRows)
private def box29675_8_gram29_run0 : Option (Grid 12) := box29675_8_gram29_run0Rows.map Grid.ofRows
private theorem box29675_8_gram29_run0_eq : (box29675_8_gram3_right.bind (run row29675Orientation.signs 26 0x71848154548187208154805454818154548181545481815454818154548181545481815454818154548181545481954181545481)) = box29675_8_gram29_run0 := by decide +kernel

private theorem box29675_8_gram29_run : box29675_8_gram3_right.bind (run row29675Orientation.signs 26 0x71848154548187208154805454818154548181545481815454818154548181545481815454818154548181545481954181545481) = box29675_8_gram29_run0 :=
  box29675_8_gram29_run0_eq

private def box29675_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram29_run0 0 0 0 8 (71634901499904) false).map Grid.toRows)
private def box29675_8_gram29_left : Option (Grid 12) := box29675_8_gram29_leftRows.map Grid.ofRows
private theorem box29675_8_gram29_left_eq : splitChild? row29675Orientation.signs box29675_8_gram29_run0 0 0 0 8 (71634901499904) false = box29675_8_gram29_left := by decide +kernel

private def box29675_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram29_run0 0 0 0 8 (71634901499904) true).map Grid.toRows)
private def box29675_8_gram29_right : Option (Grid 12) := box29675_8_gram29_rightRows.map Grid.ofRows
private theorem box29675_8_gram29_right_eq : splitChild? row29675Orientation.signs box29675_8_gram29_run0 0 0 0 8 (71634901499904) true = box29675_8_gram29_right := by decide +kernel

private def box29675_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram29_left.bind (run row29675Orientation.signs 5 0x80728741718087408720))).map Grid.toRows)
private def box29675_8_gram30_run0 : Option (Grid 12) := box29675_8_gram30_run0Rows.map Grid.ofRows
private theorem box29675_8_gram30_run0_eq : (box29675_8_gram29_left.bind (run row29675Orientation.signs 5 0x80728741718087408720)) = box29675_8_gram30_run0 := by decide +kernel

private theorem box29675_8_gram30_run : box29675_8_gram29_left.bind (run row29675Orientation.signs 5 0x80728741718087408720) = box29675_8_gram30_run0 :=
  box29675_8_gram30_run0_eq

def box29675_8_gram30 : Tree 12 := .close 5 0x80728741718087408720
private theorem box29675_8_gram30_checked : box29675_8_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram30_run (by decide +kernel)

private def box29675_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram29_right.bind (run row29675Orientation.signs 27 0xb7a665727680ba40b09475847184508470828721a940b48590a47184a874b754a47087407540b895b485b1857584b891958194814081))).map Grid.toRows)
private def box29675_8_gram31_run0 : Option (Grid 12) := box29675_8_gram31_run0Rows.map Grid.ofRows
private theorem box29675_8_gram31_run0_eq : (box29675_8_gram29_right.bind (run row29675Orientation.signs 27 0xb7a665727680ba40b09475847184508470828721a940b48590a47184a874b754a47087407540b895b485b1857584b891958194814081)) = box29675_8_gram31_run0 := by decide +kernel

private theorem box29675_8_gram31_run : box29675_8_gram29_right.bind (run row29675Orientation.signs 27 0xb7a665727680ba40b09475847184508470828721a940b48590a47184a874b754a47087407540b895b485b1857584b891958194814081) = box29675_8_gram31_run0 :=
  box29675_8_gram31_run0_eq

private def box29675_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram31_run0 0 0 0 8 (93550956456885) false).map Grid.toRows)
private def box29675_8_gram31_left : Option (Grid 12) := box29675_8_gram31_leftRows.map Grid.ofRows
private theorem box29675_8_gram31_left_eq : splitChild? row29675Orientation.signs box29675_8_gram31_run0 0 0 0 8 (93550956456885) false = box29675_8_gram31_left := by decide +kernel

private def box29675_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_8_gram31_run0 0 0 0 8 (93550956456885) true).map Grid.toRows)
private def box29675_8_gram31_right : Option (Grid 12) := box29675_8_gram31_rightRows.map Grid.ofRows
private theorem box29675_8_gram31_right_eq : splitChild? row29675Orientation.signs box29675_8_gram31_run0 0 0 0 8 (93550956456885) true = box29675_8_gram31_right := by decide +kernel

private def box29675_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram31_left.bind (run row29675Orientation.signs 13 0x60b5b075b094758465839083b781508140817180874087208310))).map Grid.toRows)
private def box29675_8_gram32_run0 : Option (Grid 12) := box29675_8_gram32_run0Rows.map Grid.ofRows
private theorem box29675_8_gram32_run0_eq : (box29675_8_gram31_left.bind (run row29675Orientation.signs 13 0x60b5b075b094758465839083b781508140817180874087208310)) = box29675_8_gram32_run0 := by decide +kernel

private theorem box29675_8_gram32_run : box29675_8_gram31_left.bind (run row29675Orientation.signs 13 0x60b5b075b094758465839083b781508140817180874087208310) = box29675_8_gram32_run0 :=
  box29675_8_gram32_run0_eq

def box29675_8_gram32 : Tree 12 := .close 13 0x60b5b075b094758465839083b781508140817180874087208310
private theorem box29675_8_gram32_checked : box29675_8_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box29675_8_gram32_run (by decide +kernel)

private def box29675_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_8_gram31_right.bind (run row29675Orientation.signs 23 0x20b5b275b07575847082528187a02180b750a840874075402130b7a6b094a8939083b78150814081768032808310))).map Grid.toRows)
private def box29675_8_gram33_run0 : Option (Grid 12) := box29675_8_gram33_run0Rows.map Grid.ofRows
private theorem box29675_8_gram33_run0_eq : (box29675_8_gram31_right.bind (run row29675Orientation.signs 23 0x20b5b275b07575847082528187a02180b750a840874075402130b7a6b094a8939083b78150814081768032808310)) = box29675_8_gram33_run0 := by decide +kernel

private theorem box29675_8_gram33_run : box29675_8_gram31_right.bind (run row29675Orientation.signs 23 0x20b5b275b07575847082528187a02180b750a840874075402130b7a6b094a8939083b78150814081768032808310) = box29675_8_gram33_run0 :=
  box29675_8_gram33_run0_eq

def box29675_8_gram33 : Tree 12 := .close 23 0x20b5b275b07575847082528187a02180b750a840874075402130b7a6b094a8939083b78150814081768032808310
private theorem box29675_8_gram33_checked : box29675_8_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box29675_8_gram33_run (by decide +kernel)

def box29675_8_gram31 : Tree 12 := .split 27 0xb7a665727680ba40b09475847184508470828721a940b48590a47184a874b754a47087407540b895b485b1857584b891958194814081 0 8 (93550956456885) box29675_8_gram32 box29675_8_gram33
private theorem box29675_8_gram31_checked : box29675_8_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram31_run box29675_8_gram31_left_eq box29675_8_gram31_right_eq box29675_8_gram32_checked box29675_8_gram33_checked

def box29675_8_gram29 : Tree 12 := .split 26 0x71848154548187208154805454818154548181545481815454818154548181545481815454818154548181545481954181545481 0 8 (71634901499904) box29675_8_gram30 box29675_8_gram31
private theorem box29675_8_gram29_checked : box29675_8_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box29675_8_gram29_run box29675_8_gram29_left_eq box29675_8_gram29_right_eq box29675_8_gram30_checked box29675_8_gram31_checked

def box29675_8_gram3 : Tree 12 := .split 1 0x6082 1 8 (-68451477373796) box29675_8_gram4 box29675_8_gram29
theorem box29675_8_gram3_checked : box29675_8_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box29675_8_gram3_run box29675_8_gram3_left_eq box29675_8_gram3_right_eq box29675_8_gram4_checked box29675_8_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
