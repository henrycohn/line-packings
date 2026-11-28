module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box01.Bounds

/-! # Gram checks for row 13231 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram1_left.bind (run row13231Orientation.signs 2 0x64977584))).map Grid.toRows)
private def box13231_1_gram2_run0 : Option (Grid 12) := box13231_1_gram2_run0Rows.map Grid.ofRows
private theorem box13231_1_gram2_run0_eq : (box13231_1_gram1_left.bind (run row13231Orientation.signs 2 0x64977584)) = box13231_1_gram2_run0 := by decide +kernel

private theorem box13231_1_gram2_run : box13231_1_gram1_left.bind (run row13231Orientation.signs 2 0x64977584) = box13231_1_gram2_run0 :=
  box13231_1_gram2_run0_eq

private def box13231_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram2_run0 0 0 3 4 (62142239410324) false).map Grid.toRows)
private def box13231_1_gram2_left : Option (Grid 12) := box13231_1_gram2_leftRows.map Grid.ofRows
private theorem box13231_1_gram2_left_eq : splitChild? row13231Orientation.signs box13231_1_gram2_run0 0 0 3 4 (62142239410324) false = box13231_1_gram2_left := by decide +kernel

private def box13231_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram2_run0 0 0 3 4 (62142239410324) true).map Grid.toRows)
private def box13231_1_gram2_right : Option (Grid 12) := box13231_1_gram2_rightRows.map Grid.ofRows
private theorem box13231_1_gram2_right_eq : splitChild? row13231Orientation.signs box13231_1_gram2_run0 0 0 3 4 (62142239410324) true = box13231_1_gram2_right := by decide +kernel

private def box13231_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031))).map Grid.toRows)
private def box13231_1_gram3_run0 : Option (Grid 12) := box13231_1_gram3_run0Rows.map Grid.ofRows
private theorem box13231_1_gram3_run0_eq : (box13231_1_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031)) = box13231_1_gram3_run0 := by decide +kernel

private theorem box13231_1_gram3_run : box13231_1_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031) = box13231_1_gram3_run0 :=
  box13231_1_gram3_run0_eq

private def box13231_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram3_run0 0 0 4 7 (-141543404007840) false).map Grid.toRows)
private def box13231_1_gram3_left : Option (Grid 12) := box13231_1_gram3_leftRows.map Grid.ofRows
private theorem box13231_1_gram3_left_eq : splitChild? row13231Orientation.signs box13231_1_gram3_run0 0 0 4 7 (-141543404007840) false = box13231_1_gram3_left := by decide +kernel

private def box13231_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram3_run0 0 0 4 7 (-141543404007840) true).map Grid.toRows)
private def box13231_1_gram3_right : Option (Grid 12) := box13231_1_gram3_rightRows.map Grid.ofRows
private theorem box13231_1_gram3_right_eq : splitChild? row13231Orientation.signs box13231_1_gram3_run0 0 0 4 7 (-141543404007840) true = box13231_1_gram3_right := by decide +kernel

private def box13231_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram3_left.bind (run row13231Orientation.signs 3 0x649793748174))).map Grid.toRows)
private def box13231_1_gram4_run0 : Option (Grid 12) := box13231_1_gram4_run0Rows.map Grid.ofRows
private theorem box13231_1_gram4_run0_eq : (box13231_1_gram3_left.bind (run row13231Orientation.signs 3 0x649793748174)) = box13231_1_gram4_run0 := by decide +kernel

private theorem box13231_1_gram4_run : box13231_1_gram3_left.bind (run row13231Orientation.signs 3 0x649793748174) = box13231_1_gram4_run0 :=
  box13231_1_gram4_run0_eq

private def box13231_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram4_run0 0 0 3 4 (38411486819982) false).map Grid.toRows)
private def box13231_1_gram4_left : Option (Grid 12) := box13231_1_gram4_leftRows.map Grid.ofRows
private theorem box13231_1_gram4_left_eq : splitChild? row13231Orientation.signs box13231_1_gram4_run0 0 0 3 4 (38411486819982) false = box13231_1_gram4_left := by decide +kernel

private def box13231_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram4_run0 0 0 3 4 (38411486819982) true).map Grid.toRows)
private def box13231_1_gram4_right : Option (Grid 12) := box13231_1_gram4_rightRows.map Grid.ofRows
private theorem box13231_1_gram4_right_eq : splitChild? row13231Orientation.signs box13231_1_gram4_run0 0 0 3 4 (38411486819982) true = box13231_1_gram4_right := by decide +kernel

private def box13231_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram4_left.bind (run row13231Orientation.signs 14 0x512051435043538454b3538454b3b8438043a584a384748384734031))).map Grid.toRows)
private def box13231_1_gram5_run0 : Option (Grid 12) := box13231_1_gram5_run0Rows.map Grid.ofRows
private theorem box13231_1_gram5_run0_eq : (box13231_1_gram4_left.bind (run row13231Orientation.signs 14 0x512051435043538454b3538454b3b8438043a584a384748384734031)) = box13231_1_gram5_run0 := by decide +kernel

private theorem box13231_1_gram5_run : box13231_1_gram4_left.bind (run row13231Orientation.signs 14 0x512051435043538454b3538454b3b8438043a584a384748384734031) = box13231_1_gram5_run0 :=
  box13231_1_gram5_run0_eq

private def box13231_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram5_run0 0 0 4 7 (-156581988312858) false).map Grid.toRows)
private def box13231_1_gram5_left : Option (Grid 12) := box13231_1_gram5_leftRows.map Grid.ofRows
private theorem box13231_1_gram5_left_eq : splitChild? row13231Orientation.signs box13231_1_gram5_run0 0 0 4 7 (-156581988312858) false = box13231_1_gram5_left := by decide +kernel

private def box13231_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram5_run0 0 0 4 7 (-156581988312858) true).map Grid.toRows)
private def box13231_1_gram5_right : Option (Grid 12) := box13231_1_gram5_rightRows.map Grid.ofRows
private theorem box13231_1_gram5_right_eq : splitChild? row13231Orientation.signs box13231_1_gram5_run0 0 0 4 7 (-156581988312858) true = box13231_1_gram5_right := by decide +kernel

private def box13231_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram5_left.bind (run row13231Orientation.signs 16 0x907670848043605276a165a190316197a5b476a461949384ba74937491748473))).map Grid.toRows)
private def box13231_1_gram6_run0 : Option (Grid 12) := box13231_1_gram6_run0Rows.map Grid.ofRows
private theorem box13231_1_gram6_run0_eq : (box13231_1_gram5_left.bind (run row13231Orientation.signs 16 0x907670848043605276a165a190316197a5b476a461949384ba74937491748473)) = box13231_1_gram6_run0 := by decide +kernel

private theorem box13231_1_gram6_run : box13231_1_gram5_left.bind (run row13231Orientation.signs 16 0x907670848043605276a165a190316197a5b476a461949384ba74937491748473) = box13231_1_gram6_run0 :=
  box13231_1_gram6_run0_eq

def box13231_1_gram6 : Tree 12 := .close 16 0x907670848043605276a165a190316197a5b476a461949384ba74937491748473
private theorem box13231_1_gram6_checked : box13231_1_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram6_run (by decide +kernel)

private def box13231_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram5_right.bind (run row13231Orientation.signs 32 0x761061977063605276a1638061708640613065a454b35043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a461947084ba74a3749174))).map Grid.toRows)
private def box13231_1_gram7_run0 : Option (Grid 12) := box13231_1_gram7_run0Rows.map Grid.ofRows
private theorem box13231_1_gram7_run0_eq : (box13231_1_gram5_right.bind (run row13231Orientation.signs 32 0x761061977063605276a1638061708640613065a454b35043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a461947084ba74a3749174)) = box13231_1_gram7_run0 := by decide +kernel

private theorem box13231_1_gram7_run : box13231_1_gram5_right.bind (run row13231Orientation.signs 32 0x761061977063605276a1638061708640613065a454b35043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a461947084ba74a3749174) = box13231_1_gram7_run0 :=
  box13231_1_gram7_run0_eq

def box13231_1_gram7 : Tree 12 := .close 32 0x761061977063605276a1638061708640613065a454b35043605265a1b387a5b4538465b354b3b84363b963a76197b387b8a4b6a476a461947084ba74a3749174
private theorem box13231_1_gram7_checked : box13231_1_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram7_run (by decide +kernel)

def box13231_1_gram5 : Tree 12 := .split 14 0x512051435043538454b3538454b3b8438043a584a384748384734031 4 7 (-156581988312858) box13231_1_gram6 box13231_1_gram7
private theorem box13231_1_gram5_checked : box13231_1_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram5_run box13231_1_gram5_left_eq box13231_1_gram5_right_eq box13231_1_gram6_checked box13231_1_gram7_checked

private def box13231_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram4_right.bind (run row13231Orientation.signs 32 0x761061976152605276a160712150a1847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba7493749174748384734031))).map Grid.toRows)
private def box13231_1_gram8_run0 : Option (Grid 12) := box13231_1_gram8_run0Rows.map Grid.ofRows
private theorem box13231_1_gram8_run0_eq : (box13231_1_gram4_right.bind (run row13231Orientation.signs 32 0x761061976152605276a160712150a1847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba7493749174748384734031)) = box13231_1_gram8_run0 := by decide +kernel

private theorem box13231_1_gram8_run : box13231_1_gram4_right.bind (run row13231Orientation.signs 32 0x761061976152605276a160712150a1847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba7493749174748384734031) = box13231_1_gram8_run0 :=
  box13231_1_gram8_run0_eq

def box13231_1_gram8 : Tree 12 := .close 32 0x761061976152605276a160712150a1847084508465b3718381435143804370435043514063b963a7b6a476a46194a38453845084ba7493749174748384734031
private theorem box13231_1_gram8_checked : box13231_1_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram8_run (by decide +kernel)

def box13231_1_gram4 : Tree 12 := .split 3 0x649793748174 3 4 (38411486819982) box13231_1_gram5 box13231_1_gram8
private theorem box13231_1_gram4_checked : box13231_1_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram4_run box13231_1_gram4_left_eq box13231_1_gram4_right_eq box13231_1_gram5_checked box13231_1_gram8_checked

private def box13231_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram3_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_1_gram9_run0 : Option (Grid 12) := box13231_1_gram9_run0Rows.map Grid.ofRows
private theorem box13231_1_gram9_run0_eq : (box13231_1_gram3_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_1_gram9_run0 := by decide +kernel

private theorem box13231_1_gram9_run : box13231_1_gram3_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_1_gram9_run0 :=
  box13231_1_gram9_run0_eq

private def box13231_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram9_run0 0 0 3 4 (38411486819982) false).map Grid.toRows)
private def box13231_1_gram9_left : Option (Grid 12) := box13231_1_gram9_leftRows.map Grid.ofRows
private theorem box13231_1_gram9_left_eq : splitChild? row13231Orientation.signs box13231_1_gram9_run0 0 0 3 4 (38411486819982) false = box13231_1_gram9_left := by decide +kernel

private def box13231_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram9_run0 0 0 3 4 (38411486819982) true).map Grid.toRows)
private def box13231_1_gram9_right : Option (Grid 12) := box13231_1_gram9_rightRows.map Grid.ofRows
private theorem box13231_1_gram9_right_eq : splitChild? row13231Orientation.signs box13231_1_gram9_run0 0 0 3 4 (38411486819982) true = box13231_1_gram9_right := by decide +kernel

private def box13231_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram9_left.bind (run row13231Orientation.signs 3 0xa3b4b05454b3))).map Grid.toRows)
private def box13231_1_gram10_run0 : Option (Grid 12) := box13231_1_gram10_run0Rows.map Grid.ofRows
private theorem box13231_1_gram10_run0_eq : (box13231_1_gram9_left.bind (run row13231Orientation.signs 3 0xa3b4b05454b3)) = box13231_1_gram10_run0 := by decide +kernel

private theorem box13231_1_gram10_run : box13231_1_gram9_left.bind (run row13231Orientation.signs 3 0xa3b4b05454b3) = box13231_1_gram10_run0 :=
  box13231_1_gram10_run0_eq

private def box13231_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram10_run0 0 0 4 7 (-122841703308013) false).map Grid.toRows)
private def box13231_1_gram10_left : Option (Grid 12) := box13231_1_gram10_leftRows.map Grid.ofRows
private theorem box13231_1_gram10_left_eq : splitChild? row13231Orientation.signs box13231_1_gram10_run0 0 0 4 7 (-122841703308013) false = box13231_1_gram10_left := by decide +kernel

private def box13231_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram10_run0 0 0 4 7 (-122841703308013) true).map Grid.toRows)
private def box13231_1_gram10_right : Option (Grid 12) := box13231_1_gram10_rightRows.map Grid.ofRows
private theorem box13231_1_gram10_right_eq : splitChild? row13231Orientation.signs box13231_1_gram10_run0 0 0 4 7 (-122841703308013) true = box13231_1_gram10_right := by decide +kernel

private def box13231_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram10_left.bind (run row13231Orientation.signs 10 0x619454b3b3a76497a3b4b6a4ba74a37491748473))).map Grid.toRows)
private def box13231_1_gram11_run0 : Option (Grid 12) := box13231_1_gram11_run0Rows.map Grid.ofRows
private theorem box13231_1_gram11_run0_eq : (box13231_1_gram10_left.bind (run row13231Orientation.signs 10 0x619454b3b3a76497a3b4b6a4ba74a37491748473)) = box13231_1_gram11_run0 := by decide +kernel

private theorem box13231_1_gram11_run : box13231_1_gram10_left.bind (run row13231Orientation.signs 10 0x619454b3b3a76497a3b4b6a4ba74a37491748473) = box13231_1_gram11_run0 :=
  box13231_1_gram11_run0_eq

private def box13231_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram11_run0 0 0 3 4 (26546110524811) false).map Grid.toRows)
private def box13231_1_gram11_left : Option (Grid 12) := box13231_1_gram11_leftRows.map Grid.ofRows
private theorem box13231_1_gram11_left_eq : splitChild? row13231Orientation.signs box13231_1_gram11_run0 0 0 3 4 (26546110524811) false = box13231_1_gram11_left := by decide +kernel

private def box13231_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram11_run0 0 0 3 4 (26546110524811) true).map Grid.toRows)
private def box13231_1_gram11_right : Option (Grid 12) := box13231_1_gram11_rightRows.map Grid.ofRows
private theorem box13231_1_gram11_right_eq : splitChild? row13231Orientation.signs box13231_1_gram11_run0 0 0 3 4 (26546110524811) true = box13231_1_gram11_right := by decide +kernel

private def box13231_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram11_left.bind (run row13231Orientation.signs 28 0x312032b9219792a672a6b254a251725142512130a9b7a5b7325454b3b943425151204210b3a775b49384a37454b384737543514350434031))).map Grid.toRows)
private def box13231_1_gram12_run0 : Option (Grid 12) := box13231_1_gram12_run0Rows.map Grid.ofRows
private theorem box13231_1_gram12_run0_eq : (box13231_1_gram11_left.bind (run row13231Orientation.signs 28 0x312032b9219792a672a6b254a251725142512130a9b7a5b7325454b3b943425151204210b3a775b49384a37454b384737543514350434031)) = box13231_1_gram12_run0 := by decide +kernel

private theorem box13231_1_gram12_run : box13231_1_gram11_left.bind (run row13231Orientation.signs 28 0x312032b9219792a672a6b254a251725142512130a9b7a5b7325454b3b943425151204210b3a775b49384a37454b384737543514350434031) = box13231_1_gram12_run0 :=
  box13231_1_gram12_run0_eq

def box13231_1_gram12 : Tree 12 := .close 28 0x312032b9219792a672a6b254a251725142512130a9b7a5b7325454b3b943425151204210b3a775b49384a37454b384737543514350434031
private theorem box13231_1_gram12_checked : box13231_1_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram12_run (by decide +kernel)

private def box13231_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram11_right.bind (run row13231Orientation.signs 32 0x409660949062605265a1a5716120a5b792a675b4a1b4b17465b354b371837543814351436052a971a25121b0b2505120a5b763a7b1a775b463945384937454b371838473754381435143b043504390414031))).map Grid.toRows)
private def box13231_1_gram13_run0 : Option (Grid 12) := box13231_1_gram13_run0Rows.map Grid.ofRows
private theorem box13231_1_gram13_run0_eq : (box13231_1_gram11_right.bind (run row13231Orientation.signs 32 0x409660949062605265a1a5716120a5b792a675b4a1b4b17465b354b371837543814351436052a971a25121b0b2505120a5b763a7b1a775b463945384937454b371838473754381435143b043504390414031)) = box13231_1_gram13_run0 := by decide +kernel

private def box13231_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram13_run0.bind (run row13231Orientation.signs 9 0x409660949062605265a1a5716120a5b792a6))).map Grid.toRows)
private def box13231_1_gram13_run32 : Option (Grid 12) := box13231_1_gram13_run32Rows.map Grid.ofRows
private theorem box13231_1_gram13_run32_eq : (box13231_1_gram13_run0.bind (run row13231Orientation.signs 9 0x409660949062605265a1a5716120a5b792a6)) = box13231_1_gram13_run32 := by decide +kernel

private theorem box13231_1_gram13_run : box13231_1_gram11_right.bind (run row13231Orientation.signs 41 0x409660949062605265a1a5716120a5b792a675b4a1b4b17465b354b371837543814351436052a971a25121b0b2505120a5b763a7b1a775b463945384937454b371838473754381435143b043504390414031) = box13231_1_gram13_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0x409660949062605265a1a5716120a5b792a675b4a1b4b17465b354b371837543814351436052a971a25121b0b2505120a5b763a7b1a775b463945384937454b371838473754381435143b043504390414031 box13231_1_gram13_run0_eq (box13231_1_gram13_run32_eq)

def box13231_1_gram13 : Tree 12 := .close 41 0x409660949062605265a1a5716120a5b792a675b4a1b4b17465b354b371837543814351436052a971a25121b0b2505120a5b763a7b1a775b463945384937454b371838473754381435143b043504390414031
private theorem box13231_1_gram13_checked : box13231_1_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram13_run (by decide +kernel)

def box13231_1_gram11 : Tree 12 := .split 10 0x619454b3b3a76497a3b4b6a4ba74a37491748473 3 4 (26546110524811) box13231_1_gram12 box13231_1_gram13
private theorem box13231_1_gram11_checked : box13231_1_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram11_run box13231_1_gram11_left_eq box13231_1_gram11_right_eq box13231_1_gram12_checked box13231_1_gram13_checked

private def box13231_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram10_right.bind (run row13231Orientation.signs 30 0x9076605276a190716170612090a6704350436052a031a3b4a1b465a4b17454b370b3a073b0439041a9b7a5b7b3a7b1a776a46194ba74a37491747543))).map Grid.toRows)
private def box13231_1_gram14_run0 : Option (Grid 12) := box13231_1_gram14_run0Rows.map Grid.ofRows
private theorem box13231_1_gram14_run0_eq : (box13231_1_gram10_right.bind (run row13231Orientation.signs 30 0x9076605276a190716170612090a6704350436052a031a3b4a1b465a4b17454b370b3a073b0439041a9b7a5b7b3a7b1a776a46194ba74a37491747543)) = box13231_1_gram14_run0 := by decide +kernel

private theorem box13231_1_gram14_run : box13231_1_gram10_right.bind (run row13231Orientation.signs 30 0x9076605276a190716170612090a6704350436052a031a3b4a1b465a4b17454b370b3a073b0439041a9b7a5b7b3a7b1a776a46194ba74a37491747543) = box13231_1_gram14_run0 :=
  box13231_1_gram14_run0_eq

def box13231_1_gram14 : Tree 12 := .close 30 0x9076605276a190716170612090a6704350436052a031a3b4a1b465a4b17454b370b3a073b0439041a9b7a5b7b3a7b1a776a46194ba74a37491747543
private theorem box13231_1_gram14_checked : box13231_1_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram14_run (by decide +kernel)

def box13231_1_gram10 : Tree 12 := .split 3 0xa3b4b05454b3 4 7 (-122841703308013) box13231_1_gram11 box13231_1_gram14
private theorem box13231_1_gram10_checked : box13231_1_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram10_run box13231_1_gram10_left_eq box13231_1_gram10_right_eq box13231_1_gram11_checked box13231_1_gram14_checked

private def box13231_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram9_right.bind (run row13231Orientation.signs 11 0x612051436052b140514070b454b3b043504390414031))).map Grid.toRows)
private def box13231_1_gram15_run0 : Option (Grid 12) := box13231_1_gram15_run0Rows.map Grid.ofRows
private theorem box13231_1_gram15_run0_eq : (box13231_1_gram9_right.bind (run row13231Orientation.signs 11 0x612051436052b140514070b454b3b043504390414031)) = box13231_1_gram15_run0 := by decide +kernel

private theorem box13231_1_gram15_run : box13231_1_gram9_right.bind (run row13231Orientation.signs 11 0x612051436052b140514070b454b3b043504390414031) = box13231_1_gram15_run0 :=
  box13231_1_gram15_run0_eq

private def box13231_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram15_run0 0 0 4 7 (-122841703308013) false).map Grid.toRows)
private def box13231_1_gram15_left : Option (Grid 12) := box13231_1_gram15_leftRows.map Grid.ofRows
private theorem box13231_1_gram15_left_eq : splitChild? row13231Orientation.signs box13231_1_gram15_run0 0 0 4 7 (-122841703308013) false = box13231_1_gram15_left := by decide +kernel

private def box13231_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram15_run0 0 0 4 7 (-122841703308013) true).map Grid.toRows)
private def box13231_1_gram15_right : Option (Grid 12) := box13231_1_gram15_rightRows.map Grid.ofRows
private theorem box13231_1_gram15_right_eq : splitChild? row13231Orientation.signs box13231_1_gram15_run0 0 0 4 7 (-122841703308013) true = box13231_1_gram15_right := by decide +kernel

private def box13231_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram15_left.bind (run row13231Orientation.signs 9 0xa5b3b1a76497a5b4a3b4b8a4ba7491748473))).map Grid.toRows)
private def box13231_1_gram16_run0 : Option (Grid 12) := box13231_1_gram16_run0Rows.map Grid.ofRows
private theorem box13231_1_gram16_run0_eq : (box13231_1_gram15_left.bind (run row13231Orientation.signs 9 0xa5b3b1a76497a5b4a3b4b8a4ba7491748473)) = box13231_1_gram16_run0 := by decide +kernel

private theorem box13231_1_gram16_run : box13231_1_gram15_left.bind (run row13231Orientation.signs 9 0xa5b3b1a76497a5b4a3b4b8a4ba7491748473) = box13231_1_gram16_run0 :=
  box13231_1_gram16_run0_eq

private def box13231_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram16_run0 0 0 3 4 (50276863115153) false).map Grid.toRows)
private def box13231_1_gram16_left : Option (Grid 12) := box13231_1_gram16_leftRows.map Grid.ofRows
private theorem box13231_1_gram16_left_eq : splitChild? row13231Orientation.signs box13231_1_gram16_run0 0 0 3 4 (50276863115153) false = box13231_1_gram16_left := by decide +kernel

private def box13231_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram16_run0 0 0 3 4 (50276863115153) true).map Grid.toRows)
private def box13231_1_gram16_right : Option (Grid 12) := box13231_1_gram16_rightRows.map Grid.ofRows
private theorem box13231_1_gram16_right_eq : splitChild? row13231Orientation.signs box13231_1_gram16_run0 0 0 3 4 (50276863115153) true = box13231_1_gram16_right := by decide +kernel

private def box13231_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram16_left.bind (run row13231Orientation.signs 24 0x429692b3b2534253324092a642a654b3a971a25142512150b3a7a1b4a5849384a374b174718384738143514350434031))).map Grid.toRows)
private def box13231_1_gram17_run0 : Option (Grid 12) := box13231_1_gram17_run0Rows.map Grid.ofRows
private theorem box13231_1_gram17_run0_eq : (box13231_1_gram16_left.bind (run row13231Orientation.signs 24 0x429692b3b2534253324092a642a654b3a971a25142512150b3a7a1b4a5849384a374b174718384738143514350434031)) = box13231_1_gram17_run0 := by decide +kernel

private theorem box13231_1_gram17_run : box13231_1_gram16_left.bind (run row13231Orientation.signs 24 0x429692b3b2534253324092a642a654b3a971a25142512150b3a7a1b4a5849384a374b174718384738143514350434031) = box13231_1_gram17_run0 :=
  box13231_1_gram17_run0_eq

def box13231_1_gram17 : Tree 12 := .close 24 0x429692b3b2534253324092a642a654b3a971a25142512150b3a7a1b4a5849384a374b174718384738143514350434031
private theorem box13231_1_gram17_checked : box13231_1_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram17_run (by decide +kernel)

private def box13231_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram16_right.bind (run row13231Orientation.signs 32 0x32ba32b992a6a296a384a2b392b3b253a971a8713240b38742a6a1b47183b1438143a2514251b2502150b840b140a230a3b4a0b4a584938484735143b043804350434031))).map Grid.toRows)
private def box13231_1_gram18_run0 : Option (Grid 12) := box13231_1_gram18_run0Rows.map Grid.ofRows
private theorem box13231_1_gram18_run0_eq : (box13231_1_gram16_right.bind (run row13231Orientation.signs 32 0x32ba32b992a6a296a384a2b392b3b253a971a8713240b38742a6a1b47183b1438143a2514251b2502150b840b140a230a3b4a0b4a584938484735143b043804350434031)) = box13231_1_gram18_run0 := by decide +kernel

private def box13231_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram18_run0.bind (run row13231Orientation.signs 2 0x32ba32b9))).map Grid.toRows)
private def box13231_1_gram18_run32 : Option (Grid 12) := box13231_1_gram18_run32Rows.map Grid.ofRows
private theorem box13231_1_gram18_run32_eq : (box13231_1_gram18_run0.bind (run row13231Orientation.signs 2 0x32ba32b9)) = box13231_1_gram18_run32 := by decide +kernel

private theorem box13231_1_gram18_run : box13231_1_gram16_right.bind (run row13231Orientation.signs 34 0x32ba32b992a6a296a384a2b392b3b253a971a8713240b38742a6a1b47183b1438143a2514251b2502150b840b140a230a3b4a0b4a584938484735143b043804350434031) = box13231_1_gram18_run32 :=
  run_from_eq row13231Orientation.signs 32 2 0x32ba32b992a6a296a384a2b392b3b253a971a8713240b38742a6a1b47183b1438143a2514251b2502150b840b140a230a3b4a0b4a584938484735143b043804350434031 box13231_1_gram18_run0_eq (box13231_1_gram18_run32_eq)

def box13231_1_gram18 : Tree 12 := .close 34 0x32ba32b992a6a296a384a2b392b3b253a971a8713240b38742a6a1b47183b1438143a2514251b2502150b840b140a230a3b4a0b4a584938484735143b043804350434031
private theorem box13231_1_gram18_checked : box13231_1_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram18_run (by decide +kernel)

def box13231_1_gram16 : Tree 12 := .split 9 0xa5b3b1a76497a5b4a3b4b8a4ba7491748473 3 4 (50276863115153) box13231_1_gram17 box13231_1_gram18
private theorem box13231_1_gram16_checked : box13231_1_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram16_run box13231_1_gram16_left_eq box13231_1_gram16_right_eq box13231_1_gram17_checked box13231_1_gram18_checked

private def box13231_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram15_right.bind (run row13231Orientation.signs 32 0x729092707240423072b932b9b3a792a642a690a6a29672b5a3b4a0b4a2b392b372b3b2536470b2503240b3a74296a3b4b9a4b043504376a142516470a9b7b3a792a6a1b4b9a4a974a3749074607454b3b14376a19071a251a9b7a5b7b3a7b1a7a3b4a1b476a461949384ba74b374b1749174847375437043))).map Grid.toRows)
private def box13231_1_gram19_run0 : Option (Grid 12) := box13231_1_gram19_run0Rows.map Grid.ofRows
private theorem box13231_1_gram19_run0_eq : (box13231_1_gram15_right.bind (run row13231Orientation.signs 32 0x729092707240423072b932b9b3a792a642a690a6a29672b5a3b4a0b4a2b392b372b3b2536470b2503240b3a74296a3b4b9a4b043504376a142516470a9b7b3a792a6a1b4b9a4a974a3749074607454b3b14376a19071a251a9b7a5b7b3a7b1a7a3b4a1b476a461949384ba74b374b1749174847375437043)) = box13231_1_gram19_run0 := by decide +kernel

private def box13231_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram19_run0.bind (run row13231Orientation.signs 28 0x729092707240423072b932b9b3a792a642a690a6a29672b5a3b4a0b4a2b392b372b3b2536470b2503240b3a74296a3b4b9a4b043504376a1))).map Grid.toRows)
private def box13231_1_gram19_run32 : Option (Grid 12) := box13231_1_gram19_run32Rows.map Grid.ofRows
private theorem box13231_1_gram19_run32_eq : (box13231_1_gram19_run0.bind (run row13231Orientation.signs 28 0x729092707240423072b932b9b3a792a642a690a6a29672b5a3b4a0b4a2b392b372b3b2536470b2503240b3a74296a3b4b9a4b043504376a1)) = box13231_1_gram19_run32 := by decide +kernel

private theorem box13231_1_gram19_run : box13231_1_gram15_right.bind (run row13231Orientation.signs 60 0x729092707240423072b932b9b3a792a642a690a6a29672b5a3b4a0b4a2b392b372b3b2536470b2503240b3a74296a3b4b9a4b043504376a142516470a9b7b3a792a6a1b4b9a4a974a3749074607454b3b14376a19071a251a9b7a5b7b3a7b1a7a3b4a1b476a461949384ba74b374b1749174847375437043) = box13231_1_gram19_run32 :=
  run_from_eq row13231Orientation.signs 32 28 0x729092707240423072b932b9b3a792a642a690a6a29672b5a3b4a0b4a2b392b372b3b2536470b2503240b3a74296a3b4b9a4b043504376a142516470a9b7b3a792a6a1b4b9a4a974a3749074607454b3b14376a19071a251a9b7a5b7b3a7b1a7a3b4a1b476a461949384ba74b374b1749174847375437043 box13231_1_gram19_run0_eq (box13231_1_gram19_run32_eq)

def box13231_1_gram19 : Tree 12 := .close 60 0x729092707240423072b932b9b3a792a642a690a6a29672b5a3b4a0b4a2b392b372b3b2536470b2503240b3a74296a3b4b9a4b043504376a142516470a9b7b3a792a6a1b4b9a4a974a3749074607454b3b14376a19071a251a9b7a5b7b3a7b1a7a3b4a1b476a461949384ba74b374b1749174847375437043
private theorem box13231_1_gram19_checked : box13231_1_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram19_run (by decide +kernel)

def box13231_1_gram15 : Tree 12 := .split 11 0x612051436052b140514070b454b3b043504390414031 4 7 (-122841703308013) box13231_1_gram16 box13231_1_gram19
private theorem box13231_1_gram15_checked : box13231_1_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box13231_1_gram15_run box13231_1_gram15_left_eq box13231_1_gram15_right_eq box13231_1_gram16_checked box13231_1_gram19_checked

def box13231_1_gram9 : Tree 12 := .split 1 0xba74 3 4 (38411486819982) box13231_1_gram10 box13231_1_gram15
private theorem box13231_1_gram9_checked : box13231_1_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_1_gram9_run box13231_1_gram9_left_eq box13231_1_gram9_right_eq box13231_1_gram10_checked box13231_1_gram15_checked

def box13231_1_gram3 : Tree 12 := .split 4 0xb054504354b34031 4 7 (-141543404007840) box13231_1_gram4 box13231_1_gram9
private theorem box13231_1_gram3_checked : box13231_1_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram3_run box13231_1_gram3_left_eq box13231_1_gram3_right_eq box13231_1_gram4_checked box13231_1_gram9_checked

private def box13231_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram2_right.bind (run row13231Orientation.signs 1 0x7483))).map Grid.toRows)
private def box13231_1_gram20_run0 : Option (Grid 12) := box13231_1_gram20_run0Rows.map Grid.ofRows
private theorem box13231_1_gram20_run0_eq : (box13231_1_gram2_right.bind (run row13231Orientation.signs 1 0x7483)) = box13231_1_gram20_run0 := by decide +kernel

private theorem box13231_1_gram20_run : box13231_1_gram2_right.bind (run row13231Orientation.signs 1 0x7483) = box13231_1_gram20_run0 :=
  box13231_1_gram20_run0_eq

private def box13231_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram20_run0 0 0 4 7 (-129595451649678) false).map Grid.toRows)
private def box13231_1_gram20_left : Option (Grid 12) := box13231_1_gram20_leftRows.map Grid.ofRows
private theorem box13231_1_gram20_left_eq : splitChild? row13231Orientation.signs box13231_1_gram20_run0 0 0 4 7 (-129595451649678) false = box13231_1_gram20_left := by decide +kernel

private def box13231_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram20_run0 0 0 4 7 (-129595451649678) true).map Grid.toRows)
private def box13231_1_gram20_right : Option (Grid 12) := box13231_1_gram20_rightRows.map Grid.ofRows
private theorem box13231_1_gram20_right_eq : splitChild? row13231Orientation.signs box13231_1_gram20_run0 0 0 4 7 (-129595451649678) true = box13231_1_gram20_right := by decide +kernel

private def box13231_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram20_left.bind (run row13231Orientation.signs 32 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738073814370436052403164808640a3b7b3a763a7b3874387a3b470845084ba7465b354b3b8a3748384738073704360529041403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4ba74b8a37483847354b7a3b7b3a764974387a3b4ba749374917481748473))).map Grid.toRows)
private def box13231_1_gram21_run0 : Option (Grid 12) := box13231_1_gram21_run0Rows.map Grid.ofRows
private theorem box13231_1_gram21_run0_eq : (box13231_1_gram20_left.bind (run row13231Orientation.signs 32 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738073814370436052403164808640a3b7b3a763a7b3874387a3b470845084ba7465b354b3b8a3748384738073704360529041403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4ba74b8a37483847354b7a3b7b3a764974387a3b4ba749374917481748473)) = box13231_1_gram21_run0 := by decide +kernel

private def box13231_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram21_run0.bind (run row13231Orientation.signs 32 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738073814370436052403164808640a3b7b3a763a7b3874387a3b470845084ba7465b354b3b8a3748384738073704360529041403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084))).map Grid.toRows)
private def box13231_1_gram21_run32 : Option (Grid 12) := box13231_1_gram21_run32Rows.map Grid.ofRows
private theorem box13231_1_gram21_run32_eq : (box13231_1_gram21_run0.bind (run row13231Orientation.signs 32 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738073814370436052403164808640a3b7b3a763a7b3874387a3b470845084ba7465b354b3b8a3748384738073704360529041403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084)) = box13231_1_gram21_run32 := by decide +kernel

private def box13231_1_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram21_run32.bind (run row13231Orientation.signs 32 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a37483847380738143704360524031))).map Grid.toRows)
private def box13231_1_gram21_run64 : Option (Grid 12) := box13231_1_gram21_run64Rows.map Grid.ofRows
private theorem box13231_1_gram21_run64_eq : (box13231_1_gram21_run32.bind (run row13231Orientation.signs 32 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a37483847380738143704360524031)) = box13231_1_gram21_run64 := by decide +kernel

private def box13231_1_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram21_run64.bind (run row13231Orientation.signs 32 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084))).map Grid.toRows)
private def box13231_1_gram21_run96 : Option (Grid 12) := box13231_1_gram21_run96Rows.map Grid.ofRows
private theorem box13231_1_gram21_run96_eq : (box13231_1_gram21_run64.bind (run row13231Orientation.signs 32 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084)) = box13231_1_gram21_run96 := by decide +kernel

private def box13231_1_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram21_run96.bind (run row13231Orientation.signs 5 0x63106398619791766194))).map Grid.toRows)
private def box13231_1_gram21_run128 : Option (Grid 12) := box13231_1_gram21_run128Rows.map Grid.ofRows
private theorem box13231_1_gram21_run128_eq : (box13231_1_gram21_run96.bind (run row13231Orientation.signs 5 0x63106398619791766194)) = box13231_1_gram21_run128 := by decide +kernel

private theorem box13231_1_gram21_run : box13231_1_gram20_left.bind (run row13231Orientation.signs 133 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738073814370436052403164808640a3b7b3a763a7b3874387a3b470845084ba7465b354b3b8a3748384738073704360529041403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4ba74b8a37483847354b7a3b7b3a764974387a3b4ba749374917481748473) = box13231_1_gram21_run128 :=
  run_from_eq row13231Orientation.signs 32 101 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738073814370436052403164808640a3b7b3a763a7b3874387a3b470845084ba7465b354b3b8a3748384738073704360529041403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4ba74b8a37483847354b7a3b7b3a764974387a3b4ba749374917481748473 box13231_1_gram21_run0_eq (run_from_eq row13231Orientation.signs 32 69 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738073814370436052403164808640a3b7b3a763a7b3874387a3b470845084ba7465b354b3b8a3748384738073704360529041403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084 box13231_1_gram21_run32_eq (run_from_eq row13231Orientation.signs 32 37 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a37483847380738143704360524031 box13231_1_gram21_run64_eq (run_from_eq row13231Orientation.signs 32 5 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084 box13231_1_gram21_run96_eq (box13231_1_gram21_run128_eq))))

def box13231_1_gram21 : Tree 12 := .close 133 0x631063986197917661946094605276a1904164806180864061306398619776a460945084907465b354b38473807360524031648086406398b3a7b3874387a3b4b8a4b6a4619470845084ba7465b354b3b8a374838473807360524031648086406398a3b7b3a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738073814370436052403164808640a3b7b3a763a7b3874387a3b470845084ba7465b354b3b8a3748384738073704360529041403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4ba74b8a37483847354b7a3b7b3a764974387a3b4ba749374917481748473
private theorem box13231_1_gram21_checked : box13231_1_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram21_run (by decide +kernel)

private def box13231_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74))).map Grid.toRows)
private def box13231_1_gram22_run0 : Option (Grid 12) := box13231_1_gram22_run0Rows.map Grid.ofRows
private theorem box13231_1_gram22_run0_eq : (box13231_1_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74)) = box13231_1_gram22_run0 := by decide +kernel

private theorem box13231_1_gram22_run : box13231_1_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74) = box13231_1_gram22_run0 :=
  box13231_1_gram22_run0_eq

private def box13231_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram22_run0 0 0 3 4 (85872992000666) false).map Grid.toRows)
private def box13231_1_gram22_left : Option (Grid 12) := box13231_1_gram22_leftRows.map Grid.ofRows
private theorem box13231_1_gram22_left_eq : splitChild? row13231Orientation.signs box13231_1_gram22_run0 0 0 3 4 (85872992000666) false = box13231_1_gram22_left := by decide +kernel

private def box13231_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram22_run0 0 0 3 4 (85872992000666) true).map Grid.toRows)
private def box13231_1_gram22_right : Option (Grid 12) := box13231_1_gram22_rightRows.map Grid.ofRows
private theorem box13231_1_gram22_right_eq : splitChild? row13231Orientation.signs box13231_1_gram22_run0 0 0 3 4 (85872992000666) true = box13231_1_gram22_right := by decide +kernel

private def box13231_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram22_left.bind (run row13231Orientation.signs 10 0x6052708380435043421054b38473b04390414031))).map Grid.toRows)
private def box13231_1_gram23_run0 : Option (Grid 12) := box13231_1_gram23_run0Rows.map Grid.ofRows
private theorem box13231_1_gram23_run0_eq : (box13231_1_gram22_left.bind (run row13231Orientation.signs 10 0x6052708380435043421054b38473b04390414031)) = box13231_1_gram23_run0 := by decide +kernel

private theorem box13231_1_gram23_run : box13231_1_gram22_left.bind (run row13231Orientation.signs 10 0x6052708380435043421054b38473b04390414031) = box13231_1_gram23_run0 :=
  box13231_1_gram23_run0_eq

private def box13231_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram23_run0 0 0 4 7 (-116867727128932) false).map Grid.toRows)
private def box13231_1_gram23_left : Option (Grid 12) := box13231_1_gram23_leftRows.map Grid.ofRows
private theorem box13231_1_gram23_left_eq : splitChild? row13231Orientation.signs box13231_1_gram23_run0 0 0 4 7 (-116867727128932) false = box13231_1_gram23_left := by decide +kernel

private def box13231_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram23_run0 0 0 4 7 (-116867727128932) true).map Grid.toRows)
private def box13231_1_gram23_right : Option (Grid 12) := box13231_1_gram23_rightRows.map Grid.ofRows
private theorem box13231_1_gram23_right_eq : splitChild? row13231Orientation.signs box13231_1_gram23_run0 0 0 4 7 (-116867727128932) true = box13231_1_gram23_right := by decide +kernel

private def box13231_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram23_left.bind (run row13231Orientation.signs 21 0x32baa29692b3b2533240b38742a6b285b8a382a0a230a3b7b3a76497a296a3b4a0b4b9a4b8a4ba74a974))).map Grid.toRows)
private def box13231_1_gram24_run0 : Option (Grid 12) := box13231_1_gram24_run0Rows.map Grid.ofRows
private theorem box13231_1_gram24_run0_eq : (box13231_1_gram23_left.bind (run row13231Orientation.signs 21 0x32baa29692b3b2533240b38742a6b285b8a382a0a230a3b7b3a76497a296a3b4a0b4b9a4b8a4ba74a974)) = box13231_1_gram24_run0 := by decide +kernel

private theorem box13231_1_gram24_run : box13231_1_gram23_left.bind (run row13231Orientation.signs 21 0x32baa29692b3b2533240b38742a6b285b8a382a0a230a3b7b3a76497a296a3b4a0b4b9a4b8a4ba74a974) = box13231_1_gram24_run0 :=
  box13231_1_gram24_run0_eq

def box13231_1_gram24 : Tree 12 := .close 21 0x32baa29692b3b2533240b38742a6b285b8a382a0a230a3b7b3a76497a296a3b4a0b4b9a4b8a4ba74a974
private theorem box13231_1_gram24_checked : box13231_1_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box13231_1_gram24_run (by decide +kernel)

private def box13231_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram23_right.bind (run row13231Orientation.signs 29 0xb092b052b29092a690a6b285b9a4607476a182a0b840a230612064a9a9b7a296a3b4a1b4a0b4b9a476a46194ba74a974b1749174b07490747043))).map Grid.toRows)
private def box13231_1_gram25_run0 : Option (Grid 12) := box13231_1_gram25_run0Rows.map Grid.ofRows
private theorem box13231_1_gram25_run0_eq : (box13231_1_gram23_right.bind (run row13231Orientation.signs 29 0xb092b052b29092a690a6b285b9a4607476a182a0b840a230612064a9a9b7a296a3b4a1b4a0b4b9a476a46194ba74a974b1749174b07490747043)) = box13231_1_gram25_run0 := by decide +kernel

private theorem box13231_1_gram25_run : box13231_1_gram23_right.bind (run row13231Orientation.signs 29 0xb092b052b29092a690a6b285b9a4607476a182a0b840a230612064a9a9b7a296a3b4a1b4a0b4b9a476a46194ba74a974b1749174b07490747043) = box13231_1_gram25_run0 :=
  box13231_1_gram25_run0_eq

def box13231_1_gram25 : Tree 12 := .close 29 0xb092b052b29092a690a6b285b9a4607476a182a0b840a230612064a9a9b7a296a3b4a1b4a0b4b9a476a46194ba74a974b1749174b07490747043
private theorem box13231_1_gram25_checked : box13231_1_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram25_run (by decide +kernel)

def box13231_1_gram23 : Tree 12 := .split 10 0x6052708380435043421054b38473b04390414031 4 7 (-116867727128932) box13231_1_gram24 box13231_1_gram25
private theorem box13231_1_gram23_checked : box13231_1_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram23_run box13231_1_gram23_left_eq box13231_1_gram23_right_eq box13231_1_gram24_checked box13231_1_gram25_checked

private def box13231_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_gram22_right.bind (run row13231Orientation.signs 29 0xb092b052b29092a6b2855043b8408240a2304310421042a6a3b4a0b454b38473b0439043804390414031a2304310a3b4a0b493748473b0434031))).map Grid.toRows)
private def box13231_1_gram26_run0 : Option (Grid 12) := box13231_1_gram26_run0Rows.map Grid.ofRows
private theorem box13231_1_gram26_run0_eq : (box13231_1_gram22_right.bind (run row13231Orientation.signs 29 0xb092b052b29092a6b2855043b8408240a2304310421042a6a3b4a0b454b38473b0439043804390414031a2304310a3b4a0b493748473b0434031)) = box13231_1_gram26_run0 := by decide +kernel

private theorem box13231_1_gram26_run : box13231_1_gram22_right.bind (run row13231Orientation.signs 29 0xb092b052b29092a6b2855043b8408240a2304310421042a6a3b4a0b454b38473b0439043804390414031a2304310a3b4a0b493748473b0434031) = box13231_1_gram26_run0 :=
  box13231_1_gram26_run0_eq

def box13231_1_gram26 : Tree 12 := .close 29 0xb092b052b29092a6b2855043b8408240a2304310421042a6a3b4a0b454b38473b0439043804390414031a2304310a3b4a0b493748473b0434031
private theorem box13231_1_gram26_checked : box13231_1_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box13231_1_gram26_run (by decide +kernel)

def box13231_1_gram22 : Tree 12 := .split 5 0xb041a9b754b7b1a7ba74 3 4 (85872992000666) box13231_1_gram23 box13231_1_gram26
private theorem box13231_1_gram22_checked : box13231_1_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box13231_1_gram22_run box13231_1_gram22_left_eq box13231_1_gram22_right_eq box13231_1_gram23_checked box13231_1_gram26_checked

def box13231_1_gram20 : Tree 12 := .split 1 0x7483 4 7 (-129595451649678) box13231_1_gram21 box13231_1_gram22
private theorem box13231_1_gram20_checked : box13231_1_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_1_gram20_run box13231_1_gram20_left_eq box13231_1_gram20_right_eq box13231_1_gram21_checked box13231_1_gram22_checked

def box13231_1_gram2 : Tree 12 := .split 2 0x64977584 3 4 (62142239410324) box13231_1_gram3 box13231_1_gram20
theorem box13231_1_gram2_checked : box13231_1_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_1_gram2_run box13231_1_gram2_left_eq box13231_1_gram2_right_eq box13231_1_gram3_checked box13231_1_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
