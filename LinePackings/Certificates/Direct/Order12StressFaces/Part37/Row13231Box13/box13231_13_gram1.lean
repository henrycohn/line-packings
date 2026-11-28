module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds

/-! # Gram checks for row 13231 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371))).map Grid.toRows)
private def box13231_13_gram1_run0 : Option (Grid 12) := box13231_13_gram1_run0Rows.map Grid.ofRows
private theorem box13231_13_gram1_run0_eq : (box13231_13_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371)) = box13231_13_gram1_run0 := by decide +kernel

private theorem box13231_13_gram1_run : box13231_13_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371) = box13231_13_gram1_run0 :=
  box13231_13_gram1_run0_eq

private def box13231_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram1_run0 0 0 3 4 (79597130807914) false).map Grid.toRows)
private def box13231_13_gram1_left : Option (Grid 12) := box13231_13_gram1_leftRows.map Grid.ofRows
private theorem box13231_13_gram1_left_eq : splitChild? row13231Orientation.signs box13231_13_gram1_run0 0 0 3 4 (79597130807914) false = box13231_13_gram1_left := by decide +kernel

private def box13231_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram1_run0 0 0 3 4 (79597130807914) true).map Grid.toRows)
private def box13231_13_gram1_right : Option (Grid 12) := box13231_13_gram1_rightRows.map Grid.ofRows
private theorem box13231_13_gram1_right_eq : splitChild? row13231Orientation.signs box13231_13_gram1_run0 0 0 3 4 (79597130807914) true = box13231_13_gram1_right := by decide +kernel

private def box13231_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram1_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_13_gram2_run0 : Option (Grid 12) := box13231_13_gram2_run0Rows.map Grid.ofRows
private theorem box13231_13_gram2_run0_eq : (box13231_13_gram1_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_13_gram2_run0 := by decide +kernel

private theorem box13231_13_gram2_run : box13231_13_gram1_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_13_gram2_run0 :=
  box13231_13_gram2_run0_eq

private def box13231_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram2_run0 0 0 3 4 (53639711455121) false).map Grid.toRows)
private def box13231_13_gram2_left : Option (Grid 12) := box13231_13_gram2_leftRows.map Grid.ofRows
private theorem box13231_13_gram2_left_eq : splitChild? row13231Orientation.signs box13231_13_gram2_run0 0 0 3 4 (53639711455121) false = box13231_13_gram2_left := by decide +kernel

private def box13231_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram2_run0 0 0 3 4 (53639711455121) true).map Grid.toRows)
private def box13231_13_gram2_right : Option (Grid 12) := box13231_13_gram2_rightRows.map Grid.ofRows
private theorem box13231_13_gram2_right_eq : splitChild? row13231Orientation.signs box13231_13_gram2_run0 0 0 3 4 (53639711455121) true = box13231_13_gram2_right := by decide +kernel

private def box13231_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram2_left.bind (run row13231Orientation.signs 5 0xb05454b37483a0414031))).map Grid.toRows)
private def box13231_13_gram3_run0 : Option (Grid 12) := box13231_13_gram3_run0Rows.map Grid.ofRows
private theorem box13231_13_gram3_run0_eq : (box13231_13_gram2_left.bind (run row13231Orientation.signs 5 0xb05454b37483a0414031)) = box13231_13_gram3_run0 := by decide +kernel

private theorem box13231_13_gram3_run : box13231_13_gram2_left.bind (run row13231Orientation.signs 5 0xb05454b37483a0414031) = box13231_13_gram3_run0 :=
  box13231_13_gram3_run0_eq

private def box13231_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram3_run0 0 0 4 7 (-135620716028308) false).map Grid.toRows)
private def box13231_13_gram3_left : Option (Grid 12) := box13231_13_gram3_leftRows.map Grid.ofRows
private theorem box13231_13_gram3_left_eq : splitChild? row13231Orientation.signs box13231_13_gram3_run0 0 0 4 7 (-135620716028308) false = box13231_13_gram3_left := by decide +kernel

private def box13231_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram3_run0 0 0 4 7 (-135620716028308) true).map Grid.toRows)
private def box13231_13_gram3_right : Option (Grid 12) := box13231_13_gram3_rightRows.map Grid.ofRows
private theorem box13231_13_gram3_right_eq : splitChild? row13231Orientation.signs box13231_13_gram3_run0 0 0 4 7 (-135620716028308) true = box13231_13_gram3_right := by decide +kernel

private def box13231_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram3_left.bind (run row13231Orientation.signs 30 0xb38765a4a5b354b3b8435043b387b843b387b843b38754b3b843b387b843b0a861946497a5b4a3b4b8a4a5847584a384a084ba749374917481748473))).map Grid.toRows)
private def box13231_13_gram4_run0 : Option (Grid 12) := box13231_13_gram4_run0Rows.map Grid.ofRows
private theorem box13231_13_gram4_run0_eq : (box13231_13_gram3_left.bind (run row13231Orientation.signs 30 0xb38765a4a5b354b3b8435043b387b843b387b843b38754b3b843b387b843b0a861946497a5b4a3b4b8a4a5847584a384a084ba749374917481748473)) = box13231_13_gram4_run0 := by decide +kernel

private theorem box13231_13_gram4_run : box13231_13_gram3_left.bind (run row13231Orientation.signs 30 0xb38765a4a5b354b3b8435043b387b843b387b843b38754b3b843b387b843b0a861946497a5b4a3b4b8a4a5847584a384a084ba749374917481748473) = box13231_13_gram4_run0 :=
  box13231_13_gram4_run0_eq

private def box13231_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram4_run0 0 0 3 4 (40661001778724) false).map Grid.toRows)
private def box13231_13_gram4_left : Option (Grid 12) := box13231_13_gram4_leftRows.map Grid.ofRows
private theorem box13231_13_gram4_left_eq : splitChild? row13231Orientation.signs box13231_13_gram4_run0 0 0 3 4 (40661001778724) false = box13231_13_gram4_left := by decide +kernel

private def box13231_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram4_run0 0 0 3 4 (40661001778724) true).map Grid.toRows)
private def box13231_13_gram4_right : Option (Grid 12) := box13231_13_gram4_rightRows.map Grid.ofRows
private theorem box13231_13_gram4_right_eq : splitChild? row13231Orientation.signs box13231_13_gram4_run0 0 0 3 4 (40661001778724) true = box13231_13_gram4_right := by decide +kernel

private def box13231_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram4_left.bind (run row13231Orientation.signs 32 0xb960b650652060975087b09670969076b943b0435043605276a1617060b9b38765a453847084a5b354b37183b8438143b04380435043605276a190316170b387a3b4b8a4b6a476a465a4a584a38453847084ba7454b3748371838473b843814380435043605293414031))).map Grid.toRows)
private def box13231_13_gram5_run0 : Option (Grid 12) := box13231_13_gram5_run0Rows.map Grid.ofRows
private theorem box13231_13_gram5_run0_eq : (box13231_13_gram4_left.bind (run row13231Orientation.signs 32 0xb960b650652060975087b09670969076b943b0435043605276a1617060b9b38765a453847084a5b354b37183b8438143b04380435043605276a190316170b387a3b4b8a4b6a476a465a4a584a38453847084ba7454b3748371838473b843814380435043605293414031)) = box13231_13_gram5_run0 := by decide +kernel

private def box13231_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram5_run0.bind (run row13231Orientation.signs 21 0xb960b650652060975087b09670969076b943b0435043605276a1617060b9b38765a453847084a5b354b3))).map Grid.toRows)
private def box13231_13_gram5_run32 : Option (Grid 12) := box13231_13_gram5_run32Rows.map Grid.ofRows
private theorem box13231_13_gram5_run32_eq : (box13231_13_gram5_run0.bind (run row13231Orientation.signs 21 0xb960b650652060975087b09670969076b943b0435043605276a1617060b9b38765a453847084a5b354b3)) = box13231_13_gram5_run32 := by decide +kernel

private theorem box13231_13_gram5_run : box13231_13_gram4_left.bind (run row13231Orientation.signs 53 0xb960b650652060975087b09670969076b943b0435043605276a1617060b9b38765a453847084a5b354b37183b8438143b04380435043605276a190316170b387a3b4b8a4b6a476a465a4a584a38453847084ba7454b3748371838473b843814380435043605293414031) = box13231_13_gram5_run32 :=
  run_from_eq row13231Orientation.signs 32 21 0xb960b650652060975087b09670969076b943b0435043605276a1617060b9b38765a453847084a5b354b37183b8438143b04380435043605276a190316170b387a3b4b8a4b6a476a465a4a584a38453847084ba7454b3748371838473b843814380435043605293414031 box13231_13_gram5_run0_eq (box13231_13_gram5_run32_eq)

def box13231_13_gram5 : Tree 12 := .close 53 0xb960b650652060975087b09670969076b943b0435043605276a1617060b9b38765a453847084a5b354b37183b8438143b04380435043605276a190316170b387a3b4b8a4b6a476a465a4a584a38453847084ba7454b3748371838473b843814380435043605293414031
private theorem box13231_13_gram5_checked : box13231_13_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram5_run (by decide +kernel)

private def box13231_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram4_right.bind (run row13231Orientation.signs 29 0x4096907660947043605276a165a190316170514051a8a8b7a5b775b476a49384a18470845084ba7454b3748371838473b8438143804360524031))).map Grid.toRows)
private def box13231_13_gram6_run0 : Option (Grid 12) := box13231_13_gram6_run0Rows.map Grid.ofRows
private theorem box13231_13_gram6_run0_eq : (box13231_13_gram4_right.bind (run row13231Orientation.signs 29 0x4096907660947043605276a165a190316170514051a8a8b7a5b775b476a49384a18470845084ba7454b3748371838473b8438143804360524031)) = box13231_13_gram6_run0 := by decide +kernel

private theorem box13231_13_gram6_run : box13231_13_gram4_right.bind (run row13231Orientation.signs 29 0x4096907660947043605276a165a190316170514051a8a8b7a5b775b476a49384a18470845084ba7454b3748371838473b8438143804360524031) = box13231_13_gram6_run0 :=
  box13231_13_gram6_run0_eq

def box13231_13_gram6 : Tree 12 := .close 29 0x4096907660947043605276a165a190316170514051a8a8b7a5b775b476a49384a18470845084ba7454b3748371838473b8438143804360524031
private theorem box13231_13_gram6_checked : box13231_13_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram6_run (by decide +kernel)

def box13231_13_gram4 : Tree 12 := .split 30 0xb38765a4a5b354b3b8435043b387b843b387b843b38754b3b843b387b843b0a861946497a5b4a3b4b8a4a5847584a384a084ba749374917481748473 3 4 (40661001778724) box13231_13_gram5 box13231_13_gram6
private theorem box13231_13_gram4_checked : box13231_13_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram4_run box13231_13_gram4_left_eq box13231_13_gram4_right_eq box13231_13_gram5_checked box13231_13_gram6_checked

private def box13231_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174))).map Grid.toRows)
private def box13231_13_gram7_run0 : Option (Grid 12) := box13231_13_gram7_run0Rows.map Grid.ofRows
private theorem box13231_13_gram7_run0_eq : (box13231_13_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174)) = box13231_13_gram7_run0 := by decide +kernel

private theorem box13231_13_gram7_run : box13231_13_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174) = box13231_13_gram7_run0 :=
  box13231_13_gram7_run0_eq

private def box13231_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram7_run0 0 0 3 4 (40661001778724) false).map Grid.toRows)
private def box13231_13_gram7_left : Option (Grid 12) := box13231_13_gram7_leftRows.map Grid.ofRows
private theorem box13231_13_gram7_left_eq : splitChild? row13231Orientation.signs box13231_13_gram7_run0 0 0 3 4 (40661001778724) false = box13231_13_gram7_left := by decide +kernel

private def box13231_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram7_run0 0 0 3 4 (40661001778724) true).map Grid.toRows)
private def box13231_13_gram7_right : Option (Grid 12) := box13231_13_gram7_rightRows.map Grid.ofRows
private theorem box13231_13_gram7_right_eq : splitChild? row13231Orientation.signs box13231_13_gram7_run0 0 0 3 4 (40661001778724) true = box13231_13_gram7_right := by decide +kernel

private def box13231_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram7_left.bind (run row13231Orientation.signs 20 0x704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a374b05484737543504390414031))).map Grid.toRows)
private def box13231_13_gram8_run0 : Option (Grid 12) := box13231_13_gram8_run0Rows.map Grid.ofRows
private theorem box13231_13_gram8_run0_eq : (box13231_13_gram7_left.bind (run row13231Orientation.signs 20 0x704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a374b05484737543504390414031)) = box13231_13_gram8_run0 := by decide +kernel

private theorem box13231_13_gram8_run : box13231_13_gram7_left.bind (run row13231Orientation.signs 20 0x704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a374b05484737543504390414031) = box13231_13_gram8_run0 :=
  box13231_13_gram8_run0_eq

private def box13231_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram8_run0 0 0 4 7 (-125421721177328) false).map Grid.toRows)
private def box13231_13_gram8_left : Option (Grid 12) := box13231_13_gram8_leftRows.map Grid.ofRows
private theorem box13231_13_gram8_left_eq : splitChild? row13231Orientation.signs box13231_13_gram8_run0 0 0 4 7 (-125421721177328) false = box13231_13_gram8_left := by decide +kernel

private def box13231_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram8_run0 0 0 4 7 (-125421721177328) true).map Grid.toRows)
private def box13231_13_gram8_right : Option (Grid 12) := box13231_13_gram8_rightRows.map Grid.ofRows
private theorem box13231_13_gram8_right_eq : splitChild? row13231Orientation.signs box13231_13_gram8_run0 0 0 4 7 (-125421721177328) true = box13231_13_gram8_right := by decide +kernel

private def box13231_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram8_left.bind (run row13231Orientation.signs 32 0xb960b65065206097b0967096907650435062605276a1907160716170b6a465a46194538454b3718381435043605276a165a161705120a5b7b3a7649775b45384ba74a374917454b384737543514370436052))).map Grid.toRows)
private def box13231_13_gram9_run0 : Option (Grid 12) := box13231_13_gram9_run0Rows.map Grid.ofRows
private theorem box13231_13_gram9_run0_eq : (box13231_13_gram8_left.bind (run row13231Orientation.signs 32 0xb960b65065206097b0967096907650435062605276a1907160716170b6a465a46194538454b3718381435043605276a165a161705120a5b7b3a7649775b45384ba74a374917454b384737543514370436052)) = box13231_13_gram9_run0 := by decide +kernel

private def box13231_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram9_run0.bind (run row13231Orientation.signs 9 0xb960b65065206097b0967096907650435062))).map Grid.toRows)
private def box13231_13_gram9_run32 : Option (Grid 12) := box13231_13_gram9_run32Rows.map Grid.ofRows
private theorem box13231_13_gram9_run32_eq : (box13231_13_gram9_run0.bind (run row13231Orientation.signs 9 0xb960b65065206097b0967096907650435062)) = box13231_13_gram9_run32 := by decide +kernel

private theorem box13231_13_gram9_run : box13231_13_gram8_left.bind (run row13231Orientation.signs 41 0xb960b65065206097b0967096907650435062605276a1907160716170b6a465a46194538454b3718381435043605276a165a161705120a5b7b3a7649775b45384ba74a374917454b384737543514370436052) = box13231_13_gram9_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0xb960b65065206097b0967096907650435062605276a1907160716170b6a465a46194538454b3718381435043605276a165a161705120a5b7b3a7649775b45384ba74a374917454b384737543514370436052 box13231_13_gram9_run0_eq (box13231_13_gram9_run32_eq)

def box13231_13_gram9 : Tree 12 := .close 41 0xb960b65065206097b0967096907650435062605276a1907160716170b6a465a46194538454b3718381435043605276a165a161705120a5b7b3a7649775b45384ba74a374917454b384737543514370436052
private theorem box13231_13_gram9_checked : box13231_13_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram9_run (by decide +kernel)

private def box13231_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram8_right.bind (run row13231Orientation.signs 32 0x107676a4619460947183814370436052907176908490649097809170617060974096907665a454b35043605276a164706170a5b7b3a790a675b4a3b4a1b4a0b465a454b3b143605276a190716170a9b7a5b7b3a775b465a4a584ba74a37454b3847375437043605276a16170))).map Grid.toRows)
private def box13231_13_gram10_run0 : Option (Grid 12) := box13231_13_gram10_run0Rows.map Grid.ofRows
private theorem box13231_13_gram10_run0_eq : (box13231_13_gram8_right.bind (run row13231Orientation.signs 32 0x107676a4619460947183814370436052907176908490649097809170617060974096907665a454b35043605276a164706170a5b7b3a790a675b4a3b4a1b4a0b465a454b3b143605276a190716170a9b7a5b7b3a775b465a4a584ba74a37454b3847375437043605276a16170)) = box13231_13_gram10_run0 := by decide +kernel

private def box13231_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram10_run0.bind (run row13231Orientation.signs 22 0x107676a4619460947183814370436052907176908490649097809170617060974096907665a454b350436052))).map Grid.toRows)
private def box13231_13_gram10_run32 : Option (Grid 12) := box13231_13_gram10_run32Rows.map Grid.ofRows
private theorem box13231_13_gram10_run32_eq : (box13231_13_gram10_run0.bind (run row13231Orientation.signs 22 0x107676a4619460947183814370436052907176908490649097809170617060974096907665a454b350436052)) = box13231_13_gram10_run32 := by decide +kernel

private theorem box13231_13_gram10_run : box13231_13_gram8_right.bind (run row13231Orientation.signs 54 0x107676a4619460947183814370436052907176908490649097809170617060974096907665a454b35043605276a164706170a5b7b3a790a675b4a3b4a1b4a0b465a454b3b143605276a190716170a9b7a5b7b3a775b465a4a584ba74a37454b3847375437043605276a16170) = box13231_13_gram10_run32 :=
  run_from_eq row13231Orientation.signs 32 22 0x107676a4619460947183814370436052907176908490649097809170617060974096907665a454b35043605276a164706170a5b7b3a790a675b4a3b4a1b4a0b465a454b3b143605276a190716170a9b7a5b7b3a775b465a4a584ba74a37454b3847375437043605276a16170 box13231_13_gram10_run0_eq (box13231_13_gram10_run32_eq)

def box13231_13_gram10 : Tree 12 := .close 54 0x107676a4619460947183814370436052907176908490649097809170617060974096907665a454b35043605276a164706170a5b7b3a790a675b4a3b4a1b4a0b465a454b3b143605276a190716170a9b7a5b7b3a775b465a4a584ba74a37454b3847375437043605276a16170
private theorem box13231_13_gram10_checked : box13231_13_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram10_run (by decide +kernel)

def box13231_13_gram8 : Tree 12 := .split 20 0x704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a374b05484737543504390414031 4 7 (-125421721177328) box13231_13_gram9 box13231_13_gram10
private theorem box13231_13_gram8_checked : box13231_13_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram8_run box13231_13_gram8_left_eq box13231_13_gram8_right_eq box13231_13_gram9_checked box13231_13_gram10_checked

private def box13231_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram7_right.bind (run row13231Orientation.signs 10 0x6052b1a771837083814380435043847390414031))).map Grid.toRows)
private def box13231_13_gram11_run0 : Option (Grid 12) := box13231_13_gram11_run0Rows.map Grid.ofRows
private theorem box13231_13_gram11_run0_eq : (box13231_13_gram7_right.bind (run row13231Orientation.signs 10 0x6052b1a771837083814380435043847390414031)) = box13231_13_gram11_run0 := by decide +kernel

private theorem box13231_13_gram11_run : box13231_13_gram7_right.bind (run row13231Orientation.signs 10 0x6052b1a771837083814380435043847390414031) = box13231_13_gram11_run0 :=
  box13231_13_gram11_run0_eq

private def box13231_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram11_run0 0 0 4 7 (-125421721177328) false).map Grid.toRows)
private def box13231_13_gram11_left : Option (Grid 12) := box13231_13_gram11_leftRows.map Grid.ofRows
private theorem box13231_13_gram11_left_eq : splitChild? row13231Orientation.signs box13231_13_gram11_run0 0 0 4 7 (-125421721177328) false = box13231_13_gram11_left := by decide +kernel

private def box13231_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram11_run0 0 0 4 7 (-125421721177328) true).map Grid.toRows)
private def box13231_13_gram11_right : Option (Grid 12) := box13231_13_gram11_rightRows.map Grid.ofRows
private theorem box13231_13_gram11_right_eq : splitChild? row13231Orientation.signs box13231_13_gram11_run0 0 0 4 7 (-125421721177328) true = box13231_13_gram11_right := by decide +kernel

private def box13231_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram11_left.bind (run row13231Orientation.signs 28 0x40969076605276a190716071a1b476a465a461945084b174a5b354b3718381438043a5b7b3a7b1a76497a3b4a584ba74a374917484737043))).map Grid.toRows)
private def box13231_13_gram12_run0 : Option (Grid 12) := box13231_13_gram12_run0Rows.map Grid.ofRows
private theorem box13231_13_gram12_run0_eq : (box13231_13_gram11_left.bind (run row13231Orientation.signs 28 0x40969076605276a190716071a1b476a465a461945084b174a5b354b3718381438043a5b7b3a7b1a76497a3b4a584ba74a374917484737043)) = box13231_13_gram12_run0 := by decide +kernel

private theorem box13231_13_gram12_run : box13231_13_gram11_left.bind (run row13231Orientation.signs 28 0x40969076605276a190716071a1b476a465a461945084b174a5b354b3718381438043a5b7b3a7b1a76497a3b4a584ba74a374917484737043) = box13231_13_gram12_run0 :=
  box13231_13_gram12_run0_eq

def box13231_13_gram12 : Tree 12 := .close 28 0x40969076605276a190716071a1b476a465a461945084b174a5b354b3718381438043a5b7b3a7b1a76497a3b4a584ba74a374917484737043
private theorem box13231_13_gram12_checked : box13231_13_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram12_run (by decide +kernel)

private def box13231_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram11_right.bind (run row13231Orientation.signs 27 0x40969076605276a19071607161706197a1b465a4a5b354b3b14376a16170a5b7b3a7a3b4a1b476a4ba74b374a374b174754371437043))).map Grid.toRows)
private def box13231_13_gram13_run0 : Option (Grid 12) := box13231_13_gram13_run0Rows.map Grid.ofRows
private theorem box13231_13_gram13_run0_eq : (box13231_13_gram11_right.bind (run row13231Orientation.signs 27 0x40969076605276a19071607161706197a1b465a4a5b354b3b14376a16170a5b7b3a7a3b4a1b476a4ba74b374a374b174754371437043)) = box13231_13_gram13_run0 := by decide +kernel

private theorem box13231_13_gram13_run : box13231_13_gram11_right.bind (run row13231Orientation.signs 27 0x40969076605276a19071607161706197a1b465a4a5b354b3b14376a16170a5b7b3a7a3b4a1b476a4ba74b374a374b174754371437043) = box13231_13_gram13_run0 :=
  box13231_13_gram13_run0_eq

def box13231_13_gram13 : Tree 12 := .close 27 0x40969076605276a19071607161706197a1b465a4a5b354b3b14376a16170a5b7b3a7a3b4a1b476a4ba74b374a374b174754371437043
private theorem box13231_13_gram13_checked : box13231_13_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram13_run (by decide +kernel)

def box13231_13_gram11 : Tree 12 := .split 10 0x6052b1a771837083814380435043847390414031 4 7 (-125421721177328) box13231_13_gram12 box13231_13_gram13
private theorem box13231_13_gram11_checked : box13231_13_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram11_run box13231_13_gram11_left_eq box13231_13_gram11_right_eq box13231_13_gram12_checked box13231_13_gram13_checked

def box13231_13_gram7 : Tree 12 := .split 5 0xa3b476a46194ba749174 3 4 (40661001778724) box13231_13_gram8 box13231_13_gram11
private theorem box13231_13_gram7_checked : box13231_13_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram7_run box13231_13_gram7_left_eq box13231_13_gram7_right_eq box13231_13_gram8_checked box13231_13_gram11_checked

def box13231_13_gram3 : Tree 12 := .split 5 0xb05454b37483a0414031 4 7 (-135620716028308) box13231_13_gram4 box13231_13_gram7
private theorem box13231_13_gram3_checked : box13231_13_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram3_run box13231_13_gram3_left_eq box13231_13_gram3_right_eq box13231_13_gram4_checked box13231_13_gram7_checked

private def box13231_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram2_right.bind (run row13231Orientation.signs 9 0x708380439374b05454b37483847350434031))).map Grid.toRows)
private def box13231_13_gram14_run0 : Option (Grid 12) := box13231_13_gram14_run0Rows.map Grid.ofRows
private theorem box13231_13_gram14_run0_eq : (box13231_13_gram2_right.bind (run row13231Orientation.signs 9 0x708380439374b05454b37483847350434031)) = box13231_13_gram14_run0 := by decide +kernel

private theorem box13231_13_gram14_run : box13231_13_gram2_right.bind (run row13231Orientation.signs 9 0x708380439374b05454b37483847350434031) = box13231_13_gram14_run0 :=
  box13231_13_gram14_run0_eq

private def box13231_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram14_run0 0 0 4 7 (-128989633031131) false).map Grid.toRows)
private def box13231_13_gram14_left : Option (Grid 12) := box13231_13_gram14_leftRows.map Grid.ofRows
private theorem box13231_13_gram14_left_eq : splitChild? row13231Orientation.signs box13231_13_gram14_run0 0 0 4 7 (-128989633031131) false = box13231_13_gram14_left := by decide +kernel

private def box13231_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram14_run0 0 0 4 7 (-128989633031131) true).map Grid.toRows)
private def box13231_13_gram14_right : Option (Grid 12) := box13231_13_gram14_rightRows.map Grid.ofRows
private theorem box13231_13_gram14_right_eq : splitChild? row13231Orientation.signs box13231_13_gram14_run0 0 0 4 7 (-128989633031131) true = box13231_13_gram14_right := by decide +kernel

private def box13231_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram14_left.bind (run row13231Orientation.signs 32 0x4087709690766094605276a165a19071403164806170864051a8a8b786b790b690a6a1b4a0b470845084a5b354b3b8a38473b1435143b04380437043605276a165a1a97151a8a9b7a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a584a18451845084ba74a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a3845084ba74917481748473))).map Grid.toRows)
private def box13231_13_gram15_run0 : Option (Grid 12) := box13231_13_gram15_run0Rows.map Grid.ofRows
private theorem box13231_13_gram15_run0_eq : (box13231_13_gram14_left.bind (run row13231Orientation.signs 32 0x4087709690766094605276a165a19071403164806170864051a8a8b786b790b690a6a1b4a0b470845084a5b354b3b8a38473b1435143b04380437043605276a165a1a97151a8a9b7a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a584a18451845084ba74a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a3845084ba74917481748473)) = box13231_13_gram15_run0 := by decide +kernel

private def box13231_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram15_run0.bind (run row13231Orientation.signs 32 0x4087709690766094605276a165a19071403164806170864051a8a8b786b790b690a6a1b4a0b470845084a5b354b3b8a38473b1435143b04380437043605276a165a1a97151a8a9b7a8b7a3b7b387))).map Grid.toRows)
private def box13231_13_gram15_run32 : Option (Grid 12) := box13231_13_gram15_run32Rows.map Grid.ofRows
private theorem box13231_13_gram15_run32_eq : (box13231_13_gram15_run0.bind (run row13231Orientation.signs 32 0x4087709690766094605276a165a19071403164806170864051a8a8b786b790b690a6a1b4a0b470845084a5b354b3b8a38473b1435143b04380437043605276a165a1a97151a8a9b7a8b7a3b7b387)) = box13231_13_gram15_run32 := by decide +kernel

private def box13231_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram15_run32.bind (run row13231Orientation.signs 7 0x4087709690766094605276a165a1))).map Grid.toRows)
private def box13231_13_gram15_run64 : Option (Grid 12) := box13231_13_gram15_run64Rows.map Grid.ofRows
private theorem box13231_13_gram15_run64_eq : (box13231_13_gram15_run32.bind (run row13231Orientation.signs 7 0x4087709690766094605276a165a1)) = box13231_13_gram15_run64 := by decide +kernel

private theorem box13231_13_gram15_run : box13231_13_gram14_left.bind (run row13231Orientation.signs 71 0x4087709690766094605276a165a19071403164806170864051a8a8b786b790b690a6a1b4a0b470845084a5b354b3b8a38473b1435143b04380437043605276a165a1a97151a8a9b7a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a584a18451845084ba74a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a3845084ba74917481748473) = box13231_13_gram15_run64 :=
  run_from_eq row13231Orientation.signs 32 39 0x4087709690766094605276a165a19071403164806170864051a8a8b786b790b690a6a1b4a0b470845084a5b354b3b8a38473b1435143b04380437043605276a165a1a97151a8a9b7a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a584a18451845084ba74a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a3845084ba74917481748473 box13231_13_gram15_run0_eq (run_from_eq row13231Orientation.signs 32 7 0x4087709690766094605276a165a19071403164806170864051a8a8b786b790b690a6a1b4a0b470845084a5b354b3b8a38473b1435143b04380437043605276a165a1a97151a8a9b7a8b7a3b7b387 box13231_13_gram15_run32_eq (box13231_13_gram15_run64_eq))

def box13231_13_gram15 : Tree 12 := .close 71 0x4087709690766094605276a165a19071403164806170864051a8a8b786b790b690a6a1b4a0b470845084a5b354b3b8a38473b1435143b04380437043605276a165a1a97151a8a9b7a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a584a18451845084ba74a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a3845084ba74917481748473
private theorem box13231_13_gram15_checked : box13231_13_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram15_run (by decide +kernel)

private def box13231_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram14_right.bind (run row13231Orientation.signs 6 0xa5b7b6a476a46194ba749174))).map Grid.toRows)
private def box13231_13_gram16_run0 : Option (Grid 12) := box13231_13_gram16_run0Rows.map Grid.ofRows
private theorem box13231_13_gram16_run0_eq : (box13231_13_gram14_right.bind (run row13231Orientation.signs 6 0xa5b7b6a476a46194ba749174)) = box13231_13_gram16_run0 := by decide +kernel

private theorem box13231_13_gram16_run : box13231_13_gram14_right.bind (run row13231Orientation.signs 6 0xa5b7b6a476a46194ba749174) = box13231_13_gram16_run0 :=
  box13231_13_gram16_run0_eq

private def box13231_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram16_run0 0 0 3 4 (66618421131517) false).map Grid.toRows)
private def box13231_13_gram16_left : Option (Grid 12) := box13231_13_gram16_leftRows.map Grid.ofRows
private theorem box13231_13_gram16_left_eq : splitChild? row13231Orientation.signs box13231_13_gram16_run0 0 0 3 4 (66618421131517) false = box13231_13_gram16_left := by decide +kernel

private def box13231_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram16_run0 0 0 3 4 (66618421131517) true).map Grid.toRows)
private def box13231_13_gram16_right : Option (Grid 12) := box13231_13_gram16_rightRows.map Grid.ofRows
private theorem box13231_13_gram16_right_eq : splitChild? row13231Orientation.signs box13231_13_gram16_run0 0 0 3 4 (66618421131517) true = box13231_13_gram16_right := by decide +kernel

private def box13231_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram16_left.bind (run row13231Orientation.signs 32 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a163a0617086b763a7b387a3b4a1b4b8a46074a5b365b354b3b1435043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031))).map Grid.toRows)
private def box13231_13_gram17_run0 : Option (Grid 12) := box13231_13_gram17_run0Rows.map Grid.ofRows
private theorem box13231_13_gram17_run0_eq : (box13231_13_gram16_left.bind (run row13231Orientation.signs 32 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a163a0617086b763a7b387a3b4a1b4b8a46074a5b365b354b3b1435043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031)) = box13231_13_gram17_run0 := by decide +kernel

private def box13231_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram17_run0.bind (run row13231Orientation.signs 32 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a163a0617086b763a7b387a3b4a1b4b8a46074a5b365b354b3b1435043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4607465b354b3b143b04350436052))).map Grid.toRows)
private def box13231_13_gram17_run32 : Option (Grid 12) := box13231_13_gram17_run32Rows.map Grid.ofRows
private theorem box13231_13_gram17_run32_eq : (box13231_13_gram17_run0.bind (run row13231Orientation.signs 32 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a163a0617086b763a7b387a3b4a1b4b8a46074a5b365b354b3b1435043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4607465b354b3b143b04350436052)) = box13231_13_gram17_run32 := by decide +kernel

private def box13231_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram17_run32.bind (run row13231Orientation.signs 32 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a1))).map Grid.toRows)
private def box13231_13_gram17_run64 : Option (Grid 12) := box13231_13_gram17_run64Rows.map Grid.ofRows
private theorem box13231_13_gram17_run64_eq : (box13231_13_gram17_run32.bind (run row13231Orientation.signs 32 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a1)) = box13231_13_gram17_run64 := by decide +kernel

private def box13231_13_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram17_run64.bind (run row13231Orientation.signs 32 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b14381439043804350626052))).map Grid.toRows)
private def box13231_13_gram17_run96 : Option (Grid 12) := box13231_13_gram17_run96Rows.map Grid.ofRows
private theorem box13231_13_gram17_run96_eq : (box13231_13_gram17_run64.bind (run row13231Orientation.signs 32 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b14381439043804350626052)) = box13231_13_gram17_run96 := by decide +kernel

private def box13231_13_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram17_run96.bind (run row13231Orientation.signs 4 0x805454b3506265a1))).map Grid.toRows)
private def box13231_13_gram17_run128 : Option (Grid 12) := box13231_13_gram17_run128Rows.map Grid.ofRows
private theorem box13231_13_gram17_run128_eq : (box13231_13_gram17_run96.bind (run row13231Orientation.signs 4 0x805454b3506265a1)) = box13231_13_gram17_run128 := by decide +kernel

private theorem box13231_13_gram17_run : box13231_13_gram16_left.bind (run row13231Orientation.signs 132 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a163a0617086b763a7b387a3b4a1b4b8a46074a5b365b354b3b1435043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031) = box13231_13_gram17_run128 :=
  run_from_eq row13231Orientation.signs 32 100 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a163a0617086b763a7b387a3b4a1b4b8a46074a5b365b354b3b1435043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031 box13231_13_gram17_run0_eq (run_from_eq row13231Orientation.signs 32 68 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a163a0617086b763a7b387a3b4a1b4b8a46074a5b365b354b3b1435043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4607465b354b3b143b04350436052 box13231_13_gram17_run32_eq (run_from_eq row13231Orientation.signs 32 36 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a1 box13231_13_gram17_run64_eq (run_from_eq row13231Orientation.signs 32 4 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b14381439043804350626052 box13231_13_gram17_run96_eq (box13231_13_gram17_run128_eq))))

def box13231_13_gram17 : Tree 12 := .close 132 0x805454b3506265a16071a561706160318490618086406340652051a86398a8b786b76197b38791769076a1b4b8a4b6a4938453845084a5b37183b843b1438143904380435062605286a176a165a1607163a084906480617093406197b3879076605286a176a165a160716170b84061975143b043605276a160716170619765b354b35043605276a163a0617086b763a7b387a3b4a1b4b8a46074a5b365b354b3b1435043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031
private theorem box13231_13_gram17_checked : box13231_13_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram17_run (by decide +kernel)

private def box13231_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram16_right.bind (run row13231Orientation.signs 32 0xb960b650b9406520b08790b670969076b8a4b6a460947084508465b3b043605276a163b08490648061806170b940864090b6508465b354b3605263a086b763a7b387a3b4a1b4b8a4a384508465b354b3b143b043605263b9a8b7b1a7b387609465b3718381439043b84063b963a7a0b4b8a4a38493849374b07470838473b04380437043504390414031))).map Grid.toRows)
private def box13231_13_gram18_run0 : Option (Grid 12) := box13231_13_gram18_run0Rows.map Grid.ofRows
private theorem box13231_13_gram18_run0_eq : (box13231_13_gram16_right.bind (run row13231Orientation.signs 32 0xb960b650b9406520b08790b670969076b8a4b6a460947084508465b3b043605276a163b08490648061806170b940864090b6508465b354b3605263a086b763a7b387a3b4a1b4b8a4a384508465b354b3b143b043605263b9a8b7b1a7b387609465b3718381439043b84063b963a7a0b4b8a4a38493849374b07470838473b04380437043504390414031)) = box13231_13_gram18_run0 := by decide +kernel

private def box13231_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram18_run0.bind (run row13231Orientation.signs 32 0xb960b650b9406520b08790b670969076b8a4b6a460947084508465b3b043605276a163b08490648061806170b940864090b6508465b354b3605263a086b763a7b387a3b4a1b4b8a4a384))).map Grid.toRows)
private def box13231_13_gram18_run32 : Option (Grid 12) := box13231_13_gram18_run32Rows.map Grid.ofRows
private theorem box13231_13_gram18_run32_eq : (box13231_13_gram18_run0.bind (run row13231Orientation.signs 32 0xb960b650b9406520b08790b670969076b8a4b6a460947084508465b3b043605276a163b08490648061806170b940864090b6508465b354b3605263a086b763a7b387a3b4a1b4b8a4a384)) = box13231_13_gram18_run32 := by decide +kernel

private def box13231_13_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram18_run32.bind (run row13231Orientation.signs 5 0xb960b650b9406520b087))).map Grid.toRows)
private def box13231_13_gram18_run64 : Option (Grid 12) := box13231_13_gram18_run64Rows.map Grid.ofRows
private theorem box13231_13_gram18_run64_eq : (box13231_13_gram18_run32.bind (run row13231Orientation.signs 5 0xb960b650b9406520b087)) = box13231_13_gram18_run64 := by decide +kernel

private theorem box13231_13_gram18_run : box13231_13_gram16_right.bind (run row13231Orientation.signs 69 0xb960b650b9406520b08790b670969076b8a4b6a460947084508465b3b043605276a163b08490648061806170b940864090b6508465b354b3605263a086b763a7b387a3b4a1b4b8a4a384508465b354b3b143b043605263b9a8b7b1a7b387609465b3718381439043b84063b963a7a0b4b8a4a38493849374b07470838473b04380437043504390414031) = box13231_13_gram18_run64 :=
  run_from_eq row13231Orientation.signs 32 37 0xb960b650b9406520b08790b670969076b8a4b6a460947084508465b3b043605276a163b08490648061806170b940864090b6508465b354b3605263a086b763a7b387a3b4a1b4b8a4a384508465b354b3b143b043605263b9a8b7b1a7b387609465b3718381439043b84063b963a7a0b4b8a4a38493849374b07470838473b04380437043504390414031 box13231_13_gram18_run0_eq (run_from_eq row13231Orientation.signs 32 5 0xb960b650b9406520b08790b670969076b8a4b6a460947084508465b3b043605276a163b08490648061806170b940864090b6508465b354b3605263a086b763a7b387a3b4a1b4b8a4a384 box13231_13_gram18_run32_eq (box13231_13_gram18_run64_eq))

def box13231_13_gram18 : Tree 12 := .close 69 0xb960b650b9406520b08790b670969076b8a4b6a460947084508465b3b043605276a163b08490648061806170b940864090b6508465b354b3605263a086b763a7b387a3b4a1b4b8a4a384508465b354b3b143b043605263b9a8b7b1a7b387609465b3718381439043b84063b963a7a0b4b8a4a38493849374b07470838473b04380437043504390414031
private theorem box13231_13_gram18_checked : box13231_13_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram18_run (by decide +kernel)

def box13231_13_gram16 : Tree 12 := .split 6 0xa5b7b6a476a46194ba749174 3 4 (66618421131517) box13231_13_gram17 box13231_13_gram18
private theorem box13231_13_gram16_checked : box13231_13_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram16_run box13231_13_gram16_left_eq box13231_13_gram16_right_eq box13231_13_gram17_checked box13231_13_gram18_checked

def box13231_13_gram14 : Tree 12 := .split 9 0x708380439374b05454b37483847350434031 4 7 (-128989633031131) box13231_13_gram15 box13231_13_gram16
private theorem box13231_13_gram14_checked : box13231_13_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram14_run box13231_13_gram14_left_eq box13231_13_gram14_right_eq box13231_13_gram15_checked box13231_13_gram16_checked

def box13231_13_gram2 : Tree 12 := .split 1 0x54b3 3 4 (53639711455121) box13231_13_gram3 box13231_13_gram14
private theorem box13231_13_gram2_checked : box13231_13_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram2_run box13231_13_gram2_left_eq box13231_13_gram2_right_eq box13231_13_gram3_checked box13231_13_gram14_checked

private def box13231_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram1_right.bind (run row13231Orientation.signs 32 0x312032b92197b38792a6b9a4b8a4938491847184ba74a2b3a98374838473b253814372a032a0a230723053a8a8b7a3b7b3874387a0b4b8a4a5847084ba74b874a374b074a5b3748384738043704340314387b8a374838473b0a74387a5b4a3b4a0847084ba749374748384737043a0414031))).map Grid.toRows)
private def box13231_13_gram19_run0 : Option (Grid 12) := box13231_13_gram19_run0Rows.map Grid.ofRows
private theorem box13231_13_gram19_run0_eq : (box13231_13_gram1_right.bind (run row13231Orientation.signs 32 0x312032b92197b38792a6b9a4b8a4938491847184ba74a2b3a98374838473b253814372a032a0a230723053a8a8b7a3b7b3874387a0b4b8a4a5847084ba74b874a374b074a5b3748384738043704340314387b8a374838473b0a74387a5b4a3b4a0847084ba749374748384737043a0414031)) = box13231_13_gram19_run0 := by decide +kernel

private def box13231_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram19_run0.bind (run row13231Orientation.signs 25 0x312032b92197b38792a6b9a4b8a4938491847184ba74a2b3a98374838473b253814372a032a0a230723053a8a8b7a3b7b387))).map Grid.toRows)
private def box13231_13_gram19_run32 : Option (Grid 12) := box13231_13_gram19_run32Rows.map Grid.ofRows
private theorem box13231_13_gram19_run32_eq : (box13231_13_gram19_run0.bind (run row13231Orientation.signs 25 0x312032b92197b38792a6b9a4b8a4938491847184ba74a2b3a98374838473b253814372a032a0a230723053a8a8b7a3b7b387)) = box13231_13_gram19_run32 := by decide +kernel

private theorem box13231_13_gram19_run : box13231_13_gram1_right.bind (run row13231Orientation.signs 57 0x312032b92197b38792a6b9a4b8a4938491847184ba74a2b3a98374838473b253814372a032a0a230723053a8a8b7a3b7b3874387a0b4b8a4a5847084ba74b874a374b074a5b3748384738043704340314387b8a374838473b0a74387a5b4a3b4a0847084ba749374748384737043a0414031) = box13231_13_gram19_run32 :=
  run_from_eq row13231Orientation.signs 32 25 0x312032b92197b38792a6b9a4b8a4938491847184ba74a2b3a98374838473b253814372a032a0a230723053a8a8b7a3b7b3874387a0b4b8a4a5847084ba74b874a374b074a5b3748384738043704340314387b8a374838473b0a74387a5b4a3b4a0847084ba749374748384737043a0414031 box13231_13_gram19_run0_eq (box13231_13_gram19_run32_eq)

def box13231_13_gram19 : Tree 12 := .close 57 0x312032b92197b38792a6b9a4b8a4938491847184ba74a2b3a98374838473b253814372a032a0a230723053a8a8b7a3b7b3874387a0b4b8a4a5847084ba74b874a374b074a5b3748384738043704340314387b8a374838473b0a74387a5b4a3b4a0847084ba749374748384737043a0414031
private theorem box13231_13_gram19_checked : box13231_13_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram19_run (by decide +kernel)

def box13231_13_gram1 : Tree 12 := .split 4 0x54b7649775844371 3 4 (79597130807914) box13231_13_gram2 box13231_13_gram19
theorem box13231_13_gram1_checked : box13231_13_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram1_run box13231_13_gram1_left_eq box13231_13_gram1_right_eq box13231_13_gram2_checked box13231_13_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
