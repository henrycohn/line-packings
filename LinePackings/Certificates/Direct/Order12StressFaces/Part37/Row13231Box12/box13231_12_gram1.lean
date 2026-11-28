module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box12.Bounds

/-! # Gram checks for row 13231 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371))).map Grid.toRows)
private def box13231_12_gram1_run0 : Option (Grid 12) := box13231_12_gram1_run0Rows.map Grid.ofRows
private theorem box13231_12_gram1_run0_eq : (box13231_12_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371)) = box13231_12_gram1_run0 := by decide +kernel

private theorem box13231_12_gram1_run : box13231_12_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371) = box13231_12_gram1_run0 :=
  box13231_12_gram1_run0_eq

private def box13231_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram1_run0 0 0 3 4 (79057458355379) false).map Grid.toRows)
private def box13231_12_gram1_left : Option (Grid 12) := box13231_12_gram1_leftRows.map Grid.ofRows
private theorem box13231_12_gram1_left_eq : splitChild? row13231Orientation.signs box13231_12_gram1_run0 0 0 3 4 (79057458355379) false = box13231_12_gram1_left := by decide +kernel

private def box13231_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram1_run0 0 0 3 4 (79057458355379) true).map Grid.toRows)
private def box13231_12_gram1_right : Option (Grid 12) := box13231_12_gram1_rightRows.map Grid.ofRows
private theorem box13231_12_gram1_right_eq : splitChild? row13231Orientation.signs box13231_12_gram1_run0 0 0 3 4 (79057458355379) true = box13231_12_gram1_right := by decide +kernel

private def box13231_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram1_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_12_gram2_run0 : Option (Grid 12) := box13231_12_gram2_run0Rows.map Grid.ofRows
private theorem box13231_12_gram2_run0_eq : (box13231_12_gram1_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_12_gram2_run0 := by decide +kernel

private theorem box13231_12_gram2_run : box13231_12_gram1_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_12_gram2_run0 :=
  box13231_12_gram2_run0_eq

private def box13231_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram2_run0 0 0 3 4 (52822809919918) false).map Grid.toRows)
private def box13231_12_gram2_left : Option (Grid 12) := box13231_12_gram2_leftRows.map Grid.ofRows
private theorem box13231_12_gram2_left_eq : splitChild? row13231Orientation.signs box13231_12_gram2_run0 0 0 3 4 (52822809919918) false = box13231_12_gram2_left := by decide +kernel

private def box13231_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram2_run0 0 0 3 4 (52822809919918) true).map Grid.toRows)
private def box13231_12_gram2_right : Option (Grid 12) := box13231_12_gram2_rightRows.map Grid.ofRows
private theorem box13231_12_gram2_right_eq : splitChild? row13231Orientation.signs box13231_12_gram2_run0 0 0 3 4 (52822809919918) true = box13231_12_gram2_right := by decide +kernel

private def box13231_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram2_left.bind (run row13231Orientation.signs 1 0x7483))).map Grid.toRows)
private def box13231_12_gram3_run0 : Option (Grid 12) := box13231_12_gram3_run0Rows.map Grid.ofRows
private theorem box13231_12_gram3_run0_eq : (box13231_12_gram2_left.bind (run row13231Orientation.signs 1 0x7483)) = box13231_12_gram3_run0 := by decide +kernel

private theorem box13231_12_gram3_run : box13231_12_gram2_left.bind (run row13231Orientation.signs 1 0x7483) = box13231_12_gram3_run0 :=
  box13231_12_gram3_run0_eq

private def box13231_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram3_run0 0 0 4 7 (-136565972158646) false).map Grid.toRows)
private def box13231_12_gram3_left : Option (Grid 12) := box13231_12_gram3_leftRows.map Grid.ofRows
private theorem box13231_12_gram3_left_eq : splitChild? row13231Orientation.signs box13231_12_gram3_run0 0 0 4 7 (-136565972158646) false = box13231_12_gram3_left := by decide +kernel

private def box13231_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram3_run0 0 0 4 7 (-136565972158646) true).map Grid.toRows)
private def box13231_12_gram3_right : Option (Grid 12) := box13231_12_gram3_rightRows.map Grid.ofRows
private theorem box13231_12_gram3_right_eq : splitChild? row13231Orientation.signs box13231_12_gram3_run0 0 0 4 7 (-136565972158646) true = box13231_12_gram3_right := by decide +kernel

private def box13231_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram3_left.bind (run row13231Orientation.signs 17 0xb38754b3b843b3876194b8436497a5b4a3b4b8a47584a384ba749374917481748473))).map Grid.toRows)
private def box13231_12_gram4_run0 : Option (Grid 12) := box13231_12_gram4_run0Rows.map Grid.ofRows
private theorem box13231_12_gram4_run0_eq : (box13231_12_gram3_left.bind (run row13231Orientation.signs 17 0xb38754b3b843b3876194b8436497a5b4a3b4b8a47584a384ba749374917481748473)) = box13231_12_gram4_run0 := by decide +kernel

private theorem box13231_12_gram4_run : box13231_12_gram3_left.bind (run row13231Orientation.signs 17 0xb38754b3b843b3876194b8436497a5b4a3b4b8a47584a384ba749374917481748473) = box13231_12_gram4_run0 :=
  box13231_12_gram4_run0_eq

private def box13231_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram4_run0 0 0 3 4 (39705485702188) false).map Grid.toRows)
private def box13231_12_gram4_left : Option (Grid 12) := box13231_12_gram4_leftRows.map Grid.ofRows
private theorem box13231_12_gram4_left_eq : splitChild? row13231Orientation.signs box13231_12_gram4_run0 0 0 3 4 (39705485702188) false = box13231_12_gram4_left := by decide +kernel

private def box13231_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram4_run0 0 0 3 4 (39705485702188) true).map Grid.toRows)
private def box13231_12_gram4_right : Option (Grid 12) := box13231_12_gram4_rightRows.map Grid.ofRows
private theorem box13231_12_gram4_right_eq : splitChild? row13231Orientation.signs box13231_12_gram4_run0 0 0 3 4 (39705485702188) true = box13231_12_gram4_right := by decide +kernel

private def box13231_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram4_left.bind (run row13231Orientation.signs 32 0x70969076605276a1617065a47084a5b354b3718381438043504360529031b387a3b4b8a476a465a4a584a3845384ba74a5b354b374838473b843504393414031))).map Grid.toRows)
private def box13231_12_gram5_run0 : Option (Grid 12) := box13231_12_gram5_run0Rows.map Grid.ofRows
private theorem box13231_12_gram5_run0_eq : (box13231_12_gram4_left.bind (run row13231Orientation.signs 32 0x70969076605276a1617065a47084a5b354b3718381438043504360529031b387a3b4b8a476a465a4a584a3845384ba74a5b354b374838473b843504393414031)) = box13231_12_gram5_run0 := by decide +kernel

private theorem box13231_12_gram5_run : box13231_12_gram4_left.bind (run row13231Orientation.signs 32 0x70969076605276a1617065a47084a5b354b3718381438043504360529031b387a3b4b8a476a465a4a584a3845384ba74a5b354b374838473b843504393414031) = box13231_12_gram5_run0 :=
  box13231_12_gram5_run0_eq

def box13231_12_gram5 : Tree 12 := .close 32 0x70969076605276a1617065a47084a5b354b3718381438043504360529031b387a3b4b8a476a465a4a584a3845384ba74a5b354b374838473b843504393414031
private theorem box13231_12_gram5_checked : box13231_12_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram5_run (by decide +kernel)

private def box13231_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram4_right.bind (run row13231Orientation.signs 29 0x409690766094708480437043605276a165a19031514051a8a8b7a5b775b476a4a5849384a1845084ba7454b3748371838473b843814380434031))).map Grid.toRows)
private def box13231_12_gram6_run0 : Option (Grid 12) := box13231_12_gram6_run0Rows.map Grid.ofRows
private theorem box13231_12_gram6_run0_eq : (box13231_12_gram4_right.bind (run row13231Orientation.signs 29 0x409690766094708480437043605276a165a19031514051a8a8b7a5b775b476a4a5849384a1845084ba7454b3748371838473b843814380434031)) = box13231_12_gram6_run0 := by decide +kernel

private theorem box13231_12_gram6_run : box13231_12_gram4_right.bind (run row13231Orientation.signs 29 0x409690766094708480437043605276a165a19031514051a8a8b7a5b775b476a4a5849384a1845084ba7454b3748371838473b843814380434031) = box13231_12_gram6_run0 :=
  box13231_12_gram6_run0_eq

def box13231_12_gram6 : Tree 12 := .close 29 0x409690766094708480437043605276a165a19031514051a8a8b7a5b775b476a4a5849384a1845084ba7454b3748371838473b843814380434031
private theorem box13231_12_gram6_checked : box13231_12_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram6_run (by decide +kernel)

def box13231_12_gram4 : Tree 12 := .split 17 0xb38754b3b843b3876194b8436497a5b4a3b4b8a47584a384ba749374917481748473 3 4 (39705485702188) box13231_12_gram5 box13231_12_gram6
private theorem box13231_12_gram4_checked : box13231_12_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram4_run box13231_12_gram4_left_eq box13231_12_gram4_right_eq box13231_12_gram5_checked box13231_12_gram6_checked

private def box13231_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174))).map Grid.toRows)
private def box13231_12_gram7_run0 : Option (Grid 12) := box13231_12_gram7_run0Rows.map Grid.ofRows
private theorem box13231_12_gram7_run0_eq : (box13231_12_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174)) = box13231_12_gram7_run0 := by decide +kernel

private theorem box13231_12_gram7_run : box13231_12_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174) = box13231_12_gram7_run0 :=
  box13231_12_gram7_run0_eq

private def box13231_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram7_run0 0 0 3 4 (39705485702188) false).map Grid.toRows)
private def box13231_12_gram7_left : Option (Grid 12) := box13231_12_gram7_leftRows.map Grid.ofRows
private theorem box13231_12_gram7_left_eq : splitChild? row13231Orientation.signs box13231_12_gram7_run0 0 0 3 4 (39705485702188) false = box13231_12_gram7_left := by decide +kernel

private def box13231_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram7_run0 0 0 3 4 (39705485702188) true).map Grid.toRows)
private def box13231_12_gram7_right : Option (Grid 12) := box13231_12_gram7_rightRows.map Grid.ofRows
private theorem box13231_12_gram7_right_eq : splitChild? row13231Orientation.signs box13231_12_gram7_run0 0 0 3 4 (39705485702188) true = box13231_12_gram7_right := by decide +kernel

private def box13231_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram7_left.bind (run row13231Orientation.signs 32 0x65a454b35043605276a16170a5b7b3a775b4a3b465a454b37543605276a16170a5b7b3a775b4a3b4704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a584a374b05454b384737543504390414031))).map Grid.toRows)
private def box13231_12_gram8_run0 : Option (Grid 12) := box13231_12_gram8_run0Rows.map Grid.ofRows
private theorem box13231_12_gram8_run0_eq : (box13231_12_gram7_left.bind (run row13231Orientation.signs 32 0x65a454b35043605276a16170a5b7b3a775b4a3b465a454b37543605276a16170a5b7b3a775b4a3b4704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a584a374b05454b384737543504390414031)) = box13231_12_gram8_run0 := by decide +kernel

private def box13231_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram8_run0.bind (run row13231Orientation.signs 10 0x65a454b35043605276a16170a5b7b3a775b4a3b4))).map Grid.toRows)
private def box13231_12_gram8_run32 : Option (Grid 12) := box13231_12_gram8_run32Rows.map Grid.ofRows
private theorem box13231_12_gram8_run32_eq : (box13231_12_gram8_run0.bind (run row13231Orientation.signs 10 0x65a454b35043605276a16170a5b7b3a775b4a3b4)) = box13231_12_gram8_run32 := by decide +kernel

private theorem box13231_12_gram8_run : box13231_12_gram7_left.bind (run row13231Orientation.signs 42 0x65a454b35043605276a16170a5b7b3a775b4a3b465a454b37543605276a16170a5b7b3a775b4a3b4704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a584a374b05454b384737543504390414031) = box13231_12_gram8_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0x65a454b35043605276a16170a5b7b3a775b4a3b465a454b37543605276a16170a5b7b3a775b4a3b4704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a584a374b05454b384737543504390414031 box13231_12_gram8_run0_eq (box13231_12_gram8_run32_eq)

private def box13231_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram8_run32 0 0 4 7 (-126097045025101) false).map Grid.toRows)
private def box13231_12_gram8_left : Option (Grid 12) := box13231_12_gram8_leftRows.map Grid.ofRows
private theorem box13231_12_gram8_left_eq : splitChild? row13231Orientation.signs box13231_12_gram8_run32 0 0 4 7 (-126097045025101) false = box13231_12_gram8_left := by decide +kernel

private def box13231_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram8_run32 0 0 4 7 (-126097045025101) true).map Grid.toRows)
private def box13231_12_gram8_right : Option (Grid 12) := box13231_12_gram8_rightRows.map Grid.ofRows
private theorem box13231_12_gram8_right_eq : splitChild? row13231Orientation.signs box13231_12_gram8_run32 0 0 4 7 (-126097045025101) true = box13231_12_gram8_right := by decide +kernel

private def box13231_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram8_left.bind (run row13231Orientation.signs 26 0x70969076605276a190716071617065a4619454b3718381435043605265a15120a5b7b3a7649775b4a3b45384ba74847375435143))).map Grid.toRows)
private def box13231_12_gram9_run0 : Option (Grid 12) := box13231_12_gram9_run0Rows.map Grid.ofRows
private theorem box13231_12_gram9_run0_eq : (box13231_12_gram8_left.bind (run row13231Orientation.signs 26 0x70969076605276a190716071617065a4619454b3718381435043605265a15120a5b7b3a7649775b4a3b45384ba74847375435143)) = box13231_12_gram9_run0 := by decide +kernel

private theorem box13231_12_gram9_run : box13231_12_gram8_left.bind (run row13231Orientation.signs 26 0x70969076605276a190716071617065a4619454b3718381435043605265a15120a5b7b3a7649775b4a3b45384ba74847375435143) = box13231_12_gram9_run0 :=
  box13231_12_gram9_run0_eq

def box13231_12_gram9 : Tree 12 := .close 26 0x70969076605276a190716071617065a4619454b3718381435043605265a15120a5b7b3a7649775b4a3b45384ba74847375435143
private theorem box13231_12_gram9_checked : box13231_12_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram9_run (by decide +kernel)

private def box13231_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram8_right.bind (run row13231Orientation.signs 32 0x9780976076106097709690766194605276a164706170609790a6a1b4a0b465a4619454b3b1438043605276a1907164706170a9b7a5b7b3a775b465a4a584ba74a374847375437043605276a160716170))).map Grid.toRows)
private def box13231_12_gram10_run0 : Option (Grid 12) := box13231_12_gram10_run0Rows.map Grid.ofRows
private theorem box13231_12_gram10_run0_eq : (box13231_12_gram8_right.bind (run row13231Orientation.signs 32 0x9780976076106097709690766194605276a164706170609790a6a1b4a0b465a4619454b3b1438043605276a1907164706170a9b7a5b7b3a775b465a4a584ba74a374847375437043605276a160716170)) = box13231_12_gram10_run0 := by decide +kernel

private def box13231_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram10_run0.bind (run row13231Orientation.signs 8 0x97809760761060977096907661946052))).map Grid.toRows)
private def box13231_12_gram10_run32 : Option (Grid 12) := box13231_12_gram10_run32Rows.map Grid.ofRows
private theorem box13231_12_gram10_run32_eq : (box13231_12_gram10_run0.bind (run row13231Orientation.signs 8 0x97809760761060977096907661946052)) = box13231_12_gram10_run32 := by decide +kernel

private theorem box13231_12_gram10_run : box13231_12_gram8_right.bind (run row13231Orientation.signs 40 0x9780976076106097709690766194605276a164706170609790a6a1b4a0b465a4619454b3b1438043605276a1907164706170a9b7a5b7b3a775b465a4a584ba74a374847375437043605276a160716170) = box13231_12_gram10_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x9780976076106097709690766194605276a164706170609790a6a1b4a0b465a4619454b3b1438043605276a1907164706170a9b7a5b7b3a775b465a4a584ba74a374847375437043605276a160716170 box13231_12_gram10_run0_eq (box13231_12_gram10_run32_eq)

def box13231_12_gram10 : Tree 12 := .close 40 0x9780976076106097709690766194605276a164706170609790a6a1b4a0b465a4619454b3b1438043605276a1907164706170a9b7a5b7b3a775b465a4a584ba74a374847375437043605276a160716170
private theorem box13231_12_gram10_checked : box13231_12_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram10_run (by decide +kernel)

def box13231_12_gram8 : Tree 12 := .split 42 0x65a454b35043605276a16170a5b7b3a775b4a3b465a454b37543605276a16170a5b7b3a775b4a3b4704350436052b3a7a3b465a454b370b371838143b043a5b7b3a7a584a374b05454b384737543504390414031 4 7 (-126097045025101) box13231_12_gram9 box13231_12_gram10
private theorem box13231_12_gram8_checked : box13231_12_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram8_run box13231_12_gram8_left_eq box13231_12_gram8_right_eq box13231_12_gram9_checked box13231_12_gram10_checked

private def box13231_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram7_right.bind (run row13231Orientation.signs 13 0x60525140b1a771837083814351438043504354b3847390414031))).map Grid.toRows)
private def box13231_12_gram11_run0 : Option (Grid 12) := box13231_12_gram11_run0Rows.map Grid.ofRows
private theorem box13231_12_gram11_run0_eq : (box13231_12_gram7_right.bind (run row13231Orientation.signs 13 0x60525140b1a771837083814351438043504354b3847390414031)) = box13231_12_gram11_run0 := by decide +kernel

private theorem box13231_12_gram11_run : box13231_12_gram7_right.bind (run row13231Orientation.signs 13 0x60525140b1a771837083814351438043504354b3847390414031) = box13231_12_gram11_run0 :=
  box13231_12_gram11_run0_eq

private def box13231_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram11_run0 0 0 4 7 (-126097045025101) false).map Grid.toRows)
private def box13231_12_gram11_left : Option (Grid 12) := box13231_12_gram11_leftRows.map Grid.ofRows
private theorem box13231_12_gram11_left_eq : splitChild? row13231Orientation.signs box13231_12_gram11_run0 0 0 4 7 (-126097045025101) false = box13231_12_gram11_left := by decide +kernel

private def box13231_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram11_run0 0 0 4 7 (-126097045025101) true).map Grid.toRows)
private def box13231_12_gram11_right : Option (Grid 12) := box13231_12_gram11_rightRows.map Grid.ofRows
private theorem box13231_12_gram11_right_eq : splitChild? row13231Orientation.signs box13231_12_gram11_run0 0 0 4 7 (-126097045025101) true = box13231_12_gram11_right := by decide +kernel

private def box13231_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram11_left.bind (run row13231Orientation.signs 25 0x40969076605276a190716071a1b465a46194b174a5b354b371838143a5b7b3a7b1a76497a3b4a584ba74a374917484737043))).map Grid.toRows)
private def box13231_12_gram12_run0 : Option (Grid 12) := box13231_12_gram12_run0Rows.map Grid.ofRows
private theorem box13231_12_gram12_run0_eq : (box13231_12_gram11_left.bind (run row13231Orientation.signs 25 0x40969076605276a190716071a1b465a46194b174a5b354b371838143a5b7b3a7b1a76497a3b4a584ba74a374917484737043)) = box13231_12_gram12_run0 := by decide +kernel

private theorem box13231_12_gram12_run : box13231_12_gram11_left.bind (run row13231Orientation.signs 25 0x40969076605276a190716071a1b465a46194b174a5b354b371838143a5b7b3a7b1a76497a3b4a584ba74a374917484737043) = box13231_12_gram12_run0 :=
  box13231_12_gram12_run0_eq

def box13231_12_gram12 : Tree 12 := .close 25 0x40969076605276a190716071a1b465a46194b174a5b354b371838143a5b7b3a7b1a76497a3b4a584ba74a374917484737043
private theorem box13231_12_gram12_checked : box13231_12_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram12_run (by decide +kernel)

private def box13231_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram11_right.bind (run row13231Orientation.signs 28 0x805480435062607184906197907665a46074a5b354b3605276a165a190716170a5b7b3a7a3b4a1b476a4ba74b374b1746074754371437043))).map Grid.toRows)
private def box13231_12_gram13_run0 : Option (Grid 12) := box13231_12_gram13_run0Rows.map Grid.ofRows
private theorem box13231_12_gram13_run0_eq : (box13231_12_gram11_right.bind (run row13231Orientation.signs 28 0x805480435062607184906197907665a46074a5b354b3605276a165a190716170a5b7b3a7a3b4a1b476a4ba74b374b1746074754371437043)) = box13231_12_gram13_run0 := by decide +kernel

private theorem box13231_12_gram13_run : box13231_12_gram11_right.bind (run row13231Orientation.signs 28 0x805480435062607184906197907665a46074a5b354b3605276a165a190716170a5b7b3a7a3b4a1b476a4ba74b374b1746074754371437043) = box13231_12_gram13_run0 :=
  box13231_12_gram13_run0_eq

def box13231_12_gram13 : Tree 12 := .close 28 0x805480435062607184906197907665a46074a5b354b3605276a165a190716170a5b7b3a7a3b4a1b476a4ba74b374b1746074754371437043
private theorem box13231_12_gram13_checked : box13231_12_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram13_run (by decide +kernel)

def box13231_12_gram11 : Tree 12 := .split 13 0x60525140b1a771837083814351438043504354b3847390414031 4 7 (-126097045025101) box13231_12_gram12 box13231_12_gram13
private theorem box13231_12_gram11_checked : box13231_12_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram11_run box13231_12_gram11_left_eq box13231_12_gram11_right_eq box13231_12_gram12_checked box13231_12_gram13_checked

def box13231_12_gram7 : Tree 12 := .split 5 0xa3b476a46194ba749174 3 4 (39705485702188) box13231_12_gram8 box13231_12_gram11
private theorem box13231_12_gram7_checked : box13231_12_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram7_run box13231_12_gram7_left_eq box13231_12_gram7_right_eq box13231_12_gram8_checked box13231_12_gram11_checked

def box13231_12_gram3 : Tree 12 := .split 1 0x7483 4 7 (-136565972158646) box13231_12_gram4 box13231_12_gram7
private theorem box13231_12_gram3_checked : box13231_12_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram3_run box13231_12_gram3_left_eq box13231_12_gram3_right_eq box13231_12_gram4_checked box13231_12_gram7_checked

private def box13231_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031))).map Grid.toRows)
private def box13231_12_gram14_run0 : Option (Grid 12) := box13231_12_gram14_run0Rows.map Grid.ofRows
private theorem box13231_12_gram14_run0_eq : (box13231_12_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031)) = box13231_12_gram14_run0 := by decide +kernel

private theorem box13231_12_gram14_run : box13231_12_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031) = box13231_12_gram14_run0 :=
  box13231_12_gram14_run0_eq

private def box13231_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram14_run0 0 0 4 7 (-129894833044068) false).map Grid.toRows)
private def box13231_12_gram14_left : Option (Grid 12) := box13231_12_gram14_leftRows.map Grid.ofRows
private theorem box13231_12_gram14_left_eq : splitChild? row13231Orientation.signs box13231_12_gram14_run0 0 0 4 7 (-129894833044068) false = box13231_12_gram14_left := by decide +kernel

private def box13231_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram14_run0 0 0 4 7 (-129894833044068) true).map Grid.toRows)
private def box13231_12_gram14_right : Option (Grid 12) := box13231_12_gram14_rightRows.map Grid.ofRows
private theorem box13231_12_gram14_right_eq : splitChild? row13231Orientation.signs box13231_12_gram14_run0 0 0 4 7 (-129894833044068) true = box13231_12_gram14_right := by decide +kernel

private def box13231_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram14_left.bind (run row13231Orientation.signs 32 0x76106197605276a165a1617051a8a8b7a1b45084a5b354b3b8a3b1435143605276a16071b387b187a3b46194a18451847084508465b354b3b8a3718381438043514063b9a5b7b3a763a7b1a76497a3b4b8a4b6a476a4a584a384ba7493749174817484737043))).map Grid.toRows)
private def box13231_12_gram15_run0 : Option (Grid 12) := box13231_12_gram15_run0Rows.map Grid.ofRows
private theorem box13231_12_gram15_run0_eq : (box13231_12_gram14_left.bind (run row13231Orientation.signs 32 0x76106197605276a165a1617051a8a8b7a1b45084a5b354b3b8a3b1435143605276a16071b387b187a3b46194a18451847084508465b354b3b8a3718381438043514063b9a5b7b3a763a7b1a76497a3b4b8a4b6a476a4a584a384ba7493749174817484737043)) = box13231_12_gram15_run0 := by decide +kernel

private def box13231_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram15_run0.bind (run row13231Orientation.signs 19 0x76106197605276a165a1617051a8a8b7a1b45084a5b354b3b8a3b1435143605276a16071b387))).map Grid.toRows)
private def box13231_12_gram15_run32 : Option (Grid 12) := box13231_12_gram15_run32Rows.map Grid.ofRows
private theorem box13231_12_gram15_run32_eq : (box13231_12_gram15_run0.bind (run row13231Orientation.signs 19 0x76106197605276a165a1617051a8a8b7a1b45084a5b354b3b8a3b1435143605276a16071b387)) = box13231_12_gram15_run32 := by decide +kernel

private theorem box13231_12_gram15_run : box13231_12_gram14_left.bind (run row13231Orientation.signs 51 0x76106197605276a165a1617051a8a8b7a1b45084a5b354b3b8a3b1435143605276a16071b387b187a3b46194a18451847084508465b354b3b8a3718381438043514063b9a5b7b3a763a7b1a76497a3b4b8a4b6a476a4a584a384ba7493749174817484737043) = box13231_12_gram15_run32 :=
  run_from_eq row13231Orientation.signs 32 19 0x76106197605276a165a1617051a8a8b7a1b45084a5b354b3b8a3b1435143605276a16071b387b187a3b46194a18451847084508465b354b3b8a3718381438043514063b9a5b7b3a763a7b1a76497a3b4b8a4b6a476a4a584a384ba7493749174817484737043 box13231_12_gram15_run0_eq (box13231_12_gram15_run32_eq)

def box13231_12_gram15 : Tree 12 := .close 51 0x76106197605276a165a1617051a8a8b7a1b45084a5b354b3b8a3b1435143605276a16071b387b187a3b46194a18451847084508465b354b3b8a3718381438043514063b9a5b7b3a763a7b1a76497a3b4b8a4b6a476a4a584a384ba7493749174817484737043
private theorem box13231_12_gram15_checked : box13231_12_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram15_run (by decide +kernel)

private def box13231_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram14_right.bind (run row13231Orientation.signs 7 0xa5b7b6a476a46194ba74a9749174))).map Grid.toRows)
private def box13231_12_gram16_run0 : Option (Grid 12) := box13231_12_gram16_run0Rows.map Grid.ofRows
private theorem box13231_12_gram16_run0_eq : (box13231_12_gram14_right.bind (run row13231Orientation.signs 7 0xa5b7b6a476a46194ba74a9749174)) = box13231_12_gram16_run0 := by decide +kernel

private theorem box13231_12_gram16_run : box13231_12_gram14_right.bind (run row13231Orientation.signs 7 0xa5b7b6a476a46194ba74a9749174) = box13231_12_gram16_run0 :=
  box13231_12_gram16_run0_eq

private def box13231_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram16_run0 0 0 3 4 (65940134137648) false).map Grid.toRows)
private def box13231_12_gram16_left : Option (Grid 12) := box13231_12_gram16_leftRows.map Grid.ofRows
private theorem box13231_12_gram16_left_eq : splitChild? row13231Orientation.signs box13231_12_gram16_run0 0 0 3 4 (65940134137648) false = box13231_12_gram16_left := by decide +kernel

private def box13231_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram16_run0 0 0 3 4 (65940134137648) true).map Grid.toRows)
private def box13231_12_gram16_right : Option (Grid 12) := box13231_12_gram16_rightRows.map Grid.ofRows
private theorem box13231_12_gram16_right_eq : splitChild? row13231Orientation.signs box13231_12_gram16_run0 0 0 3 4 (65940134137648) true = box13231_12_gram16_right := by decide +kernel

private def box13231_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram16_left.bind (run row13231Orientation.signs 32 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197a3b4a1b46074a5b3b1435143b0435043605276a16170607465b354b35043605276a163a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031))).map Grid.toRows)
private def box13231_12_gram17_run0 : Option (Grid 12) := box13231_12_gram17_run0Rows.map Grid.ofRows
private theorem box13231_12_gram17_run0_eq : (box13231_12_gram16_left.bind (run row13231Orientation.signs 32 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197a3b4a1b46074a5b3b1435143b0435043605276a16170607465b354b35043605276a163a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031)) = box13231_12_gram17_run0 := by decide +kernel

private def box13231_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram17_run0.bind (run row13231Orientation.signs 32 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197a3b4a1b46074a5b3b1435143b0435043605276a16170607465b354b35043605276a163a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1))).map Grid.toRows)
private def box13231_12_gram17_run32 : Option (Grid 12) := box13231_12_gram17_run32Rows.map Grid.ofRows
private theorem box13231_12_gram17_run32_eq : (box13231_12_gram17_run0.bind (run row13231Orientation.signs 32 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197a3b4a1b46074a5b3b1435143b0435043605276a16170607465b354b35043605276a163a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1)) = box13231_12_gram17_run32 := by decide +kernel

private def box13231_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram17_run32.bind (run row13231Orientation.signs 32 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197))).map Grid.toRows)
private def box13231_12_gram17_run64 : Option (Grid 12) := box13231_12_gram17_run64Rows.map Grid.ofRows
private theorem box13231_12_gram17_run64_eq : (box13231_12_gram17_run32.bind (run row13231Orientation.signs 32 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197)) = box13231_12_gram17_run64 := by decide +kernel

private def box13231_12_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram17_run64.bind (run row13231Orientation.signs 17 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a4))).map Grid.toRows)
private def box13231_12_gram17_run96 : Option (Grid 12) := box13231_12_gram17_run96Rows.map Grid.ofRows
private theorem box13231_12_gram17_run96_eq : (box13231_12_gram17_run64.bind (run row13231Orientation.signs 17 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a4)) = box13231_12_gram17_run96 := by decide +kernel

private theorem box13231_12_gram17_run : box13231_12_gram16_left.bind (run row13231Orientation.signs 113 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197a3b4a1b46074a5b3b1435143b0435043605276a16170607465b354b35043605276a163a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031) = box13231_12_gram17_run96 :=
  run_from_eq row13231Orientation.signs 32 81 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197a3b4a1b46074a5b3b1435143b0435043605276a16170607465b354b35043605276a163a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031 box13231_12_gram17_run0_eq (run_from_eq row13231Orientation.signs 32 49 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197a3b4a1b46074a5b3b1435143b0435043605276a16170607465b354b35043605276a163a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1 box13231_12_gram17_run32_eq (run_from_eq row13231Orientation.signs 32 17 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197 box13231_12_gram17_run64_eq (box13231_12_gram17_run96_eq)))

def box13231_12_gram17 : Tree 12 := .close 113 0x805454b38043506265a16071a56170618490617065206197b38791769076a1b4b8a45084a5b354b37183b843b1438143904380435062605276a165a160718490617093406197b38790b690a6b8a4a5b3605276a165a1a97160716170b840a8b76197a3b4a1b46074a5b3b1435143b0435043605276a16170607465b354b35043605276a163a063a7b387a3b4a1b4a0b4b8a4607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b140514063b963a7a3b4b8a4a5849384b374b07454b38473b0438043704390414031
private theorem box13231_12_gram17_checked : box13231_12_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram17_run (by decide +kernel)

private def box13231_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram16_right.bind (run row13231Orientation.signs 32 0x409690766094605276a164806170864086b790b6508465b354b3605276a163a060b963a7b387a3b4a1b4b8a4a384508465b354b3b1436052b840a8b7b1a7b38765b3718370838143904380435043b84063b963a7a0b4b8a4a384938493748473b04390414031))).map Grid.toRows)
private def box13231_12_gram18_run0 : Option (Grid 12) := box13231_12_gram18_run0Rows.map Grid.ofRows
private theorem box13231_12_gram18_run0_eq : (box13231_12_gram16_right.bind (run row13231Orientation.signs 32 0x409690766094605276a164806170864086b790b6508465b354b3605276a163a060b963a7b387a3b4a1b4b8a4a384508465b354b3b1436052b840a8b7b1a7b38765b3718370838143904380435043b84063b963a7a0b4b8a4a384938493748473b04390414031)) = box13231_12_gram18_run0 := by decide +kernel

private def box13231_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram18_run0.bind (run row13231Orientation.signs 19 0x409690766094605276a164806170864086b790b6508465b354b3605276a163a060b963a7b387))).map Grid.toRows)
private def box13231_12_gram18_run32 : Option (Grid 12) := box13231_12_gram18_run32Rows.map Grid.ofRows
private theorem box13231_12_gram18_run32_eq : (box13231_12_gram18_run0.bind (run row13231Orientation.signs 19 0x409690766094605276a164806170864086b790b6508465b354b3605276a163a060b963a7b387)) = box13231_12_gram18_run32 := by decide +kernel

private theorem box13231_12_gram18_run : box13231_12_gram16_right.bind (run row13231Orientation.signs 51 0x409690766094605276a164806170864086b790b6508465b354b3605276a163a060b963a7b387a3b4a1b4b8a4a384508465b354b3b1436052b840a8b7b1a7b38765b3718370838143904380435043b84063b963a7a0b4b8a4a384938493748473b04390414031) = box13231_12_gram18_run32 :=
  run_from_eq row13231Orientation.signs 32 19 0x409690766094605276a164806170864086b790b6508465b354b3605276a163a060b963a7b387a3b4a1b4b8a4a384508465b354b3b1436052b840a8b7b1a7b38765b3718370838143904380435043b84063b963a7a0b4b8a4a384938493748473b04390414031 box13231_12_gram18_run0_eq (box13231_12_gram18_run32_eq)

def box13231_12_gram18 : Tree 12 := .close 51 0x409690766094605276a164806170864086b790b6508465b354b3605276a163a060b963a7b387a3b4a1b4b8a4a384508465b354b3b1436052b840a8b7b1a7b38765b3718370838143904380435043b84063b963a7a0b4b8a4a384938493748473b04390414031
private theorem box13231_12_gram18_checked : box13231_12_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram18_run (by decide +kernel)

def box13231_12_gram16 : Tree 12 := .split 7 0xa5b7b6a476a46194ba74a9749174 3 4 (65940134137648) box13231_12_gram17 box13231_12_gram18
private theorem box13231_12_gram16_checked : box13231_12_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram16_run box13231_12_gram16_left_eq box13231_12_gram16_right_eq box13231_12_gram17_checked box13231_12_gram18_checked

def box13231_12_gram14 : Tree 12 := .split 8 0x708380439374b0547483847350434031 4 7 (-129894833044068) box13231_12_gram15 box13231_12_gram16
private theorem box13231_12_gram14_checked : box13231_12_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram14_run box13231_12_gram14_left_eq box13231_12_gram14_right_eq box13231_12_gram15_checked box13231_12_gram16_checked

def box13231_12_gram2 : Tree 12 := .split 1 0x54b3 3 4 (52822809919918) box13231_12_gram3 box13231_12_gram14
private theorem box13231_12_gram2_checked : box13231_12_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram2_run box13231_12_gram2_left_eq box13231_12_gram2_right_eq box13231_12_gram3_checked box13231_12_gram14_checked

private def box13231_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram1_right.bind (run row13231Orientation.signs 32 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b354b3748384738073b1438143605276a1a9714031713053a8a8b7a3b7b3874387a1b4a0b4b8a470845084ba74b874a374b174a5b365b354b374838473b143904380437043403163b9a8b7a3b763b7b3874387b187a3b4b8a4b6a4ba74b874b8a37483847381434387a5b4a3b476a46194a584ba74937491747483847390414031))).map Grid.toRows)
private def box13231_12_gram19_run0 : Option (Grid 12) := box13231_12_gram19_run0Rows.map Grid.ofRows
private theorem box13231_12_gram19_run0_eq : (box13231_12_gram1_right.bind (run row13231Orientation.signs 32 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b354b3748384738073b1438143605276a1a9714031713053a8a8b7a3b7b3874387a1b4a0b4b8a470845084ba74b874a374b174a5b365b354b374838473b143904380437043403163b9a8b7a3b763b7b3874387b187a3b4b8a4b6a4ba74b874b8a37483847381434387a5b4a3b476a46194a584ba74937491747483847390414031)) = box13231_12_gram19_run0 := by decide +kernel

private def box13231_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram19_run0.bind (run row13231Orientation.signs 32 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b354b3748384738073b1438143605276a1a9714031713053a8a8b7a3b7b3874387a1b4a0b4b8a470845084ba74b874a374b174a5b365b354b374838473b1439043))).map Grid.toRows)
private def box13231_12_gram19_run32 : Option (Grid 12) := box13231_12_gram19_run32Rows.map Grid.ofRows
private theorem box13231_12_gram19_run32_eq : (box13231_12_gram19_run0.bind (run row13231Orientation.signs 32 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b354b3748384738073b1438143605276a1a9714031713053a8a8b7a3b7b3874387a1b4a0b4b8a470845084ba74b874a374b174a5b365b354b374838473b1439043)) = box13231_12_gram19_run32 := by decide +kernel

private def box13231_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram19_run32.bind (run row13231Orientation.signs 28 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b3))).map Grid.toRows)
private def box13231_12_gram19_run64 : Option (Grid 12) := box13231_12_gram19_run64Rows.map Grid.ofRows
private theorem box13231_12_gram19_run64_eq : (box13231_12_gram19_run32.bind (run row13231Orientation.signs 28 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b3)) = box13231_12_gram19_run64 := by decide +kernel

private theorem box13231_12_gram19_run : box13231_12_gram1_right.bind (run row13231Orientation.signs 92 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b354b3748384738073b1438143605276a1a9714031713053a8a8b7a3b7b3874387a1b4a0b4b8a470845084ba74b874a374b174a5b365b354b374838473b143904380437043403163b9a8b7a3b763b7b3874387b187a3b4b8a4b6a4ba74b874b8a37483847381434387a5b4a3b476a46194a584ba74937491747483847390414031) = box13231_12_gram19_run64 :=
  run_from_eq row13231Orientation.signs 32 60 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b354b3748384738073b1438143605276a1a9714031713053a8a8b7a3b7b3874387a1b4a0b4b8a470845084ba74b874a374b174a5b365b354b374838473b143904380437043403163b9a8b7a3b763b7b3874387b187a3b4b8a4b6a4ba74b874b8a37483847381434387a5b4a3b476a46194a584ba74937491747483847390414031 box13231_12_gram19_run0_eq (run_from_eq row13231Orientation.signs 32 28 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b354b3748384738073b1438143605276a1a9714031713053a8a8b7a3b7b3874387a1b4a0b4b8a470845084ba74b874a374b174a5b365b354b374838473b1439043 box13231_12_gram19_run32_eq (box13231_12_gram19_run64_eq))

def box13231_12_gram19 : Tree 12 := .close 92 0x4096907660949043605276a165a140316480617051a8a8b786b7438790a6a1b4b8a486a461946094a984a58491845184a0845084ba74a5b354b3748384738073b1438143605276a1a9714031713053a8a8b7a3b7b3874387a1b4a0b4b8a470845084ba74b874a374b174a5b365b354b374838473b143904380437043403163b9a8b7a3b763b7b3874387b187a3b4b8a4b6a4ba74b874b8a37483847381434387a5b4a3b476a46194a584ba74937491747483847390414031
private theorem box13231_12_gram19_checked : box13231_12_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram19_run (by decide +kernel)

def box13231_12_gram1 : Tree 12 := .split 4 0x54b7649775844371 3 4 (79057458355379) box13231_12_gram2 box13231_12_gram19
theorem box13231_12_gram1_checked : box13231_12_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram1_run box13231_12_gram1_left_eq box13231_12_gram1_right_eq box13231_12_gram2_checked box13231_12_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
