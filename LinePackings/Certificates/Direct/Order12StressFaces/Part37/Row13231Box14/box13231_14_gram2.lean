module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box14.Bounds

/-! # Gram checks for row 13231 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram1_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_14_gram2_run0 : Option (Grid 12) := box13231_14_gram2_run0Rows.map Grid.ofRows
private theorem box13231_14_gram2_run0_eq : (box13231_14_gram1_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_14_gram2_run0 := by decide +kernel

private theorem box13231_14_gram2_run : box13231_14_gram1_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_14_gram2_run0 :=
  box13231_14_gram2_run0_eq

private def box13231_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram2_run0 0 0 3 4 (54457692814266) false).map Grid.toRows)
private def box13231_14_gram2_left : Option (Grid 12) := box13231_14_gram2_leftRows.map Grid.ofRows
private theorem box13231_14_gram2_left_eq : splitChild? row13231Orientation.signs box13231_14_gram2_run0 0 0 3 4 (54457692814266) false = box13231_14_gram2_left := by decide +kernel

private def box13231_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram2_run0 0 0 3 4 (54457692814266) true).map Grid.toRows)
private def box13231_14_gram2_right : Option (Grid 12) := box13231_14_gram2_rightRows.map Grid.ofRows
private theorem box13231_14_gram2_right_eq : splitChild? row13231Orientation.signs box13231_14_gram2_run0 0 0 3 4 (54457692814266) true = box13231_14_gram2_right := by decide +kernel

private def box13231_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram2_left.bind (run row13231Orientation.signs 5 0xb05454b3748350434031))).map Grid.toRows)
private def box13231_14_gram3_run0 : Option (Grid 12) := box13231_14_gram3_run0Rows.map Grid.ofRows
private theorem box13231_14_gram3_run0_eq : (box13231_14_gram2_left.bind (run row13231Orientation.signs 5 0xb05454b3748350434031)) = box13231_14_gram3_run0 := by decide +kernel

private theorem box13231_14_gram3_run : box13231_14_gram2_left.bind (run row13231Orientation.signs 5 0xb05454b3748350434031) = box13231_14_gram3_run0 :=
  box13231_14_gram3_run0_eq

private def box13231_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram3_run0 0 0 4 7 (-134668012979605) false).map Grid.toRows)
private def box13231_14_gram3_left : Option (Grid 12) := box13231_14_gram3_leftRows.map Grid.ofRows
private theorem box13231_14_gram3_left_eq : splitChild? row13231Orientation.signs box13231_14_gram3_run0 0 0 4 7 (-134668012979605) false = box13231_14_gram3_left := by decide +kernel

private def box13231_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram3_run0 0 0 4 7 (-134668012979605) true).map Grid.toRows)
private def box13231_14_gram3_right : Option (Grid 12) := box13231_14_gram3_rightRows.map Grid.ofRows
private theorem box13231_14_gram3_right_eq : splitChild? row13231Orientation.signs box13231_14_gram3_run0 0 0 4 7 (-134668012979605) true = box13231_14_gram3_right := by decide +kernel

private def box13231_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram3_left.bind (run row13231Orientation.signs 23 0xb38765b3b843504363b954b3b387b843b387b6a46194b843903163a76497b8a4a3849384ba749374917481748473))).map Grid.toRows)
private def box13231_14_gram4_run0 : Option (Grid 12) := box13231_14_gram4_run0Rows.map Grid.ofRows
private theorem box13231_14_gram4_run0_eq : (box13231_14_gram3_left.bind (run row13231Orientation.signs 23 0xb38765b3b843504363b954b3b387b843b387b6a46194b843903163a76497b8a4a3849384ba749374917481748473)) = box13231_14_gram4_run0 := by decide +kernel

private theorem box13231_14_gram4_run : box13231_14_gram3_left.bind (run row13231Orientation.signs 23 0xb38765b3b843504363b954b3b387b843b387b6a46194b843903163a76497b8a4a3849384ba749374917481748473) = box13231_14_gram4_run0 :=
  box13231_14_gram4_run0_eq

private def box13231_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram4_run0 0 0 3 4 (41618027536488) false).map Grid.toRows)
private def box13231_14_gram4_left : Option (Grid 12) := box13231_14_gram4_leftRows.map Grid.ofRows
private theorem box13231_14_gram4_left_eq : splitChild? row13231Orientation.signs box13231_14_gram4_run0 0 0 3 4 (41618027536488) false = box13231_14_gram4_left := by decide +kernel

private def box13231_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram4_run0 0 0 3 4 (41618027536488) true).map Grid.toRows)
private def box13231_14_gram4_right : Option (Grid 12) := box13231_14_gram4_rightRows.map Grid.ofRows
private theorem box13231_14_gram4_right_eq : splitChild? row13231Orientation.signs box13231_14_gram4_run0 0 0 3 4 (41618027536488) true = box13231_14_gram4_right := by decide +kernel

private def box13231_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram4_left.bind (run row13231Orientation.signs 32 0x807676a4869064909076605276a1617086b765a47084a5b354b371838043504360529031a5b7b387a3b4b8a476a4a5845384ba7454b3978374838473b8438143504393414031))).map Grid.toRows)
private def box13231_14_gram5_run0 : Option (Grid 12) := box13231_14_gram5_run0Rows.map Grid.ofRows
private theorem box13231_14_gram5_run0_eq : (box13231_14_gram4_left.bind (run row13231Orientation.signs 32 0x807676a4869064909076605276a1617086b765a47084a5b354b371838043504360529031a5b7b387a3b4b8a476a4a5845384ba7454b3978374838473b8438143504393414031)) = box13231_14_gram5_run0 := by decide +kernel

private def box13231_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram5_run0.bind (run row13231Orientation.signs 3 0x807676a48690))).map Grid.toRows)
private def box13231_14_gram5_run32 : Option (Grid 12) := box13231_14_gram5_run32Rows.map Grid.ofRows
private theorem box13231_14_gram5_run32_eq : (box13231_14_gram5_run0.bind (run row13231Orientation.signs 3 0x807676a48690)) = box13231_14_gram5_run32 := by decide +kernel

private theorem box13231_14_gram5_run : box13231_14_gram4_left.bind (run row13231Orientation.signs 35 0x807676a4869064909076605276a1617086b765a47084a5b354b371838043504360529031a5b7b387a3b4b8a476a4a5845384ba7454b3978374838473b8438143504393414031) = box13231_14_gram5_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x807676a4869064909076605276a1617086b765a47084a5b354b371838043504360529031a5b7b387a3b4b8a476a4a5845384ba7454b3978374838473b8438143504393414031 box13231_14_gram5_run0_eq (box13231_14_gram5_run32_eq)

def box13231_14_gram5 : Tree 12 := .close 35 0x807676a4869064909076605276a1617086b765a47084a5b354b371838043504360529031a5b7b387a3b4b8a476a4a5845384ba7454b3978374838473b8438143504393414031
private theorem box13231_14_gram5_checked : box13231_14_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram5_run (by decide +kernel)

private def box13231_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram4_right.bind (run row13231Orientation.signs 32 0x761060a76197a096709690766094718381437043605276a165a1a971974190316170514051a8a9b7a8b7a5b775b476a46094a58475849384a184a08470845084ba74b87454b3748371838473a0738143804370435043605293414031))).map Grid.toRows)
private def box13231_14_gram6_run0 : Option (Grid 12) := box13231_14_gram6_run0Rows.map Grid.ofRows
private theorem box13231_14_gram6_run0_eq : (box13231_14_gram4_right.bind (run row13231Orientation.signs 32 0x761060a76197a096709690766094718381437043605276a165a1a971974190316170514051a8a9b7a8b7a5b775b476a46094a58475849384a184a08470845084ba74b87454b3748371838473a0738143804370435043605293414031)) = box13231_14_gram6_run0 := by decide +kernel

private def box13231_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram6_run0.bind (run row13231Orientation.signs 14 0x761060a76197a096709690766094718381437043605276a165a1a971))).map Grid.toRows)
private def box13231_14_gram6_run32 : Option (Grid 12) := box13231_14_gram6_run32Rows.map Grid.ofRows
private theorem box13231_14_gram6_run32_eq : (box13231_14_gram6_run0.bind (run row13231Orientation.signs 14 0x761060a76197a096709690766094718381437043605276a165a1a971)) = box13231_14_gram6_run32 := by decide +kernel

private theorem box13231_14_gram6_run : box13231_14_gram4_right.bind (run row13231Orientation.signs 46 0x761060a76197a096709690766094718381437043605276a165a1a971974190316170514051a8a9b7a8b7a5b775b476a46094a58475849384a184a08470845084ba74b87454b3748371838473a0738143804370435043605293414031) = box13231_14_gram6_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x761060a76197a096709690766094718381437043605276a165a1a971974190316170514051a8a9b7a8b7a5b775b476a46094a58475849384a184a08470845084ba74b87454b3748371838473a0738143804370435043605293414031 box13231_14_gram6_run0_eq (box13231_14_gram6_run32_eq)

def box13231_14_gram6 : Tree 12 := .close 46 0x761060a76197a096709690766094718381437043605276a165a1a971974190316170514051a8a9b7a8b7a5b775b476a46094a58475849384a184a08470845084ba74b87454b3748371838473a0738143804370435043605293414031
private theorem box13231_14_gram6_checked : box13231_14_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram6_run (by decide +kernel)

def box13231_14_gram4 : Tree 12 := .split 23 0xb38765b3b843504363b954b3b387b843b387b6a46194b843903163a76497b8a4a3849384ba749374917481748473 3 4 (41618027536488) box13231_14_gram5 box13231_14_gram6
private theorem box13231_14_gram4_checked : box13231_14_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram4_run box13231_14_gram4_left_eq box13231_14_gram4_right_eq box13231_14_gram5_checked box13231_14_gram6_checked

private def box13231_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174))).map Grid.toRows)
private def box13231_14_gram7_run0 : Option (Grid 12) := box13231_14_gram7_run0Rows.map Grid.ofRows
private theorem box13231_14_gram7_run0_eq : (box13231_14_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174)) = box13231_14_gram7_run0 := by decide +kernel

private theorem box13231_14_gram7_run : box13231_14_gram3_right.bind (run row13231Orientation.signs 5 0xa3b476a46194ba749174) = box13231_14_gram7_run0 :=
  box13231_14_gram7_run0_eq

private def box13231_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram7_run0 0 0 3 4 (41618027536488) false).map Grid.toRows)
private def box13231_14_gram7_left : Option (Grid 12) := box13231_14_gram7_leftRows.map Grid.ofRows
private theorem box13231_14_gram7_left_eq : splitChild? row13231Orientation.signs box13231_14_gram7_run0 0 0 3 4 (41618027536488) false = box13231_14_gram7_left := by decide +kernel

private def box13231_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram7_run0 0 0 3 4 (41618027536488) true).map Grid.toRows)
private def box13231_14_gram7_right : Option (Grid 12) := box13231_14_gram7_rightRows.map Grid.ofRows
private theorem box13231_14_gram7_right_eq : splitChild? row13231Orientation.signs box13231_14_gram7_run0 0 0 3 4 (41618027536488) true = box13231_14_gram7_right := by decide +kernel

private def box13231_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram7_left.bind (run row13231Orientation.signs 32 0x605276a16170b3a7a3b465a454b3a5b7b3a7a3b4b3a7a3b4704350436052b3a7a3b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b38473754390414031))).map Grid.toRows)
private def box13231_14_gram8_run0 : Option (Grid 12) := box13231_14_gram8_run0Rows.map Grid.ofRows
private theorem box13231_14_gram8_run0_eq : (box13231_14_gram7_left.bind (run row13231Orientation.signs 32 0x605276a16170b3a7a3b465a454b3a5b7b3a7a3b4b3a7a3b4704350436052b3a7a3b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b38473754390414031)) = box13231_14_gram8_run0 := by decide +kernel

private def box13231_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram8_run0.bind (run row13231Orientation.signs 3 0x605276a16170))).map Grid.toRows)
private def box13231_14_gram8_run32 : Option (Grid 12) := box13231_14_gram8_run32Rows.map Grid.ofRows
private theorem box13231_14_gram8_run32_eq : (box13231_14_gram8_run0.bind (run row13231Orientation.signs 3 0x605276a16170)) = box13231_14_gram8_run32 := by decide +kernel

private theorem box13231_14_gram8_run : box13231_14_gram7_left.bind (run row13231Orientation.signs 35 0x605276a16170b3a7a3b465a454b3a5b7b3a7a3b4b3a7a3b4704350436052b3a7a3b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b38473754390414031) = box13231_14_gram8_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x605276a16170b3a7a3b465a454b3a5b7b3a7a3b4b3a7a3b4704350436052b3a7a3b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b38473754390414031 box13231_14_gram8_run0_eq (box13231_14_gram8_run32_eq)

private def box13231_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram8_run32 0 0 4 7 (-124739203965774) false).map Grid.toRows)
private def box13231_14_gram8_left : Option (Grid 12) := box13231_14_gram8_leftRows.map Grid.ofRows
private theorem box13231_14_gram8_left_eq : splitChild? row13231Orientation.signs box13231_14_gram8_run32 0 0 4 7 (-124739203965774) false = box13231_14_gram8_left := by decide +kernel

private def box13231_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram8_run32 0 0 4 7 (-124739203965774) true).map Grid.toRows)
private def box13231_14_gram8_right : Option (Grid 12) := box13231_14_gram8_rightRows.map Grid.ofRows
private theorem box13231_14_gram8_right_eq : splitChild? row13231Orientation.signs box13231_14_gram8_run32 0 0 4 7 (-124739203965774) true = box13231_14_gram8_right := by decide +kernel

private def box13231_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram8_left.bind (run row13231Orientation.signs 32 0x76a4769064909780609790b670969076b943b043605276a19071617060b9b3a790a6a9b4a3b4a0b4b6a465a4619454b371838143b04380435043605276a165a19071934161705120a5b7b3a7649775b45384ba74a974a3749374917454b38473754351437043504376a16170))).map Grid.toRows)
private def box13231_14_gram9_run0 : Option (Grid 12) := box13231_14_gram9_run0Rows.map Grid.ofRows
private theorem box13231_14_gram9_run0_eq : (box13231_14_gram8_left.bind (run row13231Orientation.signs 32 0x76a4769064909780609790b670969076b943b043605276a19071617060b9b3a790a6a9b4a3b4a0b4b6a465a4619454b371838143b04380435043605276a165a19071934161705120a5b7b3a7649775b45384ba74a974a3749374917454b38473754351437043504376a16170)) = box13231_14_gram9_run0 := by decide +kernel

private def box13231_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram9_run0.bind (run row13231Orientation.signs 22 0x76a4769064909780609790b670969076b943b043605276a19071617060b9b3a790a6a9b4a3b4a0b4b6a465a4))).map Grid.toRows)
private def box13231_14_gram9_run32 : Option (Grid 12) := box13231_14_gram9_run32Rows.map Grid.ofRows
private theorem box13231_14_gram9_run32_eq : (box13231_14_gram9_run0.bind (run row13231Orientation.signs 22 0x76a4769064909780609790b670969076b943b043605276a19071617060b9b3a790a6a9b4a3b4a0b4b6a465a4)) = box13231_14_gram9_run32 := by decide +kernel

private theorem box13231_14_gram9_run : box13231_14_gram8_left.bind (run row13231Orientation.signs 54 0x76a4769064909780609790b670969076b943b043605276a19071617060b9b3a790a6a9b4a3b4a0b4b6a465a4619454b371838143b04380435043605276a165a19071934161705120a5b7b3a7649775b45384ba74a974a3749374917454b38473754351437043504376a16170) = box13231_14_gram9_run32 :=
  run_from_eq row13231Orientation.signs 32 22 0x76a4769064909780609790b670969076b943b043605276a19071617060b9b3a790a6a9b4a3b4a0b4b6a465a4619454b371838143b04380435043605276a165a19071934161705120a5b7b3a7649775b45384ba74a974a3749374917454b38473754351437043504376a16170 box13231_14_gram9_run0_eq (box13231_14_gram9_run32_eq)

def box13231_14_gram9 : Tree 12 := .close 54 0x76a4769064909780609790b670969076b943b043605276a19071617060b9b3a790a6a9b4a3b4a0b4b6a465a4619454b371838143b04380435043605276a165a19071934161705120a5b7b3a7649775b45384ba74a974a3749374917454b38473754351437043504376a16170
private theorem box13231_14_gram9_checked : box13231_14_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram9_run (by decide +kernel)

private def box13231_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram8_right.bind (run row13231Orientation.signs 32 0x709676a460529071649097806470917090b690a6a0b4b6a465a454b3b943b04350436052a9b7a5b7b3a775b4a3b465a454b39071a5b7b3a775b4a3b49384ba74847375437043))).map Grid.toRows)
private def box13231_14_gram10_run0 : Option (Grid 12) := box13231_14_gram10_run0Rows.map Grid.ofRows
private theorem box13231_14_gram10_run0_eq : (box13231_14_gram8_right.bind (run row13231Orientation.signs 32 0x709676a460529071649097806470917090b690a6a0b4b6a465a454b3b943b04350436052a9b7a5b7b3a775b4a3b465a454b39071a5b7b3a775b4a3b49384ba74847375437043)) = box13231_14_gram10_run0 := by decide +kernel

private def box13231_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram10_run0.bind (run row13231Orientation.signs 3 0x709676a46052))).map Grid.toRows)
private def box13231_14_gram10_run32 : Option (Grid 12) := box13231_14_gram10_run32Rows.map Grid.ofRows
private theorem box13231_14_gram10_run32_eq : (box13231_14_gram10_run0.bind (run row13231Orientation.signs 3 0x709676a46052)) = box13231_14_gram10_run32 := by decide +kernel

private theorem box13231_14_gram10_run : box13231_14_gram8_right.bind (run row13231Orientation.signs 35 0x709676a460529071649097806470917090b690a6a0b4b6a465a454b3b943b04350436052a9b7a5b7b3a775b4a3b465a454b39071a5b7b3a775b4a3b49384ba74847375437043) = box13231_14_gram10_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x709676a460529071649097806470917090b690a6a0b4b6a465a454b3b943b04350436052a9b7a5b7b3a775b4a3b465a454b39071a5b7b3a775b4a3b49384ba74847375437043 box13231_14_gram10_run0_eq (box13231_14_gram10_run32_eq)

def box13231_14_gram10 : Tree 12 := .close 35 0x709676a460529071649097806470917090b690a6a0b4b6a465a454b3b943b04350436052a9b7a5b7b3a775b4a3b465a454b39071a5b7b3a775b4a3b49384ba74847375437043
private theorem box13231_14_gram10_checked : box13231_14_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram10_run (by decide +kernel)

def box13231_14_gram8 : Tree 12 := .split 35 0x605276a16170b3a7a3b465a454b3a5b7b3a7a3b4b3a7a3b4704350436052b3a7a3b465a454b370b3718375438143b0435043a5b7b3a7a584a374b05454b38473754390414031 4 7 (-124739203965774) box13231_14_gram9 box13231_14_gram10
private theorem box13231_14_gram8_checked : box13231_14_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram8_run box13231_14_gram8_left_eq box13231_14_gram8_right_eq box13231_14_gram9_checked box13231_14_gram10_checked

private def box13231_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram7_right.bind (run row13231Orientation.signs 12 0x51405143b1a7708454b37183814380435043847390414031))).map Grid.toRows)
private def box13231_14_gram11_run0 : Option (Grid 12) := box13231_14_gram11_run0Rows.map Grid.ofRows
private theorem box13231_14_gram11_run0_eq : (box13231_14_gram7_right.bind (run row13231Orientation.signs 12 0x51405143b1a7708454b37183814380435043847390414031)) = box13231_14_gram11_run0 := by decide +kernel

private theorem box13231_14_gram11_run : box13231_14_gram7_right.bind (run row13231Orientation.signs 12 0x51405143b1a7708454b37183814380435043847390414031) = box13231_14_gram11_run0 :=
  box13231_14_gram11_run0_eq

private def box13231_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram11_run0 0 0 4 7 (-124739203965774) false).map Grid.toRows)
private def box13231_14_gram11_left : Option (Grid 12) := box13231_14_gram11_leftRows.map Grid.ofRows
private theorem box13231_14_gram11_left_eq : splitChild? row13231Orientation.signs box13231_14_gram11_run0 0 0 4 7 (-124739203965774) false = box13231_14_gram11_left := by decide +kernel

private def box13231_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram11_run0 0 0 4 7 (-124739203965774) true).map Grid.toRows)
private def box13231_14_gram11_right : Option (Grid 12) := box13231_14_gram11_rightRows.map Grid.ofRows
private theorem box13231_14_gram11_right_eq : splitChild? row13231Orientation.signs box13231_14_gram11_run0 0 0 4 7 (-124739203965774) true = box13231_14_gram11_right := by decide +kernel

private def box13231_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram11_left.bind (run row13231Orientation.signs 31 0x86908640643060b990b66052907186b7b8a4b6a465a45084a5b354b371838143b0438043b3a763a76497a5b4a3b46394a584ba74a3749374917484737043))).map Grid.toRows)
private def box13231_14_gram12_run0 : Option (Grid 12) := box13231_14_gram12_run0Rows.map Grid.ofRows
private theorem box13231_14_gram12_run0_eq : (box13231_14_gram11_left.bind (run row13231Orientation.signs 31 0x86908640643060b990b66052907186b7b8a4b6a465a45084a5b354b371838143b0438043b3a763a76497a5b4a3b46394a584ba74a3749374917484737043)) = box13231_14_gram12_run0 := by decide +kernel

private theorem box13231_14_gram12_run : box13231_14_gram11_left.bind (run row13231Orientation.signs 31 0x86908640643060b990b66052907186b7b8a4b6a465a45084a5b354b371838143b0438043b3a763a76497a5b4a3b46394a584ba74a3749374917484737043) = box13231_14_gram12_run0 :=
  box13231_14_gram12_run0_eq

def box13231_14_gram12 : Tree 12 := .close 31 0x86908640643060b990b66052907186b7b8a4b6a465a45084a5b354b371838143b0438043b3a763a76497a5b4a3b46394a584ba74a3749374917484737043
private theorem box13231_14_gram12_checked : box13231_14_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram12_run (by decide +kernel)

private def box13231_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram11_right.bind (run row13231Orientation.signs 28 0x70969076605276a161706197a1b465a4a5b354b3b143605276a165a19071a5b7b3a7a3b4a1b46194ba74b374a374b1749174754371437043))).map Grid.toRows)
private def box13231_14_gram13_run0 : Option (Grid 12) := box13231_14_gram13_run0Rows.map Grid.ofRows
private theorem box13231_14_gram13_run0_eq : (box13231_14_gram11_right.bind (run row13231Orientation.signs 28 0x70969076605276a161706197a1b465a4a5b354b3b143605276a165a19071a5b7b3a7a3b4a1b46194ba74b374a374b1749174754371437043)) = box13231_14_gram13_run0 := by decide +kernel

private theorem box13231_14_gram13_run : box13231_14_gram11_right.bind (run row13231Orientation.signs 28 0x70969076605276a161706197a1b465a4a5b354b3b143605276a165a19071a5b7b3a7a3b4a1b46194ba74b374a374b1749174754371437043) = box13231_14_gram13_run0 :=
  box13231_14_gram13_run0_eq

def box13231_14_gram13 : Tree 12 := .close 28 0x70969076605276a161706197a1b465a4a5b354b3b143605276a165a19071a5b7b3a7a3b4a1b46194ba74b374a374b1749174754371437043
private theorem box13231_14_gram13_checked : box13231_14_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram13_run (by decide +kernel)

def box13231_14_gram11 : Tree 12 := .split 12 0x51405143b1a7708454b37183814380435043847390414031 4 7 (-124739203965774) box13231_14_gram12 box13231_14_gram13
private theorem box13231_14_gram11_checked : box13231_14_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram11_run box13231_14_gram11_left_eq box13231_14_gram11_right_eq box13231_14_gram12_checked box13231_14_gram13_checked

def box13231_14_gram7 : Tree 12 := .split 5 0xa3b476a46194ba749174 3 4 (41618027536488) box13231_14_gram8 box13231_14_gram11
private theorem box13231_14_gram7_checked : box13231_14_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram7_run box13231_14_gram7_left_eq box13231_14_gram7_right_eq box13231_14_gram8_checked box13231_14_gram11_checked

def box13231_14_gram3 : Tree 12 := .split 5 0xb05454b3748350434031 4 7 (-134668012979605) box13231_14_gram4 box13231_14_gram7
private theorem box13231_14_gram3_checked : box13231_14_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram3_run box13231_14_gram3_left_eq box13231_14_gram3_right_eq box13231_14_gram4_checked box13231_14_gram7_checked

private def box13231_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031))).map Grid.toRows)
private def box13231_14_gram14_run0 : Option (Grid 12) := box13231_14_gram14_run0Rows.map Grid.ofRows
private theorem box13231_14_gram14_run0_eq : (box13231_14_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031)) = box13231_14_gram14_run0 := by decide +kernel

private theorem box13231_14_gram14_run : box13231_14_gram2_right.bind (run row13231Orientation.signs 8 0x708380439374b0547483847350434031) = box13231_14_gram14_run0 :=
  box13231_14_gram14_run0_eq

private def box13231_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram14_run0 0 0 4 7 (-128077921888526) false).map Grid.toRows)
private def box13231_14_gram14_left : Option (Grid 12) := box13231_14_gram14_leftRows.map Grid.ofRows
private theorem box13231_14_gram14_left_eq : splitChild? row13231Orientation.signs box13231_14_gram14_run0 0 0 4 7 (-128077921888526) false = box13231_14_gram14_left := by decide +kernel

private def box13231_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram14_run0 0 0 4 7 (-128077921888526) true).map Grid.toRows)
private def box13231_14_gram14_right : Option (Grid 12) := box13231_14_gram14_rightRows.map Grid.ofRows
private theorem box13231_14_gram14_right_eq : splitChild? row13231Orientation.signs box13231_14_gram14_run0 0 0 4 7 (-128077921888526) true = box13231_14_gram14_right := by decide +kernel

private def box13231_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram14_left.bind (run row13231Orientation.signs 32 0x7096907660947084847380437043605276a165a19071403164806170864051a8a8b786b7438790b6a1b4518470845084ba74a5b354b3b8a3748371838473b1438143b04380437043605276a165a151a8a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a384ba7491748174907484737043))).map Grid.toRows)
private def box13231_14_gram15_run0 : Option (Grid 12) := box13231_14_gram15_run0Rows.map Grid.ofRows
private theorem box13231_14_gram15_run0_eq : (box13231_14_gram14_left.bind (run row13231Orientation.signs 32 0x7096907660947084847380437043605276a165a19071403164806170864051a8a8b786b7438790b6a1b4518470845084ba74a5b354b3b8a3748371838473b1438143b04380437043605276a165a151a8a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a384ba7491748174907484737043)) = box13231_14_gram15_run0 := by decide +kernel

private def box13231_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram15_run0.bind (run row13231Orientation.signs 32 0x7096907660947084847380437043605276a165a19071403164806170864051a8a8b786b7438790b6a1b4518470845084ba74a5b354b3b8a3748371838473b1438143b04380437043605276a165a151a8a8b7a3b7b387))).map Grid.toRows)
private def box13231_14_gram15_run32 : Option (Grid 12) := box13231_14_gram15_run32Rows.map Grid.ofRows
private theorem box13231_14_gram15_run32_eq : (box13231_14_gram15_run0.bind (run row13231Orientation.signs 32 0x7096907660947084847380437043605276a165a19071403164806170864051a8a8b786b7438790b6a1b4518470845084ba74a5b354b3b8a3748371838473b1438143b04380437043605276a165a151a8a8b7a3b7b387)) = box13231_14_gram15_run32 := by decide +kernel

private def box13231_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram15_run32.bind (run row13231Orientation.signs 11 0x7096907660947084847380437043605276a165a19071))).map Grid.toRows)
private def box13231_14_gram15_run64 : Option (Grid 12) := box13231_14_gram15_run64Rows.map Grid.ofRows
private theorem box13231_14_gram15_run64_eq : (box13231_14_gram15_run32.bind (run row13231Orientation.signs 11 0x7096907660947084847380437043605276a165a19071)) = box13231_14_gram15_run64 := by decide +kernel

private theorem box13231_14_gram15_run : box13231_14_gram14_left.bind (run row13231Orientation.signs 75 0x7096907660947084847380437043605276a165a19071403164806170864051a8a8b786b7438790b6a1b4518470845084ba74a5b354b3b8a3748371838473b1438143b04380437043605276a165a151a8a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a384ba7491748174907484737043) = box13231_14_gram15_run64 :=
  run_from_eq row13231Orientation.signs 32 43 0x7096907660947084847380437043605276a165a19071403164806170864051a8a8b786b7438790b6a1b4518470845084ba74a5b354b3b8a3748371838473b1438143b04380437043605276a165a151a8a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a384ba7491748174907484737043 box13231_14_gram15_run0_eq (run_from_eq row13231Orientation.signs 32 11 0x7096907660947084847380437043605276a165a19071403164806170864051a8a8b786b7438790b6a1b4518470845084ba74a5b354b3b8a3748371838473b1438143b04380437043605276a165a151a8a8b7a3b7b387 box13231_14_gram15_run32_eq (box13231_14_gram15_run64_eq))

def box13231_14_gram15 : Tree 12 := .close 75 0x7096907660947084847380437043605276a165a19071403164806170864051a8a8b786b7438790b6a1b4518470845084ba74a5b354b3b8a3748371838473b1438143b04380437043605276a165a151a8a8b7a3b7b3874387b187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a3748371838473814380435140b3a764974387a5b4a3b4a384ba7491748174907484737043
private theorem box13231_14_gram15_checked : box13231_14_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram15_run (by decide +kernel)

private def box13231_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174))).map Grid.toRows)
private def box13231_14_gram16_run0 : Option (Grid 12) := box13231_14_gram16_run0Rows.map Grid.ofRows
private theorem box13231_14_gram16_run0_eq : (box13231_14_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174)) = box13231_14_gram16_run0 := by decide +kernel

private theorem box13231_14_gram16_run : box13231_14_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174) = box13231_14_gram16_run0 :=
  box13231_14_gram16_run0_eq

private def box13231_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram16_run0 0 0 3 4 (67297358092044) false).map Grid.toRows)
private def box13231_14_gram16_left : Option (Grid 12) := box13231_14_gram16_leftRows.map Grid.ofRows
private theorem box13231_14_gram16_left_eq : splitChild? row13231Orientation.signs box13231_14_gram16_run0 0 0 3 4 (67297358092044) false = box13231_14_gram16_left := by decide +kernel

private def box13231_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_14_gram16_run0 0 0 3 4 (67297358092044) true).map Grid.toRows)
private def box13231_14_gram16_right : Option (Grid 12) := box13231_14_gram16_rightRows.map Grid.ofRows
private theorem box13231_14_gram16_right_eq : splitChild? row13231Orientation.signs box13231_14_gram16_run0 0 0 3 4 (67297358092044) true = box13231_14_gram16_right := by decide +kernel

private def box13231_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram16_left.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b14063b963a7a3b4b8a49384b374b07454b38473b0438043704390414031))).map Grid.toRows)
private def box13231_14_gram17_run0 : Option (Grid 12) := box13231_14_gram17_run0Rows.map Grid.ofRows
private theorem box13231_14_gram17_run0_eq : (box13231_14_gram16_left.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b14063b963a7a3b4b8a49384b374b07454b38473b0438043704390414031)) = box13231_14_gram17_run0 := by decide +kernel

private def box13231_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram17_run0.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043))).map Grid.toRows)
private def box13231_14_gram17_run32 : Option (Grid 12) := box13231_14_gram17_run32Rows.map Grid.ofRows
private theorem box13231_14_gram17_run32_eq : (box13231_14_gram17_run0.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043)) = box13231_14_gram17_run32 := by decide +kernel

private def box13231_14_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram17_run32.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b7))).map Grid.toRows)
private def box13231_14_gram17_run64 : Option (Grid 12) := box13231_14_gram17_run64Rows.map Grid.ofRows
private theorem box13231_14_gram17_run64_eq : (box13231_14_gram17_run32.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b7)) = box13231_14_gram17_run64 := by decide +kernel

private def box13231_14_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram17_run64.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b350436052))).map Grid.toRows)
private def box13231_14_gram17_run96 : Option (Grid 12) := box13231_14_gram17_run96Rows.map Grid.ofRows
private theorem box13231_14_gram17_run96_eq : (box13231_14_gram17_run64.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b350436052)) = box13231_14_gram17_run96 := by decide +kernel

private def box13231_14_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram17_run96.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a384))).map Grid.toRows)
private def box13231_14_gram17_run128 : Option (Grid 12) := box13231_14_gram17_run128Rows.map Grid.ofRows
private theorem box13231_14_gram17_run128_eq : (box13231_14_gram17_run96.bind (run row13231Orientation.signs 32 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a384)) = box13231_14_gram17_run128 := by decide +kernel

private def box13231_14_gram17_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram17_run128.bind (run row13231Orientation.signs 13 0x805454b35062603184906180864063406398609886b76197b387))).map Grid.toRows)
private def box13231_14_gram17_run160 : Option (Grid 12) := box13231_14_gram17_run160Rows.map Grid.ofRows
private theorem box13231_14_gram17_run160_eq : (box13231_14_gram17_run128.bind (run row13231Orientation.signs 13 0x805454b35062603184906180864063406398609886b76197b387)) = box13231_14_gram17_run160 := by decide +kernel

private theorem box13231_14_gram17_run : box13231_14_gram16_left.bind (run row13231Orientation.signs 173 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b14063b963a7a3b4b8a49384b374b07454b38473b0438043704390414031) = box13231_14_gram17_run160 :=
  run_from_eq row13231Orientation.signs 32 141 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b14063b963a7a3b4b8a49384b374b07454b38473b0438043704390414031 box13231_14_gram17_run0_eq (run_from_eq row13231Orientation.signs 32 109 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043 box13231_14_gram17_run32_eq (run_from_eq row13231Orientation.signs 32 77 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b7 box13231_14_gram17_run64_eq (run_from_eq row13231Orientation.signs 32 45 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b350436052 box13231_14_gram17_run96_eq (run_from_eq row13231Orientation.signs 32 13 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a384 box13231_14_gram17_run128_eq (box13231_14_gram17_run160_eq)))))

def box13231_14_gram17 : Tree 12 := .close 173 0x805454b35062603184906180864063406398609886b76197b3879076b8a4b6a493845384508465b354b37183b84381439043605286a176a163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a4a3849384508465b354b37183b843b143814390438043605286a176a1607163a08490648061709340a8b786b763a76197b3879076a3b4b8a4a384938465b35043605286a176a1607163a084906170619790b690a6a1b465b354b3b1435043605276a1a97163a0617063a76197b387a38465b354b35043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a163a06170b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b17465b354b371838143b043904380435043b840b14063b963a7a3b4b8a49384b374b07454b38473b0438043704390414031
private theorem box13231_14_gram17_checked : box13231_14_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_14_gram17_run (by decide +kernel)

private def box13231_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram16_right.bind (run row13231Orientation.signs 32 0x8064605286906490648090b6b6a46094508465b3605263b0648065b354b3b043605286a163a06170a8b786b763a7b387a3b4a1b4b8a4a384508465b354b3b143605276a1b84063b9a8b763a7b387a1b46094a384b07465b371837083b1438143904380435043b840b14063b9a8b763a7a0b4b8a4a38493849374b074907454b370838473b0438043704390414031))).map Grid.toRows)
private def box13231_14_gram18_run0 : Option (Grid 12) := box13231_14_gram18_run0Rows.map Grid.ofRows
private theorem box13231_14_gram18_run0_eq : (box13231_14_gram16_right.bind (run row13231Orientation.signs 32 0x8064605286906490648090b6b6a46094508465b3605263b0648065b354b3b043605286a163a06170a8b786b763a7b387a3b4a1b4b8a4a384508465b354b3b143605276a1b84063b9a8b763a7b387a1b46094a384b07465b371837083b1438143904380435043b840b14063b9a8b763a7a0b4b8a4a38493849374b074907454b370838473b0438043704390414031)) = box13231_14_gram18_run0 := by decide +kernel

private def box13231_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram18_run0.bind (run row13231Orientation.signs 32 0x8064605286906490648090b6b6a46094508465b3605263b0648065b354b3b043605286a163a06170a8b786b763a7b387a3b4a1b4b8a4a384508465b354b3b143605276a1b84063b9a8b763a7b387))).map Grid.toRows)
private def box13231_14_gram18_run32 : Option (Grid 12) := box13231_14_gram18_run32Rows.map Grid.ofRows
private theorem box13231_14_gram18_run32_eq : (box13231_14_gram18_run0.bind (run row13231Orientation.signs 32 0x8064605286906490648090b6b6a46094508465b3605263b0648065b354b3b043605286a163a06170a8b786b763a7b387a3b4a1b4b8a4a384508465b354b3b143605276a1b84063b9a8b763a7b387)) = box13231_14_gram18_run32 := by decide +kernel

private def box13231_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_14_gram18_run32.bind (run row13231Orientation.signs 7 0x8064605286906490648090b6b6a4))).map Grid.toRows)
private def box13231_14_gram18_run64 : Option (Grid 12) := box13231_14_gram18_run64Rows.map Grid.ofRows
private theorem box13231_14_gram18_run64_eq : (box13231_14_gram18_run32.bind (run row13231Orientation.signs 7 0x8064605286906490648090b6b6a4)) = box13231_14_gram18_run64 := by decide +kernel

private theorem box13231_14_gram18_run : box13231_14_gram16_right.bind (run row13231Orientation.signs 71 0x8064605286906490648090b6b6a46094508465b3605263b0648065b354b3b043605286a163a06170a8b786b763a7b387a3b4a1b4b8a4a384508465b354b3b143605276a1b84063b9a8b763a7b387a1b46094a384b07465b371837083b1438143904380435043b840b14063b9a8b763a7a0b4b8a4a38493849374b074907454b370838473b0438043704390414031) = box13231_14_gram18_run64 :=
  run_from_eq row13231Orientation.signs 32 39 0x8064605286906490648090b6b6a46094508465b3605263b0648065b354b3b043605286a163a06170a8b786b763a7b387a3b4a1b4b8a4a384508465b354b3b143605276a1b84063b9a8b763a7b387a1b46094a384b07465b371837083b1438143904380435043b840b14063b9a8b763a7a0b4b8a4a38493849374b074907454b370838473b0438043704390414031 box13231_14_gram18_run0_eq (run_from_eq row13231Orientation.signs 32 7 0x8064605286906490648090b6b6a46094508465b3605263b0648065b354b3b043605286a163a06170a8b786b763a7b387a3b4a1b4b8a4a384508465b354b3b143605276a1b84063b9a8b763a7b387 box13231_14_gram18_run32_eq (box13231_14_gram18_run64_eq))

def box13231_14_gram18 : Tree 12 := .close 71 0x8064605286906490648090b6b6a46094508465b3605263b0648065b354b3b043605286a163a06170a8b786b763a7b387a3b4a1b4b8a4a384508465b354b3b143605276a1b84063b9a8b763a7b387a1b46094a384b07465b371837083b1438143904380435043b840b14063b9a8b763a7a0b4b8a4a38493849374b074907454b370838473b0438043704390414031
private theorem box13231_14_gram18_checked : box13231_14_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_14_gram18_run (by decide +kernel)

def box13231_14_gram16 : Tree 12 := .split 6 0xb6a476a46194ba74a9749174 3 4 (67297358092044) box13231_14_gram17 box13231_14_gram18
private theorem box13231_14_gram16_checked : box13231_14_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram16_run box13231_14_gram16_left_eq box13231_14_gram16_right_eq box13231_14_gram17_checked box13231_14_gram18_checked

def box13231_14_gram14 : Tree 12 := .split 8 0x708380439374b0547483847350434031 4 7 (-128077921888526) box13231_14_gram15 box13231_14_gram16
private theorem box13231_14_gram14_checked : box13231_14_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_14_gram14_run box13231_14_gram14_left_eq box13231_14_gram14_right_eq box13231_14_gram15_checked box13231_14_gram16_checked

def box13231_14_gram2 : Tree 12 := .split 1 0x54b3 3 4 (54457692814266) box13231_14_gram3 box13231_14_gram14
theorem box13231_14_gram2_checked : box13231_14_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_14_gram2_run box13231_14_gram2_left_eq box13231_14_gram2_right_eq box13231_14_gram3_checked box13231_14_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
