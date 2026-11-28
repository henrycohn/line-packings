module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box15.Bounds

/-! # Gram checks for row 13231 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775849374))).map Grid.toRows)
private def box13231_15_gram1_run0 : Option (Grid 12) := box13231_15_gram1_run0Rows.map Grid.ofRows
private theorem box13231_15_gram1_run0_eq : (box13231_15_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775849374)) = box13231_15_gram1_run0 := by decide +kernel

private theorem box13231_15_gram1_run : box13231_15_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775849374) = box13231_15_gram1_run0 :=
  box13231_15_gram1_run0_eq

private def box13231_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram1_run0 0 0 3 4 (80677111765089) false).map Grid.toRows)
private def box13231_15_gram1_left : Option (Grid 12) := box13231_15_gram1_leftRows.map Grid.ofRows
private theorem box13231_15_gram1_left_eq : splitChild? row13231Orientation.signs box13231_15_gram1_run0 0 0 3 4 (80677111765089) false = box13231_15_gram1_left := by decide +kernel

private def box13231_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram1_run0 0 0 3 4 (80677111765089) true).map Grid.toRows)
private def box13231_15_gram1_right : Option (Grid 12) := box13231_15_gram1_rightRows.map Grid.ofRows
private theorem box13231_15_gram1_right_eq : splitChild? row13231Orientation.signs box13231_15_gram1_run0 0 0 3 4 (80677111765089) true = box13231_15_gram1_right := by decide +kernel

private def box13231_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram1_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_15_gram2_run0 : Option (Grid 12) := box13231_15_gram2_run0Rows.map Grid.ofRows
private theorem box13231_15_gram2_run0_eq : (box13231_15_gram1_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_15_gram2_run0 := by decide +kernel

private theorem box13231_15_gram2_run : box13231_15_gram1_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_15_gram2_run0 :=
  box13231_15_gram2_run0_eq

private def box13231_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram2_run0 0 0 3 4 (55276741859345) false).map Grid.toRows)
private def box13231_15_gram2_left : Option (Grid 12) := box13231_15_gram2_leftRows.map Grid.ofRows
private theorem box13231_15_gram2_left_eq : splitChild? row13231Orientation.signs box13231_15_gram2_run0 0 0 3 4 (55276741859345) false = box13231_15_gram2_left := by decide +kernel

private def box13231_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram2_run0 0 0 3 4 (55276741859345) true).map Grid.toRows)
private def box13231_15_gram2_right : Option (Grid 12) := box13231_15_gram2_rightRows.map Grid.ofRows
private theorem box13231_15_gram2_right_eq : splitChild? row13231Orientation.signs box13231_15_gram2_run0 0 0 3 4 (55276741859345) true = box13231_15_gram2_right := by decide +kernel

private def box13231_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram2_left.bind (run row13231Orientation.signs 6 0xb05454b374838473a0414031))).map Grid.toRows)
private def box13231_15_gram3_run0 : Option (Grid 12) := box13231_15_gram3_run0Rows.map Grid.ofRows
private theorem box13231_15_gram3_run0_eq : (box13231_15_gram2_left.bind (run row13231Orientation.signs 6 0xb05454b374838473a0414031)) = box13231_15_gram3_run0 := by decide +kernel

private theorem box13231_15_gram3_run : box13231_15_gram2_left.bind (run row13231Orientation.signs 6 0xb05454b374838473a0414031) = box13231_15_gram3_run0 :=
  box13231_15_gram3_run0_eq

private def box13231_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram3_run0 0 0 4 7 (-133707817315898) false).map Grid.toRows)
private def box13231_15_gram3_left : Option (Grid 12) := box13231_15_gram3_leftRows.map Grid.ofRows
private theorem box13231_15_gram3_left_eq : splitChild? row13231Orientation.signs box13231_15_gram3_run0 0 0 4 7 (-133707817315898) false = box13231_15_gram3_left := by decide +kernel

private def box13231_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram3_run0 0 0 4 7 (-133707817315898) true).map Grid.toRows)
private def box13231_15_gram3_right : Option (Grid 12) := box13231_15_gram3_rightRows.map Grid.ofRows
private theorem box13231_15_gram3_right_eq : splitChild? row13231Orientation.signs box13231_15_gram3_run0 0 0 4 7 (-133707817315898) true = box13231_15_gram3_right := by decide +kernel

private def box13231_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram3_left.bind (run row13231Orientation.signs 16 0xb387b843b387b843b0a8b3876194a084b8436497b8a4ba749374917481748473))).map Grid.toRows)
private def box13231_15_gram4_run0 : Option (Grid 12) := box13231_15_gram4_run0Rows.map Grid.ofRows
private theorem box13231_15_gram4_run0_eq : (box13231_15_gram3_left.bind (run row13231Orientation.signs 16 0xb387b843b387b843b0a8b3876194a084b8436497b8a4ba749374917481748473)) = box13231_15_gram4_run0 := by decide +kernel

private theorem box13231_15_gram4_run : box13231_15_gram3_left.bind (run row13231Orientation.signs 16 0xb387b843b387b843b0a8b3876194a084b8436497b8a4ba749374917481748473) = box13231_15_gram4_run0 :=
  box13231_15_gram4_run0_eq

private def box13231_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram4_run0 0 0 3 4 (42576556906473) false).map Grid.toRows)
private def box13231_15_gram4_left : Option (Grid 12) := box13231_15_gram4_leftRows.map Grid.ofRows
private theorem box13231_15_gram4_left_eq : splitChild? row13231Orientation.signs box13231_15_gram4_run0 0 0 3 4 (42576556906473) false = box13231_15_gram4_left := by decide +kernel

private def box13231_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram4_run0 0 0 3 4 (42576556906473) true).map Grid.toRows)
private def box13231_15_gram4_right : Option (Grid 12) := box13231_15_gram4_rightRows.map Grid.ofRows
private theorem box13231_15_gram4_right_eq : splitChild? row13231Orientation.signs box13231_15_gram4_run0 0 0 3 4 (42576556906473) true = box13231_15_gram4_right := by decide +kernel

private def box13231_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram4_left.bind (run row13231Orientation.signs 32 0x807686a476a4608470b3605286907690649090b6b09665a4a5b354b3b943b04350436052b38765a453847084a5b354b3b84380435043903186b7a5b7b387a3b4b8a4b6a4a584a3845384ba7454b3978374838473b84393414031))).map Grid.toRows)
private def box13231_15_gram5_run0 : Option (Grid 12) := box13231_15_gram5_run0Rows.map Grid.ofRows
private theorem box13231_15_gram5_run0_eq : (box13231_15_gram4_left.bind (run row13231Orientation.signs 32 0x807686a476a4608470b3605286907690649090b6b09665a4a5b354b3b943b04350436052b38765a453847084a5b354b3b84380435043903186b7a5b7b387a3b4b8a4b6a4a584a3845384ba7454b3978374838473b84393414031)) = box13231_15_gram5_run0 := by decide +kernel

private def box13231_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram5_run0.bind (run row13231Orientation.signs 13 0x807686a476a4608470b3605286907690649090b6b09665a4a5b3))).map Grid.toRows)
private def box13231_15_gram5_run32 : Option (Grid 12) := box13231_15_gram5_run32Rows.map Grid.ofRows
private theorem box13231_15_gram5_run32_eq : (box13231_15_gram5_run0.bind (run row13231Orientation.signs 13 0x807686a476a4608470b3605286907690649090b6b09665a4a5b3)) = box13231_15_gram5_run32 := by decide +kernel

private theorem box13231_15_gram5_run : box13231_15_gram4_left.bind (run row13231Orientation.signs 45 0x807686a476a4608470b3605286907690649090b6b09665a4a5b354b3b943b04350436052b38765a453847084a5b354b3b84380435043903186b7a5b7b387a3b4b8a4b6a4a584a3845384ba7454b3978374838473b84393414031) = box13231_15_gram5_run32 :=
  run_from_eq row13231Orientation.signs 32 13 0x807686a476a4608470b3605286907690649090b6b09665a4a5b354b3b943b04350436052b38765a453847084a5b354b3b84380435043903186b7a5b7b387a3b4b8a4b6a4a584a3845384ba7454b3978374838473b84393414031 box13231_15_gram5_run0_eq (box13231_15_gram5_run32_eq)

def box13231_15_gram5 : Tree 12 := .close 45 0x807686a476a4608470b3605286907690649090b6b09665a4a5b354b3b943b04350436052b38765a453847084a5b354b3b84380435043903186b7a5b7b387a3b4b8a4b6a4a584a3845384ba7454b3978374838473b84393414031
private theorem box13231_15_gram5_checked : box13231_15_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram5_run (by decide +kernel)

private def box13231_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram4_right.bind (run row13231Orientation.signs 32 0xb960b650652090b6b0966094b043605265a19031514051a8a8b7a5b7b3a7b387b6a4a58475849384a1845084ba74b874a874a374937454b3748384738143804350434031))).map Grid.toRows)
private def box13231_15_gram6_run0 : Option (Grid 12) := box13231_15_gram6_run0Rows.map Grid.ofRows
private theorem box13231_15_gram6_run0_eq : (box13231_15_gram4_right.bind (run row13231Orientation.signs 32 0xb960b650652090b6b0966094b043605265a19031514051a8a8b7a5b7b3a7b387b6a4a58475849384a1845084ba74b874a874a374937454b3748384738143804350434031)) = box13231_15_gram6_run0 := by decide +kernel

private def box13231_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram6_run0.bind (run row13231Orientation.signs 2 0xb960b650))).map Grid.toRows)
private def box13231_15_gram6_run32 : Option (Grid 12) := box13231_15_gram6_run32Rows.map Grid.ofRows
private theorem box13231_15_gram6_run32_eq : (box13231_15_gram6_run0.bind (run row13231Orientation.signs 2 0xb960b650)) = box13231_15_gram6_run32 := by decide +kernel

private theorem box13231_15_gram6_run : box13231_15_gram4_right.bind (run row13231Orientation.signs 34 0xb960b650652090b6b0966094b043605265a19031514051a8a8b7a5b7b3a7b387b6a4a58475849384a1845084ba74b874a874a374937454b3748384738143804350434031) = box13231_15_gram6_run32 :=
  run_from_eq row13231Orientation.signs 32 2 0xb960b650652090b6b0966094b043605265a19031514051a8a8b7a5b7b3a7b387b6a4a58475849384a1845084ba74b874a874a374937454b3748384738143804350434031 box13231_15_gram6_run0_eq (box13231_15_gram6_run32_eq)

def box13231_15_gram6 : Tree 12 := .close 34 0xb960b650652090b6b0966094b043605265a19031514051a8a8b7a5b7b3a7b387b6a4a58475849384a1845084ba74b874a874a374937454b3748384738143804350434031
private theorem box13231_15_gram6_checked : box13231_15_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram6_run (by decide +kernel)

def box13231_15_gram4 : Tree 12 := .split 16 0xb387b843b387b843b0a8b3876194a084b8436497b8a4ba749374917481748473 3 4 (42576556906473) box13231_15_gram5 box13231_15_gram6
private theorem box13231_15_gram4_checked : box13231_15_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram4_run box13231_15_gram4_left_eq box13231_15_gram4_right_eq box13231_15_gram5_checked box13231_15_gram6_checked

private def box13231_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram3_right.bind (run row13231Orientation.signs 4 0x76a46194ba749174))).map Grid.toRows)
private def box13231_15_gram7_run0 : Option (Grid 12) := box13231_15_gram7_run0Rows.map Grid.ofRows
private theorem box13231_15_gram7_run0_eq : (box13231_15_gram3_right.bind (run row13231Orientation.signs 4 0x76a46194ba749174)) = box13231_15_gram7_run0 := by decide +kernel

private theorem box13231_15_gram7_run : box13231_15_gram3_right.bind (run row13231Orientation.signs 4 0x76a46194ba749174) = box13231_15_gram7_run0 :=
  box13231_15_gram7_run0_eq

private def box13231_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram7_run0 0 0 3 4 (42576556906473) false).map Grid.toRows)
private def box13231_15_gram7_left : Option (Grid 12) := box13231_15_gram7_leftRows.map Grid.ofRows
private theorem box13231_15_gram7_left_eq : splitChild? row13231Orientation.signs box13231_15_gram7_run0 0 0 3 4 (42576556906473) false = box13231_15_gram7_left := by decide +kernel

private def box13231_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram7_run0 0 0 3 4 (42576556906473) true).map Grid.toRows)
private def box13231_15_gram7_right : Option (Grid 12) := box13231_15_gram7_rightRows.map Grid.ofRows
private theorem box13231_15_gram7_right_eq : splitChild? row13231Orientation.signs box13231_15_gram7_run0 0 0 3 4 (42576556906473) true = box13231_15_gram7_right := by decide +kernel

private def box13231_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram7_left.bind (run row13231Orientation.signs 23 0x65a454b3b3a7a3b4a5b7b3a7a3b470b371838143b0435043b3a7a3b4a584b374b05454b384737543504390414031))).map Grid.toRows)
private def box13231_15_gram8_run0 : Option (Grid 12) := box13231_15_gram8_run0Rows.map Grid.ofRows
private theorem box13231_15_gram8_run0_eq : (box13231_15_gram7_left.bind (run row13231Orientation.signs 23 0x65a454b3b3a7a3b4a5b7b3a7a3b470b371838143b0435043b3a7a3b4a584b374b05454b384737543504390414031)) = box13231_15_gram8_run0 := by decide +kernel

private theorem box13231_15_gram8_run : box13231_15_gram7_left.bind (run row13231Orientation.signs 23 0x65a454b3b3a7a3b4a5b7b3a7a3b470b371838143b0435043b3a7a3b4a584b374b05454b384737543504390414031) = box13231_15_gram8_run0 :=
  box13231_15_gram8_run0_eq

private def box13231_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram8_run0 0 0 4 7 (-124049430875528) false).map Grid.toRows)
private def box13231_15_gram8_left : Option (Grid 12) := box13231_15_gram8_leftRows.map Grid.ofRows
private theorem box13231_15_gram8_left_eq : splitChild? row13231Orientation.signs box13231_15_gram8_run0 0 0 4 7 (-124049430875528) false = box13231_15_gram8_left := by decide +kernel

private def box13231_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram8_run0 0 0 4 7 (-124049430875528) true).map Grid.toRows)
private def box13231_15_gram8_right : Option (Grid 12) := box13231_15_gram8_rightRows.map Grid.ofRows
private theorem box13231_15_gram8_right_eq : splitChild? row13231Orientation.signs box13231_15_gram8_run0 0 0 4 7 (-124049430875528) true = box13231_15_gram8_right := by decide +kernel

private def box13231_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram8_left.bind (run row13231Orientation.signs 32 0x70a6a086a873607186907690978060b986b790b69076b843605276a1907160716170a3b4a0b4b6a465a4619454b371838143b0438043605276a165a161705120a5b7b3a7649775b4a584ba74a374917484735143704350436052))).map Grid.toRows)
private def box13231_15_gram9_run0 : Option (Grid 12) := box13231_15_gram9_run0Rows.map Grid.ofRows
private theorem box13231_15_gram9_run0_eq : (box13231_15_gram8_left.bind (run row13231Orientation.signs 32 0x70a6a086a873607186907690978060b986b790b69076b843605276a1907160716170a3b4a0b4b6a465a4619454b371838143b0438043605276a165a161705120a5b7b3a7649775b4a584ba74a374917484735143704350436052)) = box13231_15_gram9_run0 := by decide +kernel

private def box13231_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram9_run0.bind (run row13231Orientation.signs 13 0x70a6a086a873607186907690978060b986b790b69076b8436052))).map Grid.toRows)
private def box13231_15_gram9_run32 : Option (Grid 12) := box13231_15_gram9_run32Rows.map Grid.ofRows
private theorem box13231_15_gram9_run32_eq : (box13231_15_gram9_run0.bind (run row13231Orientation.signs 13 0x70a6a086a873607186907690978060b986b790b69076b8436052)) = box13231_15_gram9_run32 := by decide +kernel

private theorem box13231_15_gram9_run : box13231_15_gram8_left.bind (run row13231Orientation.signs 45 0x70a6a086a873607186907690978060b986b790b69076b843605276a1907160716170a3b4a0b4b6a465a4619454b371838143b0438043605276a165a161705120a5b7b3a7649775b4a584ba74a374917484735143704350436052) = box13231_15_gram9_run32 :=
  run_from_eq row13231Orientation.signs 32 13 0x70a6a086a873607186907690978060b986b790b69076b843605276a1907160716170a3b4a0b4b6a465a4619454b371838143b0438043605276a165a161705120a5b7b3a7649775b4a584ba74a374917484735143704350436052 box13231_15_gram9_run0_eq (box13231_15_gram9_run32_eq)

def box13231_15_gram9 : Tree 12 := .close 45 0x70a6a086a873607186907690978060b986b790b69076b843605276a1907160716170a3b4a0b4b6a465a4619454b371838143b0438043605276a165a161705120a5b7b3a7649775b4a584ba74a374917484735143704350436052
private theorem box13231_15_gram9_checked : box13231_15_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram9_run (by decide +kernel)

private def box13231_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram8_right.bind (run row13231Orientation.signs 32 0x709676a46052907164909780917064a790b6b6a465a4605276a190717690978064709170617060b990b690a6a1b4a0b465a454b3b943b143b0435043605276a16170a9b7a5b7b3a775b4a3b465a4a5b354b38043504360529071a5b7b3a7a3b4b6a465a4a5849384ba74a374847375437043))).map Grid.toRows)
private def box13231_15_gram10_run0 : Option (Grid 12) := box13231_15_gram10_run0Rows.map Grid.ofRows
private theorem box13231_15_gram10_run0_eq : (box13231_15_gram8_right.bind (run row13231Orientation.signs 32 0x709676a46052907164909780917064a790b6b6a465a4605276a190717690978064709170617060b990b690a6a1b4a0b465a454b3b943b143b0435043605276a16170a9b7a5b7b3a775b4a3b465a4a5b354b38043504360529071a5b7b3a7a3b4b6a465a4a5849384ba74a374847375437043)) = box13231_15_gram10_run0 := by decide +kernel

private def box13231_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram10_run0.bind (run row13231Orientation.signs 25 0x709676a46052907164909780917064a790b6b6a465a4605276a190717690978064709170617060b990b690a6a1b4a0b465a4))).map Grid.toRows)
private def box13231_15_gram10_run32 : Option (Grid 12) := box13231_15_gram10_run32Rows.map Grid.ofRows
private theorem box13231_15_gram10_run32_eq : (box13231_15_gram10_run0.bind (run row13231Orientation.signs 25 0x709676a46052907164909780917064a790b6b6a465a4605276a190717690978064709170617060b990b690a6a1b4a0b465a4)) = box13231_15_gram10_run32 := by decide +kernel

private theorem box13231_15_gram10_run : box13231_15_gram8_right.bind (run row13231Orientation.signs 57 0x709676a46052907164909780917064a790b6b6a465a4605276a190717690978064709170617060b990b690a6a1b4a0b465a454b3b943b143b0435043605276a16170a9b7a5b7b3a775b4a3b465a4a5b354b38043504360529071a5b7b3a7a3b4b6a465a4a5849384ba74a374847375437043) = box13231_15_gram10_run32 :=
  run_from_eq row13231Orientation.signs 32 25 0x709676a46052907164909780917064a790b6b6a465a4605276a190717690978064709170617060b990b690a6a1b4a0b465a454b3b943b143b0435043605276a16170a9b7a5b7b3a775b4a3b465a4a5b354b38043504360529071a5b7b3a7a3b4b6a465a4a5849384ba74a374847375437043 box13231_15_gram10_run0_eq (box13231_15_gram10_run32_eq)

def box13231_15_gram10 : Tree 12 := .close 57 0x709676a46052907164909780917064a790b6b6a465a4605276a190717690978064709170617060b990b690a6a1b4a0b465a454b3b943b143b0435043605276a16170a9b7a5b7b3a775b4a3b465a4a5b354b38043504360529071a5b7b3a7a3b4b6a465a4a5849384ba74a374847375437043
private theorem box13231_15_gram10_checked : box13231_15_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram10_run (by decide +kernel)

def box13231_15_gram8 : Tree 12 := .split 23 0x65a454b3b3a7a3b4a5b7b3a7a3b470b371838143b0435043b3a7a3b4a584b374b05454b384737543504390414031 4 7 (-124049430875528) box13231_15_gram9 box13231_15_gram10
private theorem box13231_15_gram8_checked : box13231_15_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram8_run box13231_15_gram8_left_eq box13231_15_gram8_right_eq box13231_15_gram9_checked box13231_15_gram10_checked

private def box13231_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram7_right.bind (run row13231Orientation.signs 14 0x514051435043b1a754b371838143a3b47084b3748473804390414031))).map Grid.toRows)
private def box13231_15_gram11_run0 : Option (Grid 12) := box13231_15_gram11_run0Rows.map Grid.ofRows
private theorem box13231_15_gram11_run0_eq : (box13231_15_gram7_right.bind (run row13231Orientation.signs 14 0x514051435043b1a754b371838143a3b47084b3748473804390414031)) = box13231_15_gram11_run0 := by decide +kernel

private theorem box13231_15_gram11_run : box13231_15_gram7_right.bind (run row13231Orientation.signs 14 0x514051435043b1a754b371838143a3b47084b3748473804390414031) = box13231_15_gram11_run0 :=
  box13231_15_gram11_run0_eq

private def box13231_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram11_run0 0 0 4 7 (-124049430875528) false).map Grid.toRows)
private def box13231_15_gram11_left : Option (Grid 12) := box13231_15_gram11_leftRows.map Grid.ofRows
private theorem box13231_15_gram11_left_eq : splitChild? row13231Orientation.signs box13231_15_gram11_run0 0 0 4 7 (-124049430875528) false = box13231_15_gram11_left := by decide +kernel

private def box13231_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram11_run0 0 0 4 7 (-124049430875528) true).map Grid.toRows)
private def box13231_15_gram11_right : Option (Grid 12) := box13231_15_gram11_rightRows.map Grid.ofRows
private theorem box13231_15_gram11_right_eq : splitChild? row13231Orientation.signs box13231_15_gram11_run0 0 0 4 7 (-124049430875528) true = box13231_15_gram11_right := by decide +kernel

private def box13231_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram11_left.bind (run row13231Orientation.signs 32 0x807686a476a46084804386908490649064809076605276a1907186b7a1b4b8a4b6a465a4619460945084b174a5b354b37183814380439071b3a7b1a76497a5b4a3b4a584ba74a374917484737043))).map Grid.toRows)
private def box13231_15_gram12_run0 : Option (Grid 12) := box13231_15_gram12_run0Rows.map Grid.ofRows
private theorem box13231_15_gram12_run0_eq : (box13231_15_gram11_left.bind (run row13231Orientation.signs 32 0x807686a476a46084804386908490649064809076605276a1907186b7a1b4b8a4b6a465a4619460945084b174a5b354b37183814380439071b3a7b1a76497a5b4a3b4a584ba74a374917484737043)) = box13231_15_gram12_run0 := by decide +kernel

private def box13231_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram12_run0.bind (run row13231Orientation.signs 7 0x807686a476a46084804386908490))).map Grid.toRows)
private def box13231_15_gram12_run32 : Option (Grid 12) := box13231_15_gram12_run32Rows.map Grid.ofRows
private theorem box13231_15_gram12_run32_eq : (box13231_15_gram12_run0.bind (run row13231Orientation.signs 7 0x807686a476a46084804386908490)) = box13231_15_gram12_run32 := by decide +kernel

private theorem box13231_15_gram12_run : box13231_15_gram11_left.bind (run row13231Orientation.signs 39 0x807686a476a46084804386908490649064809076605276a1907186b7a1b4b8a4b6a465a4619460945084b174a5b354b37183814380439071b3a7b1a76497a5b4a3b4a584ba74a374917484737043) = box13231_15_gram12_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0x807686a476a46084804386908490649064809076605276a1907186b7a1b4b8a4b6a465a4619460945084b174a5b354b37183814380439071b3a7b1a76497a5b4a3b4a584ba74a374917484737043 box13231_15_gram12_run0_eq (box13231_15_gram12_run32_eq)

def box13231_15_gram12 : Tree 12 := .close 39 0x807686a476a46084804386908490649064809076605276a1907186b7a1b4b8a4b6a465a4619460945084b174a5b354b37183814380439071b3a7b1a76497a5b4a3b4a584ba74a374917484737043
private theorem box13231_15_gram12_checked : box13231_15_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram12_run (by decide +kernel)

private def box13231_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram11_right.bind (run row13231Orientation.signs 28 0x76106197609770969076605276a16170a1b465a4a5b354b3b143605276a165a19071a5b7b3a7a3b4a1b4ba74b374a374b174754371437043))).map Grid.toRows)
private def box13231_15_gram13_run0 : Option (Grid 12) := box13231_15_gram13_run0Rows.map Grid.ofRows
private theorem box13231_15_gram13_run0_eq : (box13231_15_gram11_right.bind (run row13231Orientation.signs 28 0x76106197609770969076605276a16170a1b465a4a5b354b3b143605276a165a19071a5b7b3a7a3b4a1b4ba74b374a374b174754371437043)) = box13231_15_gram13_run0 := by decide +kernel

private theorem box13231_15_gram13_run : box13231_15_gram11_right.bind (run row13231Orientation.signs 28 0x76106197609770969076605276a16170a1b465a4a5b354b3b143605276a165a19071a5b7b3a7a3b4a1b4ba74b374a374b174754371437043) = box13231_15_gram13_run0 :=
  box13231_15_gram13_run0_eq

def box13231_15_gram13 : Tree 12 := .close 28 0x76106197609770969076605276a16170a1b465a4a5b354b3b143605276a165a19071a5b7b3a7a3b4a1b4ba74b374a374b174754371437043
private theorem box13231_15_gram13_checked : box13231_15_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram13_run (by decide +kernel)

def box13231_15_gram11 : Tree 12 := .split 14 0x514051435043b1a754b371838143a3b47084b3748473804390414031 4 7 (-124049430875528) box13231_15_gram12 box13231_15_gram13
private theorem box13231_15_gram11_checked : box13231_15_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram11_run box13231_15_gram11_left_eq box13231_15_gram11_right_eq box13231_15_gram12_checked box13231_15_gram13_checked

def box13231_15_gram7 : Tree 12 := .split 4 0x76a46194ba749174 3 4 (42576556906473) box13231_15_gram8 box13231_15_gram11
private theorem box13231_15_gram7_checked : box13231_15_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram7_run box13231_15_gram7_left_eq box13231_15_gram7_right_eq box13231_15_gram8_checked box13231_15_gram11_checked

def box13231_15_gram3 : Tree 12 := .split 6 0xb05454b374838473a0414031 4 7 (-133707817315898) box13231_15_gram4 box13231_15_gram7
private theorem box13231_15_gram3_checked : box13231_15_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram3_run box13231_15_gram3_left_eq box13231_15_gram3_right_eq box13231_15_gram4_checked box13231_15_gram7_checked

private def box13231_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram2_right.bind (run row13231Orientation.signs 9 0x7083514380439374b0547483847350434031))).map Grid.toRows)
private def box13231_15_gram14_run0 : Option (Grid 12) := box13231_15_gram14_run0Rows.map Grid.ofRows
private theorem box13231_15_gram14_run0_eq : (box13231_15_gram2_right.bind (run row13231Orientation.signs 9 0x7083514380439374b0547483847350434031)) = box13231_15_gram14_run0 := by decide +kernel

private theorem box13231_15_gram14_run : box13231_15_gram2_right.bind (run row13231Orientation.signs 9 0x7083514380439374b0547483847350434031) = box13231_15_gram14_run0 :=
  box13231_15_gram14_run0_eq

private def box13231_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram14_run0 0 0 4 7 (-127159658122551) false).map Grid.toRows)
private def box13231_15_gram14_left : Option (Grid 12) := box13231_15_gram14_leftRows.map Grid.ofRows
private theorem box13231_15_gram14_left_eq : splitChild? row13231Orientation.signs box13231_15_gram14_run0 0 0 4 7 (-127159658122551) false = box13231_15_gram14_left := by decide +kernel

private def box13231_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram14_run0 0 0 4 7 (-127159658122551) true).map Grid.toRows)
private def box13231_15_gram14_right : Option (Grid 12) := box13231_15_gram14_rightRows.map Grid.ofRows
private theorem box13231_15_gram14_right_eq : splitChild? row13231Orientation.signs box13231_15_gram14_run0 0 0 4 7 (-127159658122551) true = box13231_15_gram14_right := by decide +kernel

private def box13231_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram14_left.bind (run row13231Orientation.signs 32 0x409690766094605276a165a1907164806170864051a8a8b786b7a1b4518470845084ba74a5b354b3b8a3748371838473b143814380437043605265a1403153a851a8a8b7a3b7b3a7b1a7b38743875187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a374837183847381438043a5b7b3a764974387a3b47584a384ba74917481748473))).map Grid.toRows)
private def box13231_15_gram15_run0 : Option (Grid 12) := box13231_15_gram15_run0Rows.map Grid.ofRows
private theorem box13231_15_gram15_run0_eq : (box13231_15_gram14_left.bind (run row13231Orientation.signs 32 0x409690766094605276a165a1907164806170864051a8a8b786b7a1b4518470845084ba74a5b354b3b8a3748371838473b143814380437043605265a1403153a851a8a8b7a3b7b3a7b1a7b38743875187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a374837183847381438043a5b7b3a764974387a3b47584a384ba74917481748473)) = box13231_15_gram15_run0 := by decide +kernel

private def box13231_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram15_run0.bind (run row13231Orientation.signs 32 0x409690766094605276a165a1907164806170864051a8a8b786b7a1b4518470845084ba74a5b354b3b8a3748371838473b143814380437043605265a1403153a851a8a8b7a3b7b3a7))).map Grid.toRows)
private def box13231_15_gram15_run32 : Option (Grid 12) := box13231_15_gram15_run32Rows.map Grid.ofRows
private theorem box13231_15_gram15_run32_eq : (box13231_15_gram15_run0.bind (run row13231Orientation.signs 32 0x409690766094605276a165a1907164806170864051a8a8b786b7a1b4518470845084ba74a5b354b3b8a3748371838473b143814380437043605265a1403153a851a8a8b7a3b7b3a7)) = box13231_15_gram15_run32 := by decide +kernel

private def box13231_15_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram15_run32.bind (run row13231Orientation.signs 4 0x4096907660946052))).map Grid.toRows)
private def box13231_15_gram15_run64 : Option (Grid 12) := box13231_15_gram15_run64Rows.map Grid.ofRows
private theorem box13231_15_gram15_run64_eq : (box13231_15_gram15_run32.bind (run row13231Orientation.signs 4 0x4096907660946052)) = box13231_15_gram15_run64 := by decide +kernel

private theorem box13231_15_gram15_run : box13231_15_gram14_left.bind (run row13231Orientation.signs 68 0x409690766094605276a165a1907164806170864051a8a8b786b7a1b4518470845084ba74a5b354b3b8a3748371838473b143814380437043605265a1403153a851a8a8b7a3b7b3a7b1a7b38743875187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a374837183847381438043a5b7b3a764974387a3b47584a384ba74917481748473) = box13231_15_gram15_run64 :=
  run_from_eq row13231Orientation.signs 32 36 0x409690766094605276a165a1907164806170864051a8a8b786b7a1b4518470845084ba74a5b354b3b8a3748371838473b143814380437043605265a1403153a851a8a8b7a3b7b3a7b1a7b38743875187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a374837183847381438043a5b7b3a764974387a3b47584a384ba74917481748473 box13231_15_gram15_run0_eq (run_from_eq row13231Orientation.signs 32 4 0x409690766094605276a165a1907164806170864051a8a8b786b7a1b4518470845084ba74a5b354b3b8a3748371838473b143814380437043605265a1403153a851a8a8b7a3b7b3a7 box13231_15_gram15_run32_eq (box13231_15_gram15_run64_eq))

def box13231_15_gram15 : Tree 12 := .close 68 0x409690766094605276a165a1907164806170864051a8a8b786b7a1b4518470845084ba74a5b354b3b8a3748371838473b143814380437043605265a1403153a851a8a8b7a3b7b3a7b1a7b38743875187a3b4b8a4b6a476a46194a5845084ba74a174a5b354b3b8a374837183847381438043a5b7b3a764974387a3b47584a384ba74917481748473
private theorem box13231_15_gram15_checked : box13231_15_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram15_run (by decide +kernel)

private def box13231_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174))).map Grid.toRows)
private def box13231_15_gram16_run0 : Option (Grid 12) := box13231_15_gram16_run0Rows.map Grid.ofRows
private theorem box13231_15_gram16_run0_eq : (box13231_15_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174)) = box13231_15_gram16_run0 := by decide +kernel

private theorem box13231_15_gram16_run : box13231_15_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174) = box13231_15_gram16_run0 :=
  box13231_15_gram16_run0_eq

private def box13231_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram16_run0 0 0 3 4 (67976926812217) false).map Grid.toRows)
private def box13231_15_gram16_left : Option (Grid 12) := box13231_15_gram16_leftRows.map Grid.ofRows
private theorem box13231_15_gram16_left_eq : splitChild? row13231Orientation.signs box13231_15_gram16_run0 0 0 3 4 (67976926812217) false = box13231_15_gram16_left := by decide +kernel

private def box13231_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram16_run0 0 0 3 4 (67976926812217) true).map Grid.toRows)
private def box13231_15_gram16_right : Option (Grid 12) := box13231_15_gram16_rightRows.map Grid.ofRows
private theorem box13231_15_gram16_right_eq : splitChild? row13231Orientation.signs box13231_15_gram16_run0 0 0 3 4 (67976926812217) true = box13231_15_gram16_right := by decide +kernel

private def box13231_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram16_left.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a163a06170a8b786b763a7b387a384607465b35043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b8a4b17465b354b371838143b043904380435043b84063b9a8b763a7b1a7a3b49384b374b07454b371838473b8438143b0438043704390414031))).map Grid.toRows)
private def box13231_15_gram17_run0 : Option (Grid 12) := box13231_15_gram17_run0Rows.map Grid.ofRows
private theorem box13231_15_gram17_run0_eq : (box13231_15_gram16_left.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a163a06170a8b786b763a7b387a384607465b35043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b8a4b17465b354b371838143b043904380435043b84063b9a8b763a7b1a7a3b49384b374b07454b371838473b8438143b0438043704390414031)) = box13231_15_gram17_run0 := by decide +kernel

private def box13231_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram17_run0.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a163a06170a8b786b763a7b387a384607465b35043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9))).map Grid.toRows)
private def box13231_15_gram17_run32 : Option (Grid 12) := box13231_15_gram17_run32Rows.map Grid.ofRows
private theorem box13231_15_gram17_run32_eq : (box13231_15_gram17_run0.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a163a06170a8b786b763a7b387a384607465b35043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9)) = box13231_15_gram17_run32 := by decide +kernel

private def box13231_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram17_run32.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a1))).map Grid.toRows)
private def box13231_15_gram17_run64 : Option (Grid 12) := box13231_15_gram17_run64Rows.map Grid.ofRows
private theorem box13231_15_gram17_run64_eq : (box13231_15_gram17_run32.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a1)) = box13231_15_gram17_run64 := by decide +kernel

private def box13231_15_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram17_run64.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b143))).map Grid.toRows)
private def box13231_15_gram17_run96 : Option (Grid 12) := box13231_15_gram17_run96Rows.map Grid.ofRows
private theorem box13231_15_gram17_run96_eq : (box13231_15_gram17_run64.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b143)) = box13231_15_gram17_run96 := by decide +kernel

private def box13231_15_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram17_run96.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b7))).map Grid.toRows)
private def box13231_15_gram17_run128 : Option (Grid 12) := box13231_15_gram17_run128Rows.map Grid.ofRows
private theorem box13231_15_gram17_run128_eq : (box13231_15_gram17_run96.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b7)) = box13231_15_gram17_run128 := by decide +kernel

private def box13231_15_gram17_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram17_run128.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a08490648091806170))).map Grid.toRows)
private def box13231_15_gram17_run160 : Option (Grid 12) := box13231_15_gram17_run160Rows.map Grid.ofRows
private theorem box13231_15_gram17_run160_eq : (box13231_15_gram17_run128.bind (run row13231Orientation.signs 32 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a08490648091806170)) = box13231_15_gram17_run160 := by decide +kernel

private def box13231_15_gram17_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram17_run160.bind (run row13231Orientation.signs 2 0x408554b3))).map Grid.toRows)
private def box13231_15_gram17_run192 : Option (Grid 12) := box13231_15_gram17_run192Rows.map Grid.ofRows
private theorem box13231_15_gram17_run192_eq : (box13231_15_gram17_run160.bind (run row13231Orientation.signs 2 0x408554b3)) = box13231_15_gram17_run192 := by decide +kernel

private theorem box13231_15_gram17_run : box13231_15_gram16_left.bind (run row13231Orientation.signs 194 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a163a06170a8b786b763a7b387a384607465b35043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b8a4b17465b354b371838143b043904380435043b84063b9a8b763a7b1a7a3b49384b374b07454b371838473b8438143b0438043704390414031) = box13231_15_gram17_run192 :=
  run_from_eq row13231Orientation.signs 32 162 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a163a06170a8b786b763a7b387a384607465b35043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b8a4b17465b354b371838143b043904380435043b84063b9a8b763a7b1a7a3b49384b374b07454b371838473b8438143b0438043704390414031 box13231_15_gram17_run0_eq (run_from_eq row13231Orientation.signs 32 130 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a163a06170a8b786b763a7b387a384607465b35043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9 box13231_15_gram17_run32_eq (run_from_eq row13231Orientation.signs 32 98 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a1 box13231_15_gram17_run64_eq (run_from_eq row13231Orientation.signs 32 66 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b143 box13231_15_gram17_run96_eq (run_from_eq row13231Orientation.signs 32 34 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b7 box13231_15_gram17_run128_eq (run_from_eq row13231Orientation.signs 32 2 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a08490648091806170 box13231_15_gram17_run160_eq (box13231_15_gram17_run192_eq))))))

def box13231_15_gram17 : Tree 12 := .close 194 0x408554b3506260318490618086406340639886b76197b3879076b8a4b6a49384538465b354b371837083b843814390438043605286a176a1607163a0849064809180617093406398a8b786b76197b3879076a3b4a1b4b8a4b6a49384508465b354b37183b843b143814390438043605286a176a1607163a084906480617093406398a8b786b76197b3879076b8a4b6a4a384938465b37183b8438143904380435043605286a176a1607163a08490648061709340a8b761979076a3b4a1b465b354b3b1439043605286a176a1607163a06170934063a76197b38790b690a6a0b4b8a4a38465b35043605276a1a97163a06170b840a3b4a1b465b354b3b143b043605276a163a06170a8b786b763a7b387a384607465b35043605276a163a0b840a8b763a7b387a3b4a1b4a0b4b8a4a384607465b354b3b143b0435043605276a1b84063b9a8b7b387a1b4b8a4b17465b354b371838143b043904380435043b84063b9a8b763a7b1a7a3b49384b374b07454b371838473b8438143b0438043704390414031
private theorem box13231_15_gram17_checked : box13231_15_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram17_run (by decide +kernel)

private def box13231_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram16_right.bind (run row13231Orientation.signs 32 0x4096907660947084605276a1849064806180864086b790b665b37183605263b0a1b4508465b354b3b143b043605263a7b387b8a4a384508465b354b3b84063b9a8b763a7b3876094814390438043b840b140a38493849374b07470838473b0438043704390414031))).map Grid.toRows)
private def box13231_15_gram18_run0 : Option (Grid 12) := box13231_15_gram18_run0Rows.map Grid.ofRows
private theorem box13231_15_gram18_run0_eq : (box13231_15_gram16_right.bind (run row13231Orientation.signs 32 0x4096907660947084605276a1849064806180864086b790b665b37183605263b0a1b4508465b354b3b143b043605263a7b387b8a4a384508465b354b3b84063b9a8b763a7b3876094814390438043b840b140a38493849374b07470838473b0438043704390414031)) = box13231_15_gram18_run0 := by decide +kernel

private def box13231_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram18_run0.bind (run row13231Orientation.signs 20 0x4096907660947084605276a1849064806180864086b790b665b37183605263b0a1b4508465b354b3))).map Grid.toRows)
private def box13231_15_gram18_run32 : Option (Grid 12) := box13231_15_gram18_run32Rows.map Grid.ofRows
private theorem box13231_15_gram18_run32_eq : (box13231_15_gram18_run0.bind (run row13231Orientation.signs 20 0x4096907660947084605276a1849064806180864086b790b665b37183605263b0a1b4508465b354b3)) = box13231_15_gram18_run32 := by decide +kernel

private theorem box13231_15_gram18_run : box13231_15_gram16_right.bind (run row13231Orientation.signs 52 0x4096907660947084605276a1849064806180864086b790b665b37183605263b0a1b4508465b354b3b143b043605263a7b387b8a4a384508465b354b3b84063b9a8b763a7b3876094814390438043b840b140a38493849374b07470838473b0438043704390414031) = box13231_15_gram18_run32 :=
  run_from_eq row13231Orientation.signs 32 20 0x4096907660947084605276a1849064806180864086b790b665b37183605263b0a1b4508465b354b3b143b043605263a7b387b8a4a384508465b354b3b84063b9a8b763a7b3876094814390438043b840b140a38493849374b07470838473b0438043704390414031 box13231_15_gram18_run0_eq (box13231_15_gram18_run32_eq)

def box13231_15_gram18 : Tree 12 := .close 52 0x4096907660947084605276a1849064806180864086b790b665b37183605263b0a1b4508465b354b3b143b043605263a7b387b8a4a384508465b354b3b84063b9a8b763a7b3876094814390438043b840b140a38493849374b07470838473b0438043704390414031
private theorem box13231_15_gram18_checked : box13231_15_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram18_run (by decide +kernel)

def box13231_15_gram16 : Tree 12 := .split 6 0xb6a476a46194ba74a9749174 3 4 (67976926812217) box13231_15_gram17 box13231_15_gram18
private theorem box13231_15_gram16_checked : box13231_15_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram16_run box13231_15_gram16_left_eq box13231_15_gram16_right_eq box13231_15_gram17_checked box13231_15_gram18_checked

def box13231_15_gram14 : Tree 12 := .split 9 0x7083514380439374b0547483847350434031 4 7 (-127159658122551) box13231_15_gram15 box13231_15_gram16
private theorem box13231_15_gram14_checked : box13231_15_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram14_run box13231_15_gram14_left_eq box13231_15_gram14_right_eq box13231_15_gram15_checked box13231_15_gram16_checked

def box13231_15_gram2 : Tree 12 := .split 1 0x54b3 3 4 (55276741859345) box13231_15_gram3 box13231_15_gram14
private theorem box13231_15_gram2_checked : box13231_15_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram2_run box13231_15_gram2_left_eq box13231_15_gram2_right_eq box13231_15_gram3_checked box13231_15_gram14_checked

private def box13231_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram1_right.bind (run row13231Orientation.signs 1 0x8374))).map Grid.toRows)
private def box13231_15_gram19_run0 : Option (Grid 12) := box13231_15_gram19_run0Rows.map Grid.ofRows
private theorem box13231_15_gram19_run0_eq : (box13231_15_gram1_right.bind (run row13231Orientation.signs 1 0x8374)) = box13231_15_gram19_run0 := by decide +kernel

private theorem box13231_15_gram19_run : box13231_15_gram1_right.bind (run row13231Orientation.signs 1 0x8374) = box13231_15_gram19_run0 :=
  box13231_15_gram19_run0_eq

def box13231_15_gram19 : Tree 12 := .close 1 0x8374
private theorem box13231_15_gram19_checked : box13231_15_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram19_run (by decide +kernel)

def box13231_15_gram1 : Tree 12 := .split 4 0x54b7649775849374 3 4 (80677111765089) box13231_15_gram2 box13231_15_gram19
theorem box13231_15_gram1_checked : box13231_15_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram1_run box13231_15_gram1_left_eq box13231_15_gram1_right_eq box13231_15_gram2_checked box13231_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
