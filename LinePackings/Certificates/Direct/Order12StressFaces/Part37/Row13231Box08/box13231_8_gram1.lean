module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box08.Bounds

/-! # Gram checks for row 13231 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371))).map Grid.toRows)
private def box13231_8_gram1_run0 : Option (Grid 12) := box13231_8_gram1_run0Rows.map Grid.ofRows
private theorem box13231_8_gram1_run0_eq : (box13231_8_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371)) = box13231_8_gram1_run0 := by decide +kernel

private theorem box13231_8_gram1_run : box13231_8_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371) = box13231_8_gram1_run0 :=
  box13231_8_gram1_run0_eq

private def box13231_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram1_run0 0 0 3 4 (78075184483161) false).map Grid.toRows)
private def box13231_8_gram1_left : Option (Grid 12) := box13231_8_gram1_leftRows.map Grid.ofRows
private theorem box13231_8_gram1_left_eq : splitChild? row13231Orientation.signs box13231_8_gram1_run0 0 0 3 4 (78075184483161) false = box13231_8_gram1_left := by decide +kernel

private def box13231_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram1_run0 0 0 3 4 (78075184483161) true).map Grid.toRows)
private def box13231_8_gram1_right : Option (Grid 12) := box13231_8_gram1_rightRows.map Grid.ofRows
private theorem box13231_8_gram1_right_eq : splitChild? row13231Orientation.signs box13231_8_gram1_run0 0 0 3 4 (78075184483161) true = box13231_8_gram1_right := by decide +kernel

private def box13231_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram1_left.bind (run row13231Orientation.signs 2 0x54b37483))).map Grid.toRows)
private def box13231_8_gram2_run0 : Option (Grid 12) := box13231_8_gram2_run0Rows.map Grid.ofRows
private theorem box13231_8_gram2_run0_eq : (box13231_8_gram1_left.bind (run row13231Orientation.signs 2 0x54b37483)) = box13231_8_gram2_run0 := by decide +kernel

private theorem box13231_8_gram2_run : box13231_8_gram1_left.bind (run row13231Orientation.signs 2 0x54b37483) = box13231_8_gram2_run0 :=
  box13231_8_gram2_run0_eq

private def box13231_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram2_run0 0 0 4 7 (-143508736783988) false).map Grid.toRows)
private def box13231_8_gram2_left : Option (Grid 12) := box13231_8_gram2_leftRows.map Grid.ofRows
private theorem box13231_8_gram2_left_eq : splitChild? row13231Orientation.signs box13231_8_gram2_run0 0 0 4 7 (-143508736783988) false = box13231_8_gram2_left := by decide +kernel

private def box13231_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram2_run0 0 0 4 7 (-143508736783988) true).map Grid.toRows)
private def box13231_8_gram2_right : Option (Grid 12) := box13231_8_gram2_rightRows.map Grid.ofRows
private theorem box13231_8_gram2_right_eq : splitChild? row13231Orientation.signs box13231_8_gram2_run0 0 0 4 7 (-143508736783988) true = box13231_8_gram2_right := by decide +kernel

private def box13231_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram2_left.bind (run row13231Orientation.signs 10 0x6194a5b3a3b76497a5b4a3b4ba74937491748174))).map Grid.toRows)
private def box13231_8_gram3_run0 : Option (Grid 12) := box13231_8_gram3_run0Rows.map Grid.ofRows
private theorem box13231_8_gram3_run0_eq : (box13231_8_gram2_left.bind (run row13231Orientation.signs 10 0x6194a5b3a3b76497a5b4a3b4ba74937491748174)) = box13231_8_gram3_run0 := by decide +kernel

private theorem box13231_8_gram3_run : box13231_8_gram2_left.bind (run row13231Orientation.signs 10 0x6194a5b3a3b76497a5b4a3b4ba74937491748174) = box13231_8_gram3_run0 :=
  box13231_8_gram3_run0_eq

private def box13231_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram3_run0 0 0 3 4 (50153109440626) false).map Grid.toRows)
private def box13231_8_gram3_left : Option (Grid 12) := box13231_8_gram3_leftRows.map Grid.ofRows
private theorem box13231_8_gram3_left_eq : splitChild? row13231Orientation.signs box13231_8_gram3_run0 0 0 3 4 (50153109440626) false = box13231_8_gram3_left := by decide +kernel

private def box13231_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram3_run0 0 0 3 4 (50153109440626) true).map Grid.toRows)
private def box13231_8_gram3_right : Option (Grid 12) := box13231_8_gram3_rightRows.map Grid.ofRows
private theorem box13231_8_gram3_right_eq : splitChild? row13231Orientation.signs box13231_8_gram3_run0 0 0 3 4 (50153109440626) true = box13231_8_gram3_right := by decide +kernel

private def box13231_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram3_left.bind (run row13231Orientation.signs 32 0x807676a470848690649064a740969076605276a16170609765a4a5b354b35043605276a1617086b7b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a4b6a476a465a4a584a38493845384ba7454b37483847350434031))).map Grid.toRows)
private def box13231_8_gram4_run0 : Option (Grid 12) := box13231_8_gram4_run0Rows.map Grid.ofRows
private theorem box13231_8_gram4_run0_eq : (box13231_8_gram3_left.bind (run row13231Orientation.signs 32 0x807676a470848690649064a740969076605276a16170609765a4a5b354b35043605276a1617086b7b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a4b6a476a465a4a584a38493845384ba7454b37483847350434031)) = box13231_8_gram4_run0 := by decide +kernel

private def box13231_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram4_run0.bind (run row13231Orientation.signs 16 0x807676a470848690649064a740969076605276a16170609765a4a5b354b35043))).map Grid.toRows)
private def box13231_8_gram4_run32 : Option (Grid 12) := box13231_8_gram4_run32Rows.map Grid.ofRows
private theorem box13231_8_gram4_run32_eq : (box13231_8_gram4_run0.bind (run row13231Orientation.signs 16 0x807676a470848690649064a740969076605276a16170609765a4a5b354b35043)) = box13231_8_gram4_run32 := by decide +kernel

private theorem box13231_8_gram4_run : box13231_8_gram3_left.bind (run row13231Orientation.signs 48 0x807676a470848690649064a740969076605276a16170609765a4a5b354b35043605276a1617086b7b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a4b6a476a465a4a584a38493845384ba7454b37483847350434031) = box13231_8_gram4_run32 :=
  run_from_eq row13231Orientation.signs 32 16 0x807676a470848690649064a740969076605276a16170609765a4a5b354b35043605276a1617086b7b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a4b6a476a465a4a584a38493845384ba7454b37483847350434031 box13231_8_gram4_run0_eq (box13231_8_gram4_run32_eq)

def box13231_8_gram4 : Tree 12 := .close 48 0x807676a470848690649064a740969076605276a16170609765a4a5b354b35043605276a1617086b7b38765a453847084a5b354b37183b84381438043504360529031a3b4b8a4b6a476a465a4a584a38493845384ba7454b37483847350434031
private theorem box13231_8_gram4_checked : box13231_8_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram4_run (by decide +kernel)

private def box13231_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram3_right.bind (run row13231Orientation.signs 2 0x84738431))).map Grid.toRows)
private def box13231_8_gram5_run0 : Option (Grid 12) := box13231_8_gram5_run0Rows.map Grid.ofRows
private theorem box13231_8_gram5_run0_eq : (box13231_8_gram3_right.bind (run row13231Orientation.signs 2 0x84738431)) = box13231_8_gram5_run0 := by decide +kernel

private theorem box13231_8_gram5_run : box13231_8_gram3_right.bind (run row13231Orientation.signs 2 0x84738431) = box13231_8_gram5_run0 :=
  box13231_8_gram5_run0_eq

def box13231_8_gram5 : Tree 12 := .close 2 0x84738431
private theorem box13231_8_gram5_checked : box13231_8_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram5_run (by decide +kernel)

def box13231_8_gram3 : Tree 12 := .split 10 0x6194a5b3a3b76497a5b4a3b4ba74937491748174 3 4 (50153109440626) box13231_8_gram4 box13231_8_gram5
private theorem box13231_8_gram3_checked : box13231_8_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram3_run box13231_8_gram3_left_eq box13231_8_gram3_right_eq box13231_8_gram4_checked box13231_8_gram5_checked

private def box13231_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram2_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_8_gram6_run0 : Option (Grid 12) := box13231_8_gram6_run0Rows.map Grid.ofRows
private theorem box13231_8_gram6_run0_eq : (box13231_8_gram2_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_8_gram6_run0 := by decide +kernel

private theorem box13231_8_gram6_run : box13231_8_gram2_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_8_gram6_run0 :=
  box13231_8_gram6_run0_eq

private def box13231_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram6_run0 0 0 3 4 (50153109440626) false).map Grid.toRows)
private def box13231_8_gram6_left : Option (Grid 12) := box13231_8_gram6_leftRows.map Grid.ofRows
private theorem box13231_8_gram6_left_eq : splitChild? row13231Orientation.signs box13231_8_gram6_run0 0 0 3 4 (50153109440626) false = box13231_8_gram6_left := by decide +kernel

private def box13231_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram6_run0 0 0 3 4 (50153109440626) true).map Grid.toRows)
private def box13231_8_gram6_right : Option (Grid 12) := box13231_8_gram6_rightRows.map Grid.ofRows
private theorem box13231_8_gram6_right_eq : splitChild? row13231Orientation.signs box13231_8_gram6_run0 0 0 3 4 (50153109440626) true = box13231_8_gram6_right := by decide +kernel

private def box13231_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram6_left.bind (run row13231Orientation.signs 6 0xb054a3b454b3504390414031))).map Grid.toRows)
private def box13231_8_gram7_run0 : Option (Grid 12) := box13231_8_gram7_run0Rows.map Grid.ofRows
private theorem box13231_8_gram7_run0_eq : (box13231_8_gram6_left.bind (run row13231Orientation.signs 6 0xb054a3b454b3504390414031)) = box13231_8_gram7_run0 := by decide +kernel

private theorem box13231_8_gram7_run : box13231_8_gram6_left.bind (run row13231Orientation.signs 6 0xb054a3b454b3504390414031) = box13231_8_gram7_run0 :=
  box13231_8_gram7_run0_eq

private def box13231_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram7_run0 0 0 4 7 (-129090328566744) false).map Grid.toRows)
private def box13231_8_gram7_left : Option (Grid 12) := box13231_8_gram7_leftRows.map Grid.ofRows
private theorem box13231_8_gram7_left_eq : splitChild? row13231Orientation.signs box13231_8_gram7_run0 0 0 4 7 (-129090328566744) false = box13231_8_gram7_left := by decide +kernel

private def box13231_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram7_run0 0 0 4 7 (-129090328566744) true).map Grid.toRows)
private def box13231_8_gram7_right : Option (Grid 12) := box13231_8_gram7_rightRows.map Grid.ofRows
private theorem box13231_8_gram7_right_eq : splitChild? row13231Orientation.signs box13231_8_gram7_run0 0 0 4 7 (-129090328566744) true = box13231_8_gram7_right := by decide +kernel

private def box13231_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram7_left.bind (run row13231Orientation.signs 14 0x65b363b9b6a476a46194a5b363a76497a5b4a3b4ba74937491748473))).map Grid.toRows)
private def box13231_8_gram8_run0 : Option (Grid 12) := box13231_8_gram8_run0Rows.map Grid.ofRows
private theorem box13231_8_gram8_run0_eq : (box13231_8_gram7_left.bind (run row13231Orientation.signs 14 0x65b363b9b6a476a46194a5b363a76497a5b4a3b4ba74937491748473)) = box13231_8_gram8_run0 := by decide +kernel

private theorem box13231_8_gram8_run : box13231_8_gram7_left.bind (run row13231Orientation.signs 14 0x65b363b9b6a476a46194a5b363a76497a5b4a3b4ba74937491748473) = box13231_8_gram8_run0 :=
  box13231_8_gram8_run0_eq

private def box13231_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram8_run0 0 0 3 4 (36192071919359) false).map Grid.toRows)
private def box13231_8_gram8_left : Option (Grid 12) := box13231_8_gram8_leftRows.map Grid.ofRows
private theorem box13231_8_gram8_left_eq : splitChild? row13231Orientation.signs box13231_8_gram8_run0 0 0 3 4 (36192071919359) false = box13231_8_gram8_left := by decide +kernel

private def box13231_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram8_run0 0 0 3 4 (36192071919359) true).map Grid.toRows)
private def box13231_8_gram8_right : Option (Grid 12) := box13231_8_gram8_rightRows.map Grid.ofRows
private theorem box13231_8_gram8_right_eq : splitChild? row13231Orientation.signs box13231_8_gram8_run0 0 0 3 4 (36192071919359) true = box13231_8_gram8_right := by decide +kernel

private def box13231_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram8_left.bind (run row13231Orientation.signs 26 0x709690767043605276a1617065a454b370b371838143b0436052a5b7b3a775b465a4a584a37454b3847375439043504390414031))).map Grid.toRows)
private def box13231_8_gram9_run0 : Option (Grid 12) := box13231_8_gram9_run0Rows.map Grid.ofRows
private theorem box13231_8_gram9_run0_eq : (box13231_8_gram8_left.bind (run row13231Orientation.signs 26 0x709690767043605276a1617065a454b370b371838143b0436052a5b7b3a775b465a4a584a37454b3847375439043504390414031)) = box13231_8_gram9_run0 := by decide +kernel

private theorem box13231_8_gram9_run : box13231_8_gram8_left.bind (run row13231Orientation.signs 26 0x709690767043605276a1617065a454b370b371838143b0436052a5b7b3a775b465a4a584a37454b3847375439043504390414031) = box13231_8_gram9_run0 :=
  box13231_8_gram9_run0_eq

def box13231_8_gram9 : Tree 12 := .close 26 0x709690767043605276a1617065a454b370b371838143b0436052a5b7b3a775b465a4a584a37454b3847375439043504390414031
private theorem box13231_8_gram9_checked : box13231_8_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram9_run (by decide +kernel)

private def box13231_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram8_right.bind (run row13231Orientation.signs 26 0x409690766094605276a190716480617065a4a5b354b371838143804370436052b3a7a3b465a4a5847084a3748473804350434031))).map Grid.toRows)
private def box13231_8_gram10_run0 : Option (Grid 12) := box13231_8_gram10_run0Rows.map Grid.ofRows
private theorem box13231_8_gram10_run0_eq : (box13231_8_gram8_right.bind (run row13231Orientation.signs 26 0x409690766094605276a190716480617065a4a5b354b371838143804370436052b3a7a3b465a4a5847084a3748473804350434031)) = box13231_8_gram10_run0 := by decide +kernel

private theorem box13231_8_gram10_run : box13231_8_gram8_right.bind (run row13231Orientation.signs 26 0x409690766094605276a190716480617065a4a5b354b371838143804370436052b3a7a3b465a4a5847084a3748473804350434031) = box13231_8_gram10_run0 :=
  box13231_8_gram10_run0_eq

def box13231_8_gram10 : Tree 12 := .close 26 0x409690766094605276a190716480617065a4a5b354b371838143804370436052b3a7a3b465a4a5847084a3748473804350434031
private theorem box13231_8_gram10_checked : box13231_8_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram10_run (by decide +kernel)

def box13231_8_gram8 : Tree 12 := .split 14 0x65b363b9b6a476a46194a5b363a76497a5b4a3b4ba74937491748473 3 4 (36192071919359) box13231_8_gram9 box13231_8_gram10
private theorem box13231_8_gram8_checked : box13231_8_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram8_run box13231_8_gram8_left_eq box13231_8_gram8_right_eq box13231_8_gram9_checked box13231_8_gram10_checked

private def box13231_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram7_right.bind (run row13231Orientation.signs 32 0x709676a190717061769097806170716061976097709691769076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b4a0b465a454b37543704350436052a5b7b3a775b4a3b465a454b370b3b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543))).map Grid.toRows)
private def box13231_8_gram11_run0 : Option (Grid 12) := box13231_8_gram11_run0Rows.map Grid.ofRows
private theorem box13231_8_gram11_run0_eq : (box13231_8_gram7_right.bind (run row13231Orientation.signs 32 0x709676a190717061769097806170716061976097709691769076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b4a0b465a454b37543704350436052a5b7b3a775b4a3b465a454b370b3b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543)) = box13231_8_gram11_run0 := by decide +kernel

private def box13231_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram11_run0.bind (run row13231Orientation.signs 30 0x709676a190717061769097806170716061976097709691769076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a7))).map Grid.toRows)
private def box13231_8_gram11_run32 : Option (Grid 12) := box13231_8_gram11_run32Rows.map Grid.ofRows
private theorem box13231_8_gram11_run32_eq : (box13231_8_gram11_run0.bind (run row13231Orientation.signs 30 0x709676a190717061769097806170716061976097709691769076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a7)) = box13231_8_gram11_run32 := by decide +kernel

private theorem box13231_8_gram11_run : box13231_8_gram7_right.bind (run row13231Orientation.signs 62 0x709676a190717061769097806170716061976097709691769076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b4a0b465a454b37543704350436052a5b7b3a775b4a3b465a454b370b3b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543) = box13231_8_gram11_run32 :=
  run_from_eq row13231Orientation.signs 32 30 0x709676a190717061769097806170716061976097709691769076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b4a0b465a454b37543704350436052a5b7b3a775b4a3b465a454b370b3b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543 box13231_8_gram11_run0_eq (box13231_8_gram11_run32_eq)

def box13231_8_gram11 : Tree 12 := .close 62 0x709676a190717061769097806170716061976097709691769076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b4a0b465a454b37543704350436052a5b7b3a775b4a3b465a454b370b3b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543
private theorem box13231_8_gram11_checked : box13231_8_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram11_run (by decide +kernel)

def box13231_8_gram7 : Tree 12 := .split 6 0xb054a3b454b3504390414031 4 7 (-129090328566744) box13231_8_gram8 box13231_8_gram11
private theorem box13231_8_gram7_checked : box13231_8_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram7_run box13231_8_gram7_left_eq box13231_8_gram7_right_eq box13231_8_gram8_checked box13231_8_gram11_checked

private def box13231_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031))).map Grid.toRows)
private def box13231_8_gram12_run0 : Option (Grid 12) := box13231_8_gram12_run0Rows.map Grid.ofRows
private theorem box13231_8_gram12_run0_eq : (box13231_8_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031)) = box13231_8_gram12_run0 := by decide +kernel

private theorem box13231_8_gram12_run : box13231_8_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031) = box13231_8_gram12_run0 :=
  box13231_8_gram12_run0_eq

private def box13231_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram12_run0 0 0 4 7 (-129090328566744) false).map Grid.toRows)
private def box13231_8_gram12_left : Option (Grid 12) := box13231_8_gram12_leftRows.map Grid.ofRows
private theorem box13231_8_gram12_left_eq : splitChild? row13231Orientation.signs box13231_8_gram12_run0 0 0 4 7 (-129090328566744) false = box13231_8_gram12_left := by decide +kernel

private def box13231_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram12_run0 0 0 4 7 (-129090328566744) true).map Grid.toRows)
private def box13231_8_gram12_right : Option (Grid 12) := box13231_8_gram12_rightRows.map Grid.ofRows
private theorem box13231_8_gram12_right_eq : splitChild? row13231Orientation.signs box13231_8_gram12_run0 0 0 4 7 (-129090328566744) true = box13231_8_gram12_right := by decide +kernel

private def box13231_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram12_left.bind (run row13231Orientation.signs 32 0x805454b340535062603184906180864063406398609886b76197b38790b6b6a465b3b8a3b043605276a164806380618061708640508465b354b36052a3b763a7b387508465b354b3b8a363b986b7a3b7b3a7b387a3b4b6a476a461947084b8a371838143804390719031b3a763a76497a3b4b8a4a38493847084ba7493749174817484737043))).map Grid.toRows)
private def box13231_8_gram13_run0 : Option (Grid 12) := box13231_8_gram13_run0Rows.map Grid.ofRows
private theorem box13231_8_gram13_run0_eq : (box13231_8_gram12_left.bind (run row13231Orientation.signs 32 0x805454b340535062603184906180864063406398609886b76197b38790b6b6a465b3b8a3b043605276a164806380618061708640508465b354b36052a3b763a7b387508465b354b3b8a363b986b7a3b7b3a7b387a3b4b6a476a461947084b8a371838143804390719031b3a763a76497a3b4b8a4a38493847084ba7493749174817484737043)) = box13231_8_gram13_run0 := by decide +kernel

private def box13231_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram13_run0.bind (run row13231Orientation.signs 32 0x805454b340535062603184906180864063406398609886b76197b38790b6b6a465b3b8a3b043605276a164806380618061708640508465b354b36052a3b763a7b387508465b3))).map Grid.toRows)
private def box13231_8_gram13_run32 : Option (Grid 12) := box13231_8_gram13_run32Rows.map Grid.ofRows
private theorem box13231_8_gram13_run32_eq : (box13231_8_gram13_run0.bind (run row13231Orientation.signs 32 0x805454b340535062603184906180864063406398609886b76197b38790b6b6a465b3b8a3b043605276a164806380618061708640508465b354b36052a3b763a7b387508465b3)) = box13231_8_gram13_run32 := by decide +kernel

private def box13231_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram13_run32.bind (run row13231Orientation.signs 3 0x805454b34053))).map Grid.toRows)
private def box13231_8_gram13_run64 : Option (Grid 12) := box13231_8_gram13_run64Rows.map Grid.ofRows
private theorem box13231_8_gram13_run64_eq : (box13231_8_gram13_run32.bind (run row13231Orientation.signs 3 0x805454b34053)) = box13231_8_gram13_run64 := by decide +kernel

private theorem box13231_8_gram13_run : box13231_8_gram12_left.bind (run row13231Orientation.signs 67 0x805454b340535062603184906180864063406398609886b76197b38790b6b6a465b3b8a3b043605276a164806380618061708640508465b354b36052a3b763a7b387508465b354b3b8a363b986b7a3b7b3a7b387a3b4b6a476a461947084b8a371838143804390719031b3a763a76497a3b4b8a4a38493847084ba7493749174817484737043) = box13231_8_gram13_run64 :=
  run_from_eq row13231Orientation.signs 32 35 0x805454b340535062603184906180864063406398609886b76197b38790b6b6a465b3b8a3b043605276a164806380618061708640508465b354b36052a3b763a7b387508465b354b3b8a363b986b7a3b7b3a7b387a3b4b6a476a461947084b8a371838143804390719031b3a763a76497a3b4b8a4a38493847084ba7493749174817484737043 box13231_8_gram13_run0_eq (run_from_eq row13231Orientation.signs 32 3 0x805454b340535062603184906180864063406398609886b76197b38790b6b6a465b3b8a3b043605276a164806380618061708640508465b354b36052a3b763a7b387508465b3 box13231_8_gram13_run32_eq (box13231_8_gram13_run64_eq))

def box13231_8_gram13 : Tree 12 := .close 67 0x805454b340535062603184906180864063406398609886b76197b38790b6b6a465b3b8a3b043605276a164806380618061708640508465b354b36052a3b763a7b387508465b354b3b8a363b986b7a3b7b3a7b387a3b4b6a476a461947084b8a371838143804390719031b3a763a76497a3b4b8a4a38493847084ba7493749174817484737043
private theorem box13231_8_gram13_checked : box13231_8_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram13_run (by decide +kernel)

private def box13231_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram12_right.bind (run row13231Orientation.signs 5 0xb6a476a46194ba749174))).map Grid.toRows)
private def box13231_8_gram14_run0 : Option (Grid 12) := box13231_8_gram14_run0Rows.map Grid.ofRows
private theorem box13231_8_gram14_run0_eq : (box13231_8_gram12_right.bind (run row13231Orientation.signs 5 0xb6a476a46194ba749174)) = box13231_8_gram14_run0 := by decide +kernel

private theorem box13231_8_gram14_run : box13231_8_gram12_right.bind (run row13231Orientation.signs 5 0xb6a476a46194ba749174) = box13231_8_gram14_run0 :=
  box13231_8_gram14_run0_eq

private def box13231_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram14_run0 0 0 3 4 (64114146961893) false).map Grid.toRows)
private def box13231_8_gram14_left : Option (Grid 12) := box13231_8_gram14_leftRows.map Grid.ofRows
private theorem box13231_8_gram14_left_eq : splitChild? row13231Orientation.signs box13231_8_gram14_run0 0 0 3 4 (64114146961893) false = box13231_8_gram14_left := by decide +kernel

private def box13231_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram14_run0 0 0 3 4 (64114146961893) true).map Grid.toRows)
private def box13231_8_gram14_right : Option (Grid 12) := box13231_8_gram14_rightRows.map Grid.ofRows
private theorem box13231_8_gram14_right_eq : splitChild? row13231Orientation.signs box13231_8_gram14_run0 0 0 3 4 (64114146961893) true = box13231_8_gram14_right := by decide +kernel

private def box13231_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram14_left.bind (run row13231Orientation.signs 32 0x709690766074605276a16170612090a6607465b35043605276a1a97163a0a3b4a1b4a0b4607465b354b3b143605276a1907163b9b3a763a7a1b4a37465b37183b1438143b0435043b14063b963a7b1a7a3b49384b374b07454b38473704390414031))).map Grid.toRows)
private def box13231_8_gram15_run0 : Option (Grid 12) := box13231_8_gram15_run0Rows.map Grid.ofRows
private theorem box13231_8_gram15_run0_eq : (box13231_8_gram14_left.bind (run row13231Orientation.signs 32 0x709690766074605276a16170612090a6607465b35043605276a1a97163a0a3b4a1b4a0b4607465b354b3b143605276a1907163b9b3a763a7a1b4a37465b37183b1438143b0435043b14063b963a7b1a7a3b49384b374b07454b38473704390414031)) = box13231_8_gram15_run0 := by decide +kernel

private def box13231_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram15_run0.bind (run row13231Orientation.signs 17 0x709690766074605276a16170612090a6607465b35043605276a1a97163a0a3b4a1b4))).map Grid.toRows)
private def box13231_8_gram15_run32 : Option (Grid 12) := box13231_8_gram15_run32Rows.map Grid.ofRows
private theorem box13231_8_gram15_run32_eq : (box13231_8_gram15_run0.bind (run row13231Orientation.signs 17 0x709690766074605276a16170612090a6607465b35043605276a1a97163a0a3b4a1b4)) = box13231_8_gram15_run32 := by decide +kernel

private theorem box13231_8_gram15_run : box13231_8_gram14_left.bind (run row13231Orientation.signs 49 0x709690766074605276a16170612090a6607465b35043605276a1a97163a0a3b4a1b4a0b4607465b354b3b143605276a1907163b9b3a763a7a1b4a37465b37183b1438143b0435043b14063b963a7b1a7a3b49384b374b07454b38473704390414031) = box13231_8_gram15_run32 :=
  run_from_eq row13231Orientation.signs 32 17 0x709690766074605276a16170612090a6607465b35043605276a1a97163a0a3b4a1b4a0b4607465b354b3b143605276a1907163b9b3a763a7a1b4a37465b37183b1438143b0435043b14063b963a7b1a7a3b49384b374b07454b38473704390414031 box13231_8_gram15_run0_eq (box13231_8_gram15_run32_eq)

def box13231_8_gram15 : Tree 12 := .close 49 0x709690766074605276a16170612090a6607465b35043605276a1a97163a0a3b4a1b4a0b4607465b354b3b143605276a1907163b9b3a763a7a1b4a37465b37183b1438143b0435043b14063b963a7b1a7a3b49384b374b07454b38473704390414031
private theorem box13231_8_gram15_checked : box13231_8_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram15_run (by decide +kernel)

private def box13231_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram14_right.bind (run row13231Orientation.signs 32 0xb92092a6a296a2b3b253b04390b2a97192b03240b38792a642a6a3b4a1b4a2b3b253a9714250b8403240b8a4a384508454b34253b143b0433240a8b7b38742a6b285a1b47183b143814390438043504382a0b840b140a2304210b1a7a3b4a0b4b8a49384937454b38473b043804390414031))).map Grid.toRows)
private def box13231_8_gram16_run0 : Option (Grid 12) := box13231_8_gram16_run0Rows.map Grid.ofRows
private theorem box13231_8_gram16_run0_eq : (box13231_8_gram14_right.bind (run row13231Orientation.signs 32 0xb92092a6a296a2b3b253b04390b2a97192b03240b38792a642a6a3b4a1b4a2b3b253a9714250b8403240b8a4a384508454b34253b143b0433240a8b7b38742a6b285a1b47183b143814390438043504382a0b840b140a2304210b1a7a3b4a0b4b8a49384937454b38473b043804390414031)) = box13231_8_gram16_run0 := by decide +kernel

private def box13231_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram16_run0.bind (run row13231Orientation.signs 25 0xb92092a6a296a2b3b253b04390b2a97192b03240b38792a642a6a3b4a1b4a2b3b253a9714250b8403240b8a4a384508454b3))).map Grid.toRows)
private def box13231_8_gram16_run32 : Option (Grid 12) := box13231_8_gram16_run32Rows.map Grid.ofRows
private theorem box13231_8_gram16_run32_eq : (box13231_8_gram16_run0.bind (run row13231Orientation.signs 25 0xb92092a6a296a2b3b253b04390b2a97192b03240b38792a642a6a3b4a1b4a2b3b253a9714250b8403240b8a4a384508454b3)) = box13231_8_gram16_run32 := by decide +kernel

private theorem box13231_8_gram16_run : box13231_8_gram14_right.bind (run row13231Orientation.signs 57 0xb92092a6a296a2b3b253b04390b2a97192b03240b38792a642a6a3b4a1b4a2b3b253a9714250b8403240b8a4a384508454b34253b143b0433240a8b7b38742a6b285a1b47183b143814390438043504382a0b840b140a2304210b1a7a3b4a0b4b8a49384937454b38473b043804390414031) = box13231_8_gram16_run32 :=
  run_from_eq row13231Orientation.signs 32 25 0xb92092a6a296a2b3b253b04390b2a97192b03240b38792a642a6a3b4a1b4a2b3b253a9714250b8403240b8a4a384508454b34253b143b0433240a8b7b38742a6b285a1b47183b143814390438043504382a0b840b140a2304210b1a7a3b4a0b4b8a49384937454b38473b043804390414031 box13231_8_gram16_run0_eq (box13231_8_gram16_run32_eq)

def box13231_8_gram16 : Tree 12 := .close 57 0xb92092a6a296a2b3b253b04390b2a97192b03240b38792a642a6a3b4a1b4a2b3b253a9714250b8403240b8a4a384508454b34253b143b0433240a8b7b38742a6b285a1b47183b143814390438043504382a0b840b140a2304210b1a7a3b4a0b4b8a49384937454b38473b043804390414031
private theorem box13231_8_gram16_checked : box13231_8_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram16_run (by decide +kernel)

def box13231_8_gram14 : Tree 12 := .split 5 0xb6a476a46194ba749174 3 4 (64114146961893) box13231_8_gram15 box13231_8_gram16
private theorem box13231_8_gram14_checked : box13231_8_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram14_run box13231_8_gram14_left_eq box13231_8_gram14_right_eq box13231_8_gram15_checked box13231_8_gram16_checked

def box13231_8_gram12 : Tree 12 := .split 7 0x708380439374b054847350434031 4 7 (-129090328566744) box13231_8_gram13 box13231_8_gram14
private theorem box13231_8_gram12_checked : box13231_8_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram12_run box13231_8_gram12_left_eq box13231_8_gram12_right_eq box13231_8_gram13_checked box13231_8_gram14_checked

def box13231_8_gram6 : Tree 12 := .split 1 0xba74 3 4 (50153109440626) box13231_8_gram7 box13231_8_gram12
private theorem box13231_8_gram6_checked : box13231_8_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram6_run box13231_8_gram6_left_eq box13231_8_gram6_right_eq box13231_8_gram7_checked box13231_8_gram12_checked

def box13231_8_gram2 : Tree 12 := .split 2 0x54b37483 4 7 (-143508736783988) box13231_8_gram3 box13231_8_gram6
private theorem box13231_8_gram2_checked : box13231_8_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram2_run box13231_8_gram2_left_eq box13231_8_gram2_right_eq box13231_8_gram3_checked box13231_8_gram6_checked

private def box13231_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram1_right.bind (run row13231Orientation.signs 32 0x63b963a7b1a7b387b187b8a4b6a4b8a3847381434310a8b7a3b7b387a3b4b8a4ba74b8a37483847340314310a8b7a3b7b387a3b4b8a4ba74b8a3748340314310a8b7a3b7b387a3b4ba74b8a374838473904140314310a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704340314310a5b79374a0414031))).map Grid.toRows)
private def box13231_8_gram17_run0 : Option (Grid 12) := box13231_8_gram17_run0Rows.map Grid.ofRows
private theorem box13231_8_gram17_run0_eq : (box13231_8_gram1_right.bind (run row13231Orientation.signs 32 0x63b963a7b1a7b387b187b8a4b6a4b8a3847381434310a8b7a3b7b387a3b4b8a4ba74b8a37483847340314310a8b7a3b7b387a3b4b8a4ba74b8a3748340314310a8b7a3b7b387a3b4ba74b8a374838473904140314310a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704340314310a5b79374a0414031)) = box13231_8_gram17_run0 := by decide +kernel

private def box13231_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram17_run0.bind (run row13231Orientation.signs 29 0x63b963a7b1a7b387b187b8a4b6a4b8a3847381434310a8b7a3b7b387a3b4b8a4ba74b8a37483847340314310a8b7a3b7b387a3b4b8a4ba74b8a3))).map Grid.toRows)
private def box13231_8_gram17_run32 : Option (Grid 12) := box13231_8_gram17_run32Rows.map Grid.ofRows
private theorem box13231_8_gram17_run32_eq : (box13231_8_gram17_run0.bind (run row13231Orientation.signs 29 0x63b963a7b1a7b387b187b8a4b6a4b8a3847381434310a8b7a3b7b387a3b4b8a4ba74b8a37483847340314310a8b7a3b7b387a3b4b8a4ba74b8a3)) = box13231_8_gram17_run32 := by decide +kernel

private theorem box13231_8_gram17_run : box13231_8_gram1_right.bind (run row13231Orientation.signs 61 0x63b963a7b1a7b387b187b8a4b6a4b8a3847381434310a8b7a3b7b387a3b4b8a4ba74b8a37483847340314310a8b7a3b7b387a3b4b8a4ba74b8a3748340314310a8b7a3b7b387a3b4ba74b8a374838473904140314310a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704340314310a5b79374a0414031) = box13231_8_gram17_run32 :=
  run_from_eq row13231Orientation.signs 32 29 0x63b963a7b1a7b387b187b8a4b6a4b8a3847381434310a8b7a3b7b387a3b4b8a4ba74b8a37483847340314310a8b7a3b7b387a3b4b8a4ba74b8a3748340314310a8b7a3b7b387a3b4ba74b8a374838473904140314310a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704340314310a5b79374a0414031 box13231_8_gram17_run0_eq (box13231_8_gram17_run32_eq)

private def box13231_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram17_run32 0 0 3 4 (94771753407307) false).map Grid.toRows)
private def box13231_8_gram17_left : Option (Grid 12) := box13231_8_gram17_leftRows.map Grid.ofRows
private theorem box13231_8_gram17_left_eq : splitChild? row13231Orientation.signs box13231_8_gram17_run32 0 0 3 4 (94771753407307) false = box13231_8_gram17_left := by decide +kernel

private def box13231_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_8_gram17_run32 0 0 3 4 (94771753407307) true).map Grid.toRows)
private def box13231_8_gram17_right : Option (Grid 12) := box13231_8_gram17_rightRows.map Grid.ofRows
private theorem box13231_8_gram17_right_eq : splitChild? row13231Orientation.signs box13231_8_gram17_run32 0 0 3 4 (94771753407307) true = box13231_8_gram17_right := by decide +kernel

private def box13231_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram17_left.bind (run row13231Orientation.signs 32 0x312032b921a8b38792a6a29682b5b285a1b4b8a4a2b3b253b143a97192b032b0b290b940b840824053a8a8b7a3b7b1a7b38790b692a642a6b285a3b4a1b4b8a49184a5b34253b1438143b0436052a97182a032a0b840a23071304210a8b7a3b7b387a3b4a1b4a0b4b8a4b6a46094a584918470845084ba74b874917465b354b374838473b1438143b0439043804370434031))).map Grid.toRows)
private def box13231_8_gram18_run0 : Option (Grid 12) := box13231_8_gram18_run0Rows.map Grid.ofRows
private theorem box13231_8_gram18_run0_eq : (box13231_8_gram17_left.bind (run row13231Orientation.signs 32 0x312032b921a8b38792a6a29682b5b285a1b4b8a4a2b3b253b143a97192b032b0b290b940b840824053a8a8b7a3b7b1a7b38790b692a642a6b285a3b4a1b4b8a49184a5b34253b1438143b0436052a97182a032a0b840a23071304210a8b7a3b7b387a3b4a1b4a0b4b8a4b6a46094a584918470845084ba74b874917465b354b374838473b1438143b0439043804370434031)) = box13231_8_gram18_run0 := by decide +kernel

private def box13231_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram18_run0.bind (run row13231Orientation.signs 32 0x312032b921a8b38792a6a29682b5b285a1b4b8a4a2b3b253b143a97192b032b0b290b940b840824053a8a8b7a3b7b1a7b38790b692a642a6b285a3b4a1b4b8a49184a5b34253b1438143b0436052a97182a0))).map Grid.toRows)
private def box13231_8_gram18_run32 : Option (Grid 12) := box13231_8_gram18_run32Rows.map Grid.ofRows
private theorem box13231_8_gram18_run32_eq : (box13231_8_gram18_run0.bind (run row13231Orientation.signs 32 0x312032b921a8b38792a6a29682b5b285a1b4b8a4a2b3b253b143a97192b032b0b290b940b840824053a8a8b7a3b7b1a7b38790b692a642a6b285a3b4a1b4b8a49184a5b34253b1438143b0436052a97182a0)) = box13231_8_gram18_run32 := by decide +kernel

private def box13231_8_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram18_run32.bind (run row13231Orientation.signs 9 0x312032b921a8b38792a6a29682b5b285a1b4))).map Grid.toRows)
private def box13231_8_gram18_run64 : Option (Grid 12) := box13231_8_gram18_run64Rows.map Grid.ofRows
private theorem box13231_8_gram18_run64_eq : (box13231_8_gram18_run32.bind (run row13231Orientation.signs 9 0x312032b921a8b38792a6a29682b5b285a1b4)) = box13231_8_gram18_run64 := by decide +kernel

private theorem box13231_8_gram18_run : box13231_8_gram17_left.bind (run row13231Orientation.signs 73 0x312032b921a8b38792a6a29682b5b285a1b4b8a4a2b3b253b143a97192b032b0b290b940b840824053a8a8b7a3b7b1a7b38790b692a642a6b285a3b4a1b4b8a49184a5b34253b1438143b0436052a97182a032a0b840a23071304210a8b7a3b7b387a3b4a1b4a0b4b8a4b6a46094a584918470845084ba74b874917465b354b374838473b1438143b0439043804370434031) = box13231_8_gram18_run64 :=
  run_from_eq row13231Orientation.signs 32 41 0x312032b921a8b38792a6a29682b5b285a1b4b8a4a2b3b253b143a97192b032b0b290b940b840824053a8a8b7a3b7b1a7b38790b692a642a6b285a3b4a1b4b8a49184a5b34253b1438143b0436052a97182a032a0b840a23071304210a8b7a3b7b387a3b4a1b4a0b4b8a4b6a46094a584918470845084ba74b874917465b354b374838473b1438143b0439043804370434031 box13231_8_gram18_run0_eq (run_from_eq row13231Orientation.signs 32 9 0x312032b921a8b38792a6a29682b5b285a1b4b8a4a2b3b253b143a97192b032b0b290b940b840824053a8a8b7a3b7b1a7b38790b692a642a6b285a3b4a1b4b8a49184a5b34253b1438143b0436052a97182a0 box13231_8_gram18_run32_eq (box13231_8_gram18_run64_eq))

def box13231_8_gram18 : Tree 12 := .close 73 0x312032b921a8b38792a6a29682b5b285a1b4b8a4a2b3b253b143a97192b032b0b290b940b840824053a8a8b7a3b7b1a7b38790b692a642a6b285a3b4a1b4b8a49184a5b34253b1438143b0436052a97182a032a0b840a23071304210a8b7a3b7b387a3b4a1b4a0b4b8a4b6a46094a584918470845084ba74b874917465b354b374838473b1438143b0439043804370434031
private theorem box13231_8_gram18_checked : box13231_8_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box13231_8_gram18_run (by decide +kernel)

private def box13231_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_8_gram17_right.bind (run row13231Orientation.signs 1 0x7043))).map Grid.toRows)
private def box13231_8_gram19_run0 : Option (Grid 12) := box13231_8_gram19_run0Rows.map Grid.ofRows
private theorem box13231_8_gram19_run0_eq : (box13231_8_gram17_right.bind (run row13231Orientation.signs 1 0x7043)) = box13231_8_gram19_run0 := by decide +kernel

private theorem box13231_8_gram19_run : box13231_8_gram17_right.bind (run row13231Orientation.signs 1 0x7043) = box13231_8_gram19_run0 :=
  box13231_8_gram19_run0_eq

def box13231_8_gram19 : Tree 12 := .close 1 0x7043
private theorem box13231_8_gram19_checked : box13231_8_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box13231_8_gram19_run (by decide +kernel)

def box13231_8_gram17 : Tree 12 := .split 61 0x63b963a7b1a7b387b187b8a4b6a4b8a3847381434310a8b7a3b7b387a3b4b8a4ba74b8a37483847340314310a8b7a3b7b387a3b4b8a4ba74b8a3748340314310a8b7a3b7b387a3b4ba74b8a374838473904140314310a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704340314310a5b79374a0414031 3 4 (94771753407307) box13231_8_gram18 box13231_8_gram19
private theorem box13231_8_gram17_checked : box13231_8_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_8_gram17_run box13231_8_gram17_left_eq box13231_8_gram17_right_eq box13231_8_gram18_checked box13231_8_gram19_checked

def box13231_8_gram1 : Tree 12 := .split 4 0x54b7649775844371 3 4 (78075184483161) box13231_8_gram2 box13231_8_gram17
theorem box13231_8_gram1_checked : box13231_8_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_8_gram1_run box13231_8_gram1_left_eq box13231_8_gram1_right_eq box13231_8_gram2_checked box13231_8_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
