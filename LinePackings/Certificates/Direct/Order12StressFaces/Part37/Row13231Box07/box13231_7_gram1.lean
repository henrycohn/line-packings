module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.Bounds

/-! # Gram checks for row 13231 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram0_left.bind (run row13231Orientation.signs 2 0x64974371))).map Grid.toRows)
private def box13231_7_gram1_run0 : Option (Grid 12) := box13231_7_gram1_run0Rows.map Grid.ofRows
private theorem box13231_7_gram1_run0_eq : (box13231_7_gram0_left.bind (run row13231Orientation.signs 2 0x64974371)) = box13231_7_gram1_run0 := by decide +kernel

private theorem box13231_7_gram1_run : box13231_7_gram0_left.bind (run row13231Orientation.signs 2 0x64974371) = box13231_7_gram1_run0 :=
  box13231_7_gram1_run0_eq

private def box13231_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram1_run0 0 0 3 4 (78040691734400) false).map Grid.toRows)
private def box13231_7_gram1_left : Option (Grid 12) := box13231_7_gram1_leftRows.map Grid.ofRows
private theorem box13231_7_gram1_left_eq : splitChild? row13231Orientation.signs box13231_7_gram1_run0 0 0 3 4 (78040691734400) false = box13231_7_gram1_left := by decide +kernel

private def box13231_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram1_run0 0 0 3 4 (78040691734400) true).map Grid.toRows)
private def box13231_7_gram1_right : Option (Grid 12) := box13231_7_gram1_rightRows.map Grid.ofRows
private theorem box13231_7_gram1_right_eq : splitChild? row13231Orientation.signs box13231_7_gram1_run0 0 0 3 4 (78040691734400) true = box13231_7_gram1_right := by decide +kernel

private theorem box13231_7_gram2_run : box13231_7_gram1_left.bind (run row13231Orientation.signs 0 0x0) = box13231_7_gram1_left :=
  run_from_zero row13231Orientation.signs 0 box13231_7_gram1_left

private def box13231_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram1_left 0 0 4 7 (-143977201584703) false).map Grid.toRows)
private def box13231_7_gram2_left : Option (Grid 12) := box13231_7_gram2_leftRows.map Grid.ofRows
private theorem box13231_7_gram2_left_eq : splitChild? row13231Orientation.signs box13231_7_gram1_left 0 0 4 7 (-143977201584703) false = box13231_7_gram2_left := by decide +kernel

private def box13231_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram1_left 0 0 4 7 (-143977201584703) true).map Grid.toRows)
private def box13231_7_gram2_right : Option (Grid 12) := box13231_7_gram2_rightRows.map Grid.ofRows
private theorem box13231_7_gram2_right_eq : splitChild? row13231Orientation.signs box13231_7_gram1_left 0 0 4 7 (-143977201584703) true = box13231_7_gram2_right := by decide +kernel

private def box13231_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram2_left.bind (run row13231Orientation.signs 5 0x61946497937491748174))).map Grid.toRows)
private def box13231_7_gram3_run0 : Option (Grid 12) := box13231_7_gram3_run0Rows.map Grid.ofRows
private theorem box13231_7_gram3_run0_eq : (box13231_7_gram2_left.bind (run row13231Orientation.signs 5 0x61946497937491748174)) = box13231_7_gram3_run0 := by decide +kernel

private theorem box13231_7_gram3_run : box13231_7_gram2_left.bind (run row13231Orientation.signs 5 0x61946497937491748174) = box13231_7_gram3_run0 :=
  box13231_7_gram3_run0_eq

private def box13231_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram3_run0 0 0 3 4 (49593646603590) false).map Grid.toRows)
private def box13231_7_gram3_left : Option (Grid 12) := box13231_7_gram3_leftRows.map Grid.ofRows
private theorem box13231_7_gram3_left_eq : splitChild? row13231Orientation.signs box13231_7_gram3_run0 0 0 3 4 (49593646603590) false = box13231_7_gram3_left := by decide +kernel

private def box13231_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram3_run0 0 0 3 4 (49593646603590) true).map Grid.toRows)
private def box13231_7_gram3_right : Option (Grid 12) := box13231_7_gram3_rightRows.map Grid.ofRows
private theorem box13231_7_gram3_right_eq : splitChild? row13231Orientation.signs box13231_7_gram3_run0 0 0 3 4 (49593646603590) true = box13231_7_gram3_right := by decide +kernel

private def box13231_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram3_left.bind (run row13231Orientation.signs 32 0x608586a465a4a58460845084a8648073506260526071706186907690649061708640652086b7b6a764a761976097907665a4a5b354b35043605276a16170b38765a45384a5b354b3b843605276a1b38765a453847084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031))).map Grid.toRows)
private def box13231_7_gram4_run0 : Option (Grid 12) := box13231_7_gram4_run0Rows.map Grid.ofRows
private theorem box13231_7_gram4_run0_eq : (box13231_7_gram3_left.bind (run row13231Orientation.signs 32 0x608586a465a4a58460845084a8648073506260526071706186907690649061708640652086b7b6a764a761976097907665a4a5b354b35043605276a16170b38765a45384a5b354b3b843605276a1b38765a453847084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031)) = box13231_7_gram4_run0 := by decide +kernel

private def box13231_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram4_run0.bind (run row13231Orientation.signs 32 0x608586a465a4a58460845084a8648073506260526071706186907690649061708640652086b7b6a764a761976097907665a4a5b354b35043605276a16170b387))).map Grid.toRows)
private def box13231_7_gram4_run32 : Option (Grid 12) := box13231_7_gram4_run32Rows.map Grid.ofRows
private theorem box13231_7_gram4_run32_eq : (box13231_7_gram4_run0.bind (run row13231Orientation.signs 32 0x608586a465a4a58460845084a8648073506260526071706186907690649061708640652086b7b6a764a761976097907665a4a5b354b35043605276a16170b387)) = box13231_7_gram4_run32 := by decide +kernel

private theorem box13231_7_gram4_run : box13231_7_gram3_left.bind (run row13231Orientation.signs 64 0x608586a465a4a58460845084a8648073506260526071706186907690649061708640652086b7b6a764a761976097907665a4a5b354b35043605276a16170b38765a45384a5b354b3b843605276a1b38765a453847084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031) = box13231_7_gram4_run32 :=
  run_from_eq row13231Orientation.signs 32 32 0x608586a465a4a58460845084a8648073506260526071706186907690649061708640652086b7b6a764a761976097907665a4a5b354b35043605276a16170b38765a45384a5b354b3b843605276a1b38765a453847084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031 box13231_7_gram4_run0_eq (box13231_7_gram4_run32_eq)

def box13231_7_gram4 : Tree 12 := .close 64 0x608586a465a4a58460845084a8648073506260526071706186907690649061708640652086b7b6a764a761976097907665a4a5b354b35043605276a16170b38765a45384a5b354b3b843605276a1b38765a453847084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031
private theorem box13231_7_gram4_checked : box13231_7_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram4_run (by decide +kernel)

private def box13231_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram3_right.bind (run row13231Orientation.signs 2 0x84738431))).map Grid.toRows)
private def box13231_7_gram5_run0 : Option (Grid 12) := box13231_7_gram5_run0Rows.map Grid.ofRows
private theorem box13231_7_gram5_run0_eq : (box13231_7_gram3_right.bind (run row13231Orientation.signs 2 0x84738431)) = box13231_7_gram5_run0 := by decide +kernel

private theorem box13231_7_gram5_run : box13231_7_gram3_right.bind (run row13231Orientation.signs 2 0x84738431) = box13231_7_gram5_run0 :=
  box13231_7_gram5_run0_eq

def box13231_7_gram5 : Tree 12 := .close 2 0x84738431
private theorem box13231_7_gram5_checked : box13231_7_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram5_run (by decide +kernel)

def box13231_7_gram3 : Tree 12 := .split 5 0x61946497937491748174 3 4 (49593646603590) box13231_7_gram4 box13231_7_gram5
private theorem box13231_7_gram3_checked : box13231_7_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram3_run box13231_7_gram3_left_eq box13231_7_gram3_right_eq box13231_7_gram4_checked box13231_7_gram5_checked

private def box13231_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram2_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_7_gram6_run0 : Option (Grid 12) := box13231_7_gram6_run0Rows.map Grid.ofRows
private theorem box13231_7_gram6_run0_eq : (box13231_7_gram2_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_7_gram6_run0 := by decide +kernel

private theorem box13231_7_gram6_run : box13231_7_gram2_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_7_gram6_run0 :=
  box13231_7_gram6_run0_eq

private def box13231_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram6_run0 0 0 3 4 (49593646603590) false).map Grid.toRows)
private def box13231_7_gram6_left : Option (Grid 12) := box13231_7_gram6_leftRows.map Grid.ofRows
private theorem box13231_7_gram6_left_eq : splitChild? row13231Orientation.signs box13231_7_gram6_run0 0 0 3 4 (49593646603590) false = box13231_7_gram6_left := by decide +kernel

private def box13231_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram6_run0 0 0 3 4 (49593646603590) true).map Grid.toRows)
private def box13231_7_gram6_right : Option (Grid 12) := box13231_7_gram6_rightRows.map Grid.ofRows
private theorem box13231_7_gram6_right_eq : splitChild? row13231Orientation.signs box13231_7_gram6_run0 0 0 3 4 (49593646603590) true = box13231_7_gram6_right := by decide +kernel

private def box13231_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram6_left.bind (run row13231Orientation.signs 6 0xb0545043a3b454b390414031))).map Grid.toRows)
private def box13231_7_gram7_run0 : Option (Grid 12) := box13231_7_gram7_run0Rows.map Grid.ofRows
private theorem box13231_7_gram7_run0_eq : (box13231_7_gram6_left.bind (run row13231Orientation.signs 6 0xb0545043a3b454b390414031)) = box13231_7_gram7_run0 := by decide +kernel

private theorem box13231_7_gram7_run : box13231_7_gram6_left.bind (run row13231Orientation.signs 6 0xb0545043a3b454b390414031) = box13231_7_gram7_run0 :=
  box13231_7_gram7_run0_eq

private def box13231_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram7_run0 0 0 4 7 (-128961093759041) false).map Grid.toRows)
private def box13231_7_gram7_left : Option (Grid 12) := box13231_7_gram7_leftRows.map Grid.ofRows
private theorem box13231_7_gram7_left_eq : splitChild? row13231Orientation.signs box13231_7_gram7_run0 0 0 4 7 (-128961093759041) false = box13231_7_gram7_left := by decide +kernel

private def box13231_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram7_run0 0 0 4 7 (-128961093759041) true).map Grid.toRows)
private def box13231_7_gram7_right : Option (Grid 12) := box13231_7_gram7_rightRows.map Grid.ofRows
private theorem box13231_7_gram7_right_eq : splitChild? row13231Orientation.signs box13231_7_gram7_run0 0 0 4 7 (-128961093759041) true = box13231_7_gram7_right := by decide +kernel

private def box13231_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram7_left.bind (run row13231Orientation.signs 13 0x65b363b9b6a476a4619463a76497a5b4a3b4ba74937491748473))).map Grid.toRows)
private def box13231_7_gram8_run0 : Option (Grid 12) := box13231_7_gram8_run0Rows.map Grid.ofRows
private theorem box13231_7_gram8_run0_eq : (box13231_7_gram7_left.bind (run row13231Orientation.signs 13 0x65b363b9b6a476a4619463a76497a5b4a3b4ba74937491748473)) = box13231_7_gram8_run0 := by decide +kernel

private theorem box13231_7_gram8_run : box13231_7_gram7_left.bind (run row13231Orientation.signs 13 0x65b363b9b6a476a4619463a76497a5b4a3b4ba74937491748473) = box13231_7_gram8_run0 :=
  box13231_7_gram8_run0_eq

private def box13231_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram8_run0 0 0 3 4 (35370124038185) false).map Grid.toRows)
private def box13231_7_gram8_left : Option (Grid 12) := box13231_7_gram8_leftRows.map Grid.ofRows
private theorem box13231_7_gram8_left_eq : splitChild? row13231Orientation.signs box13231_7_gram8_run0 0 0 3 4 (35370124038185) false = box13231_7_gram8_left := by decide +kernel

private def box13231_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram8_run0 0 0 3 4 (35370124038185) true).map Grid.toRows)
private def box13231_7_gram8_right : Option (Grid 12) := box13231_7_gram8_rightRows.map Grid.ofRows
private theorem box13231_7_gram8_right_eq : splitChild? row13231Orientation.signs box13231_7_gram8_run0 0 0 3 4 (35370124038185) true = box13231_7_gram8_right := by decide +kernel

private def box13231_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram8_left.bind (run row13231Orientation.signs 25 0x709690767043605276a1617065a454b370b371838143b04350436052b3a7a5b465a4a584a37454b384739043504390414031))).map Grid.toRows)
private def box13231_7_gram9_run0 : Option (Grid 12) := box13231_7_gram9_run0Rows.map Grid.ofRows
private theorem box13231_7_gram9_run0_eq : (box13231_7_gram8_left.bind (run row13231Orientation.signs 25 0x709690767043605276a1617065a454b370b371838143b04350436052b3a7a5b465a4a584a37454b384739043504390414031)) = box13231_7_gram9_run0 := by decide +kernel

private theorem box13231_7_gram9_run : box13231_7_gram8_left.bind (run row13231Orientation.signs 25 0x709690767043605276a1617065a454b370b371838143b04350436052b3a7a5b465a4a584a37454b384739043504390414031) = box13231_7_gram9_run0 :=
  box13231_7_gram9_run0_eq

def box13231_7_gram9 : Tree 12 := .close 25 0x709690767043605276a1617065a454b370b371838143b04350436052b3a7a5b465a4a584a37454b384739043504390414031
private theorem box13231_7_gram9_checked : box13231_7_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram9_run (by decide +kernel)

private def box13231_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram8_right.bind (run row13231Orientation.signs 22 0x76106197605276a1617065a4a5b365b354b37183814370436052b3a7a3b4a5847084a3748473804350434031))).map Grid.toRows)
private def box13231_7_gram10_run0 : Option (Grid 12) := box13231_7_gram10_run0Rows.map Grid.ofRows
private theorem box13231_7_gram10_run0_eq : (box13231_7_gram8_right.bind (run row13231Orientation.signs 22 0x76106197605276a1617065a4a5b365b354b37183814370436052b3a7a3b4a5847084a3748473804350434031)) = box13231_7_gram10_run0 := by decide +kernel

private theorem box13231_7_gram10_run : box13231_7_gram8_right.bind (run row13231Orientation.signs 22 0x76106197605276a1617065a4a5b365b354b37183814370436052b3a7a3b4a5847084a3748473804350434031) = box13231_7_gram10_run0 :=
  box13231_7_gram10_run0_eq

def box13231_7_gram10 : Tree 12 := .close 22 0x76106197605276a1617065a4a5b365b354b37183814370436052b3a7a3b4a5847084a3748473804350434031
private theorem box13231_7_gram10_checked : box13231_7_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram10_run (by decide +kernel)

def box13231_7_gram8 : Tree 12 := .split 13 0x65b363b9b6a476a4619463a76497a5b4a3b4ba74937491748473 3 4 (35370124038185) box13231_7_gram9 box13231_7_gram10
private theorem box13231_7_gram8_checked : box13231_7_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram8_run box13231_7_gram8_left_eq box13231_7_gram8_right_eq box13231_7_gram9_checked box13231_7_gram10_checked

private def box13231_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram7_right.bind (run row13231Orientation.signs 32 0x9780971070969076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b465a454b370436052a5b7b3a7a3b465a470b3a0737543b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543))).map Grid.toRows)
private def box13231_7_gram11_run0 : Option (Grid 12) := box13231_7_gram11_run0Rows.map Grid.ofRows
private theorem box13231_7_gram11_run0_eq : (box13231_7_gram7_right.bind (run row13231Orientation.signs 32 0x9780971070969076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b465a454b370436052a5b7b3a7a3b465a470b3a0737543b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543)) = box13231_7_gram11_run0 := by decide +kernel

private def box13231_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram11_run0.bind (run row13231Orientation.signs 18 0x9780971070969076605276a160716170619790a665a454b35043605276a1a07190716170))).map Grid.toRows)
private def box13231_7_gram11_run32 : Option (Grid 12) := box13231_7_gram11_run32Rows.map Grid.ofRows
private theorem box13231_7_gram11_run32_eq : (box13231_7_gram11_run0.bind (run row13231Orientation.signs 18 0x9780971070969076605276a160716170619790a665a454b35043605276a1a07190716170)) = box13231_7_gram11_run32 := by decide +kernel

private theorem box13231_7_gram11_run : box13231_7_gram7_right.bind (run row13231Orientation.signs 50 0x9780971070969076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b465a454b370436052a5b7b3a7a3b465a470b3a0737543b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543) = box13231_7_gram11_run32 :=
  run_from_eq row13231Orientation.signs 32 18 0x9780971070969076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b465a454b370436052a5b7b3a7a3b465a470b3a0737543b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543 box13231_7_gram11_run0_eq (box13231_7_gram11_run32_eq)

def box13231_7_gram11 : Tree 12 := .close 50 0x9780971070969076605276a160716170619790a665a454b35043605276a1a071907161706120a5b7b3a775b4a3b465a454b370436052a5b7b3a7a3b465a470b3a0737543b0435043a5b7b3a775b4a3b4b05454b3a9b7b3a776a46194ba74a37491747543
private theorem box13231_7_gram11_checked : box13231_7_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram11_run (by decide +kernel)

def box13231_7_gram7 : Tree 12 := .split 6 0xb0545043a3b454b390414031 4 7 (-128961093759041) box13231_7_gram8 box13231_7_gram11
private theorem box13231_7_gram7_checked : box13231_7_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram7_run box13231_7_gram7_left_eq box13231_7_gram7_right_eq box13231_7_gram8_checked box13231_7_gram11_checked

private def box13231_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b05454b384734031))).map Grid.toRows)
private def box13231_7_gram12_run0 : Option (Grid 12) := box13231_7_gram12_run0Rows.map Grid.ofRows
private theorem box13231_7_gram12_run0_eq : (box13231_7_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b05454b384734031)) = box13231_7_gram12_run0 := by decide +kernel

private theorem box13231_7_gram12_run : box13231_7_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b05454b384734031) = box13231_7_gram12_run0 :=
  box13231_7_gram12_run0_eq

private def box13231_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram12_run0 0 0 4 7 (-128961093759041) false).map Grid.toRows)
private def box13231_7_gram12_left : Option (Grid 12) := box13231_7_gram12_leftRows.map Grid.ofRows
private theorem box13231_7_gram12_left_eq : splitChild? row13231Orientation.signs box13231_7_gram12_run0 0 0 4 7 (-128961093759041) false = box13231_7_gram12_left := by decide +kernel

private def box13231_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram12_run0 0 0 4 7 (-128961093759041) true).map Grid.toRows)
private def box13231_7_gram12_right : Option (Grid 12) := box13231_7_gram12_rightRows.map Grid.ofRows
private theorem box13231_7_gram12_right_eq : splitChild? row13231Orientation.signs box13231_7_gram12_run0 0 0 4 7 (-128961093759041) true = box13231_7_gram12_right := by decide +kernel

private def box13231_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram12_left.bind (run row13231Orientation.signs 32 0x613063106398609886b7619790b6b653b043605276a161806170864065206398609886b790a6b6a476a461946094508465b354b364806380864063a76052a3b7b387508465b354b3b8a35043907163b986b7a3b7b3a763a7b387a3b4b6a476a4a0847084b8a37183814380439031a9b7a3b7b3a76497a9b4a3b4a0b4b8a49384ba749374917481748473))).map Grid.toRows)
private def box13231_7_gram13_run0 : Option (Grid 12) := box13231_7_gram13_run0Rows.map Grid.ofRows
private theorem box13231_7_gram13_run0_eq : (box13231_7_gram12_left.bind (run row13231Orientation.signs 32 0x613063106398609886b7619790b6b653b043605276a161806170864065206398609886b790a6b6a476a461946094508465b354b364806380864063a76052a3b7b387508465b354b3b8a35043907163b986b7a3b7b3a763a7b387a3b4b6a476a4a0847084b8a37183814380439031a9b7a3b7b3a76497a9b4a3b4a0b4b8a49384ba749374917481748473)) = box13231_7_gram13_run0 := by decide +kernel

private def box13231_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram13_run0.bind (run row13231Orientation.signs 32 0x613063106398609886b7619790b6b653b043605276a161806170864065206398609886b790a6b6a476a461946094508465b354b364806380864063a76052a3b7b387508465b354b3b8a3))).map Grid.toRows)
private def box13231_7_gram13_run32 : Option (Grid 12) := box13231_7_gram13_run32Rows.map Grid.ofRows
private theorem box13231_7_gram13_run32_eq : (box13231_7_gram13_run0.bind (run row13231Orientation.signs 32 0x613063106398609886b7619790b6b653b043605276a161806170864065206398609886b790a6b6a476a461946094508465b354b364806380864063a76052a3b7b387508465b354b3b8a3)) = box13231_7_gram13_run32 := by decide +kernel

private def box13231_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram13_run32.bind (run row13231Orientation.signs 5 0x613063106398609886b7))).map Grid.toRows)
private def box13231_7_gram13_run64 : Option (Grid 12) := box13231_7_gram13_run64Rows.map Grid.ofRows
private theorem box13231_7_gram13_run64_eq : (box13231_7_gram13_run32.bind (run row13231Orientation.signs 5 0x613063106398609886b7)) = box13231_7_gram13_run64 := by decide +kernel

private theorem box13231_7_gram13_run : box13231_7_gram12_left.bind (run row13231Orientation.signs 69 0x613063106398609886b7619790b6b653b043605276a161806170864065206398609886b790a6b6a476a461946094508465b354b364806380864063a76052a3b7b387508465b354b3b8a35043907163b986b7a3b7b3a763a7b387a3b4b6a476a4a0847084b8a37183814380439031a9b7a3b7b3a76497a9b4a3b4a0b4b8a49384ba749374917481748473) = box13231_7_gram13_run64 :=
  run_from_eq row13231Orientation.signs 32 37 0x613063106398609886b7619790b6b653b043605276a161806170864065206398609886b790a6b6a476a461946094508465b354b364806380864063a76052a3b7b387508465b354b3b8a35043907163b986b7a3b7b3a763a7b387a3b4b6a476a4a0847084b8a37183814380439031a9b7a3b7b3a76497a9b4a3b4a0b4b8a49384ba749374917481748473 box13231_7_gram13_run0_eq (run_from_eq row13231Orientation.signs 32 5 0x613063106398609886b7619790b6b653b043605276a161806170864065206398609886b790a6b6a476a461946094508465b354b364806380864063a76052a3b7b387508465b354b3b8a3 box13231_7_gram13_run32_eq (box13231_7_gram13_run64_eq))

def box13231_7_gram13 : Tree 12 := .close 69 0x613063106398609886b7619790b6b653b043605276a161806170864065206398609886b790a6b6a476a461946094508465b354b364806380864063a76052a3b7b387508465b354b3b8a35043907163b986b7a3b7b3a763a7b387a3b4b6a476a4a0847084b8a37183814380439031a9b7a3b7b3a76497a9b4a3b4a0b4b8a49384ba749374917481748473
private theorem box13231_7_gram13_checked : box13231_7_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram13_run (by decide +kernel)

private def box13231_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram12_right.bind (run row13231Orientation.signs 5 0xb6a476a46194ba749174))).map Grid.toRows)
private def box13231_7_gram14_run0 : Option (Grid 12) := box13231_7_gram14_run0Rows.map Grid.ofRows
private theorem box13231_7_gram14_run0_eq : (box13231_7_gram12_right.bind (run row13231Orientation.signs 5 0xb6a476a46194ba749174)) = box13231_7_gram14_run0 := by decide +kernel

private theorem box13231_7_gram14_run : box13231_7_gram12_right.bind (run row13231Orientation.signs 5 0xb6a476a46194ba749174) = box13231_7_gram14_run0 :=
  box13231_7_gram14_run0_eq

private def box13231_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram14_run0 0 0 3 4 (63817169168995) false).map Grid.toRows)
private def box13231_7_gram14_left : Option (Grid 12) := box13231_7_gram14_leftRows.map Grid.ofRows
private theorem box13231_7_gram14_left_eq : splitChild? row13231Orientation.signs box13231_7_gram14_run0 0 0 3 4 (63817169168995) false = box13231_7_gram14_left := by decide +kernel

private def box13231_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram14_run0 0 0 3 4 (63817169168995) true).map Grid.toRows)
private def box13231_7_gram14_right : Option (Grid 12) := box13231_7_gram14_rightRows.map Grid.ofRows
private theorem box13231_7_gram14_right_eq : splitChild? row13231Orientation.signs box13231_7_gram14_run0 0 0 3 4 (63817169168995) true = box13231_7_gram14_right := by decide +kernel

private def box13231_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram14_left.bind (run row13231Orientation.signs 31 0x60526071619765b376a163a0617061206074605276a1a1b4a0b465b3b143b043504363b9b3a763a7b1a7a374a17454b371838143a3b4b374847370434031))).map Grid.toRows)
private def box13231_7_gram15_run0 : Option (Grid 12) := box13231_7_gram15_run0Rows.map Grid.ofRows
private theorem box13231_7_gram15_run0_eq : (box13231_7_gram14_left.bind (run row13231Orientation.signs 31 0x60526071619765b376a163a0617061206074605276a1a1b4a0b465b3b143b043504363b9b3a763a7b1a7a374a17454b371838143a3b4b374847370434031)) = box13231_7_gram15_run0 := by decide +kernel

private theorem box13231_7_gram15_run : box13231_7_gram14_left.bind (run row13231Orientation.signs 31 0x60526071619765b376a163a0617061206074605276a1a1b4a0b465b3b143b043504363b9b3a763a7b1a7a374a17454b371838143a3b4b374847370434031) = box13231_7_gram15_run0 :=
  box13231_7_gram15_run0_eq

def box13231_7_gram15 : Tree 12 := .close 31 0x60526071619765b376a163a0617061206074605276a1a1b4a0b465b3b143b043504363b9b3a763a7b1a7a374a17454b371838143a3b4b374847370434031
private theorem box13231_7_gram15_checked : box13231_7_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram15_run (by decide +kernel)

private def box13231_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram14_right.bind (run row13231Orientation.signs 32 0x432032b94298b38792a6a296b8a4a2b38273b253a97192b08240324072b9a8b7b38792a672a642a6a384a2b3b2534250b8403240a8b7b387b285a3b4a1b4b8a4a384508454b34253b143b043a971b84082403240a8b7b1a7b38742a6a1b4b07471837083b1438143904380435043b840b140a2304210a3b4a0b49384937454b38473b043804390414031))).map Grid.toRows)
private def box13231_7_gram16_run0 : Option (Grid 12) := box13231_7_gram16_run0Rows.map Grid.ofRows
private theorem box13231_7_gram16_run0_eq : (box13231_7_gram14_right.bind (run row13231Orientation.signs 32 0x432032b94298b38792a6a296b8a4a2b38273b253a97192b08240324072b9a8b7b38792a672a642a6a384a2b3b2534250b8403240a8b7b387b285a3b4a1b4b8a4a384508454b34253b143b043a971b84082403240a8b7b1a7b38742a6a1b4b07471837083b1438143904380435043b840b140a2304210a3b4a0b49384937454b38473b043804390414031)) = box13231_7_gram16_run0 := by decide +kernel

private def box13231_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram16_run0.bind (run row13231Orientation.signs 32 0x432032b94298b38792a6a296b8a4a2b38273b253a97192b08240324072b9a8b7b38792a672a642a6a384a2b3b2534250b8403240a8b7b387b285a3b4a1b4b8a4a384508454b34253b143))).map Grid.toRows)
private def box13231_7_gram16_run32 : Option (Grid 12) := box13231_7_gram16_run32Rows.map Grid.ofRows
private theorem box13231_7_gram16_run32_eq : (box13231_7_gram16_run0.bind (run row13231Orientation.signs 32 0x432032b94298b38792a6a296b8a4a2b38273b253a97192b08240324072b9a8b7b38792a672a642a6a384a2b3b2534250b8403240a8b7b387b285a3b4a1b4b8a4a384508454b34253b143)) = box13231_7_gram16_run32 := by decide +kernel

private def box13231_7_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram16_run32.bind (run row13231Orientation.signs 5 0x432032b94298b38792a6))).map Grid.toRows)
private def box13231_7_gram16_run64 : Option (Grid 12) := box13231_7_gram16_run64Rows.map Grid.ofRows
private theorem box13231_7_gram16_run64_eq : (box13231_7_gram16_run32.bind (run row13231Orientation.signs 5 0x432032b94298b38792a6)) = box13231_7_gram16_run64 := by decide +kernel

private theorem box13231_7_gram16_run : box13231_7_gram14_right.bind (run row13231Orientation.signs 69 0x432032b94298b38792a6a296b8a4a2b38273b253a97192b08240324072b9a8b7b38792a672a642a6a384a2b3b2534250b8403240a8b7b387b285a3b4a1b4b8a4a384508454b34253b143b043a971b84082403240a8b7b1a7b38742a6a1b4b07471837083b1438143904380435043b840b140a2304210a3b4a0b49384937454b38473b043804390414031) = box13231_7_gram16_run64 :=
  run_from_eq row13231Orientation.signs 32 37 0x432032b94298b38792a6a296b8a4a2b38273b253a97192b08240324072b9a8b7b38792a672a642a6a384a2b3b2534250b8403240a8b7b387b285a3b4a1b4b8a4a384508454b34253b143b043a971b84082403240a8b7b1a7b38742a6a1b4b07471837083b1438143904380435043b840b140a2304210a3b4a0b49384937454b38473b043804390414031 box13231_7_gram16_run0_eq (run_from_eq row13231Orientation.signs 32 5 0x432032b94298b38792a6a296b8a4a2b38273b253a97192b08240324072b9a8b7b38792a672a642a6a384a2b3b2534250b8403240a8b7b387b285a3b4a1b4b8a4a384508454b34253b143 box13231_7_gram16_run32_eq (box13231_7_gram16_run64_eq))

def box13231_7_gram16 : Tree 12 := .close 69 0x432032b94298b38792a6a296b8a4a2b38273b253a97192b08240324072b9a8b7b38792a672a642a6a384a2b3b2534250b8403240a8b7b387b285a3b4a1b4b8a4a384508454b34253b143b043a971b84082403240a8b7b1a7b38742a6a1b4b07471837083b1438143904380435043b840b140a2304210a3b4a0b49384937454b38473b043804390414031
private theorem box13231_7_gram16_checked : box13231_7_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram16_run (by decide +kernel)

def box13231_7_gram14 : Tree 12 := .split 5 0xb6a476a46194ba749174 3 4 (63817169168995) box13231_7_gram15 box13231_7_gram16
private theorem box13231_7_gram14_checked : box13231_7_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram14_run box13231_7_gram14_left_eq box13231_7_gram14_right_eq box13231_7_gram15_checked box13231_7_gram16_checked

def box13231_7_gram12 : Tree 12 := .split 7 0x708380439374b05454b384734031 4 7 (-128961093759041) box13231_7_gram13 box13231_7_gram14
private theorem box13231_7_gram12_checked : box13231_7_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram12_run box13231_7_gram12_left_eq box13231_7_gram12_right_eq box13231_7_gram13_checked box13231_7_gram14_checked

def box13231_7_gram6 : Tree 12 := .split 1 0xba74 3 4 (49593646603590) box13231_7_gram7 box13231_7_gram12
private theorem box13231_7_gram6_checked : box13231_7_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram6_run box13231_7_gram6_left_eq box13231_7_gram6_right_eq box13231_7_gram7_checked box13231_7_gram12_checked

def box13231_7_gram2 : Tree 12 := .split 0 0x0 4 7 (-143977201584703) box13231_7_gram3 box13231_7_gram6
private theorem box13231_7_gram2_checked : box13231_7_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram2_run box13231_7_gram2_left_eq box13231_7_gram2_right_eq box13231_7_gram3_checked box13231_7_gram6_checked

private def box13231_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram1_right.bind (run row13231Orientation.signs 23 0xb387b187b8a38143a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704343109041403143109374a0414031))).map Grid.toRows)
private def box13231_7_gram17_run0 : Option (Grid 12) := box13231_7_gram17_run0Rows.map Grid.ofRows
private theorem box13231_7_gram17_run0_eq : (box13231_7_gram1_right.bind (run row13231Orientation.signs 23 0xb387b187b8a38143a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704343109041403143109374a0414031)) = box13231_7_gram17_run0 := by decide +kernel

private theorem box13231_7_gram17_run : box13231_7_gram1_right.bind (run row13231Orientation.signs 23 0xb387b187b8a38143a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704343109041403143109374a0414031) = box13231_7_gram17_run0 :=
  box13231_7_gram17_run0_eq

private def box13231_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram17_run0 0 0 3 4 (94134787880594) false).map Grid.toRows)
private def box13231_7_gram17_left : Option (Grid 12) := box13231_7_gram17_leftRows.map Grid.ofRows
private theorem box13231_7_gram17_left_eq : splitChild? row13231Orientation.signs box13231_7_gram17_run0 0 0 3 4 (94134787880594) false = box13231_7_gram17_left := by decide +kernel

private def box13231_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram17_run0 0 0 3 4 (94134787880594) true).map Grid.toRows)
private def box13231_7_gram17_right : Option (Grid 12) := box13231_7_gram17_rightRows.map Grid.ofRows
private theorem box13231_7_gram17_right_eq : splitChild? row13231Orientation.signs box13231_7_gram17_run0 0 0 3 4 (94134787880594) true = box13231_7_gram17_right := by decide +kernel

private def box13231_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram17_left.bind (run row13231Orientation.signs 32 0xb052b290b94092a6508454b3a2b3b253b04390b2a9713240a3b7b38792a642a6b285a1b4b8a49184b1438143b043a97182a0b840a23071304210a8b7b1a7b387a3b4a1b4a0b47084ba74b874917474838473b143b0439043804370434031))).map Grid.toRows)
private def box13231_7_gram18_run0 : Option (Grid 12) := box13231_7_gram18_run0Rows.map Grid.ofRows
private theorem box13231_7_gram18_run0_eq : (box13231_7_gram17_left.bind (run row13231Orientation.signs 32 0xb052b290b94092a6508454b3a2b3b253b04390b2a9713240a3b7b38792a642a6b285a1b4b8a49184b1438143b043a97182a0b840a23071304210a8b7b1a7b387a3b4a1b4a0b47084ba74b874917474838473b143b0439043804370434031)) = box13231_7_gram18_run0 := by decide +kernel

private def box13231_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram18_run0.bind (run row13231Orientation.signs 15 0xb052b290b94092a6508454b3a2b3b253b04390b2a9713240a3b7b38792a6))).map Grid.toRows)
private def box13231_7_gram18_run32 : Option (Grid 12) := box13231_7_gram18_run32Rows.map Grid.ofRows
private theorem box13231_7_gram18_run32_eq : (box13231_7_gram18_run0.bind (run row13231Orientation.signs 15 0xb052b290b94092a6508454b3a2b3b253b04390b2a9713240a3b7b38792a6)) = box13231_7_gram18_run32 := by decide +kernel

private theorem box13231_7_gram18_run : box13231_7_gram17_left.bind (run row13231Orientation.signs 47 0xb052b290b94092a6508454b3a2b3b253b04390b2a9713240a3b7b38792a642a6b285a1b4b8a49184b1438143b043a97182a0b840a23071304210a8b7b1a7b387a3b4a1b4a0b47084ba74b874917474838473b143b0439043804370434031) = box13231_7_gram18_run32 :=
  run_from_eq row13231Orientation.signs 32 15 0xb052b290b94092a6508454b3a2b3b253b04390b2a9713240a3b7b38792a642a6b285a1b4b8a49184b1438143b043a97182a0b840a23071304210a8b7b1a7b387a3b4a1b4a0b47084ba74b874917474838473b143b0439043804370434031 box13231_7_gram18_run0_eq (box13231_7_gram18_run32_eq)

def box13231_7_gram18 : Tree 12 := .close 47 0xb052b290b94092a6508454b3a2b3b253b04390b2a9713240a3b7b38792a642a6b285a1b4b8a49184b1438143b043a97182a0b840a23071304210a8b7b1a7b387a3b4a1b4a0b47084ba74b874917474838473b143b0439043804370434031
private theorem box13231_7_gram18_checked : box13231_7_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram18_run (by decide +kernel)

private def box13231_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram17_right.bind (run row13231Orientation.signs 1 0x7043))).map Grid.toRows)
private def box13231_7_gram19_run0 : Option (Grid 12) := box13231_7_gram19_run0Rows.map Grid.ofRows
private theorem box13231_7_gram19_run0_eq : (box13231_7_gram17_right.bind (run row13231Orientation.signs 1 0x7043)) = box13231_7_gram19_run0 := by decide +kernel

private theorem box13231_7_gram19_run : box13231_7_gram17_right.bind (run row13231Orientation.signs 1 0x7043) = box13231_7_gram19_run0 :=
  box13231_7_gram19_run0_eq

def box13231_7_gram19 : Tree 12 := .close 1 0x7043
private theorem box13231_7_gram19_checked : box13231_7_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram19_run (by decide +kernel)

def box13231_7_gram17 : Tree 12 := .split 23 0xb387b187b8a38143a3b7b0a7a3b4a0b4b8a4a0847084ba7474838473b043704343109041403143109374a0414031 3 4 (94134787880594) box13231_7_gram18 box13231_7_gram19
private theorem box13231_7_gram17_checked : box13231_7_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram17_run box13231_7_gram17_left_eq box13231_7_gram17_right_eq box13231_7_gram18_checked box13231_7_gram19_checked

def box13231_7_gram1 : Tree 12 := .split 2 0x64974371 3 4 (78040691734400) box13231_7_gram2 box13231_7_gram17
theorem box13231_7_gram1_checked : box13231_7_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_7_gram1_run box13231_7_gram1_left_eq box13231_7_gram1_right_eq box13231_7_gram2_checked box13231_7_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
