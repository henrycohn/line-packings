module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box03.Bounds

/-! # Gram checks for row 13231 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram1_left.bind (run row13231Orientation.signs 2 0x64977584))).map Grid.toRows)
private def box13231_3_gram2_run0 : Option (Grid 12) := box13231_3_gram2_run0Rows.map Grid.ofRows
private theorem box13231_3_gram2_run0_eq : (box13231_3_gram1_left.bind (run row13231Orientation.signs 2 0x64977584)) = box13231_3_gram2_run0 := by decide +kernel

private theorem box13231_3_gram2_run : box13231_3_gram1_left.bind (run row13231Orientation.signs 2 0x64977584) = box13231_3_gram2_run0 :=
  box13231_3_gram2_run0_eq

private def box13231_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram2_run0 0 0 3 4 (63937605559042) false).map Grid.toRows)
private def box13231_3_gram2_left : Option (Grid 12) := box13231_3_gram2_leftRows.map Grid.ofRows
private theorem box13231_3_gram2_left_eq : splitChild? row13231Orientation.signs box13231_3_gram2_run0 0 0 3 4 (63937605559042) false = box13231_3_gram2_left := by decide +kernel

private def box13231_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram2_run0 0 0 3 4 (63937605559042) true).map Grid.toRows)
private def box13231_3_gram2_right : Option (Grid 12) := box13231_3_gram2_rightRows.map Grid.ofRows
private theorem box13231_3_gram2_right_eq : splitChild? row13231Orientation.signs box13231_3_gram2_run0 0 0 3 4 (63937605559042) true = box13231_3_gram2_right := by decide +kernel

private def box13231_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031))).map Grid.toRows)
private def box13231_3_gram3_run0 : Option (Grid 12) := box13231_3_gram3_run0Rows.map Grid.ofRows
private theorem box13231_3_gram3_run0_eq : (box13231_3_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031)) = box13231_3_gram3_run0 := by decide +kernel

private theorem box13231_3_gram3_run : box13231_3_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031) = box13231_3_gram3_run0 :=
  box13231_3_gram3_run0_eq

private def box13231_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram3_run0 0 0 4 7 (-140038457971449) false).map Grid.toRows)
private def box13231_3_gram3_left : Option (Grid 12) := box13231_3_gram3_leftRows.map Grid.ofRows
private theorem box13231_3_gram3_left_eq : splitChild? row13231Orientation.signs box13231_3_gram3_run0 0 0 4 7 (-140038457971449) false = box13231_3_gram3_left := by decide +kernel

private def box13231_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram3_run0 0 0 4 7 (-140038457971449) true).map Grid.toRows)
private def box13231_3_gram3_right : Option (Grid 12) := box13231_3_gram3_rightRows.map Grid.ofRows
private theorem box13231_3_gram3_right_eq : splitChild? row13231Orientation.signs box13231_3_gram3_run0 0 0 4 7 (-140038457971449) true = box13231_3_gram3_right := by decide +kernel

private def box13231_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram3_left.bind (run row13231Orientation.signs 7 0x76a4619464979374917481748473))).map Grid.toRows)
private def box13231_3_gram4_run0 : Option (Grid 12) := box13231_3_gram4_run0Rows.map Grid.ofRows
private theorem box13231_3_gram4_run0_eq : (box13231_3_gram3_left.bind (run row13231Orientation.signs 7 0x76a4619464979374917481748473)) = box13231_3_gram4_run0 := by decide +kernel

private theorem box13231_3_gram4_run : box13231_3_gram3_left.bind (run row13231Orientation.signs 7 0x76a4619464979374917481748473) = box13231_3_gram4_run0 :=
  box13231_3_gram4_run0_eq

private def box13231_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram4_run0 0 0 3 4 (40382935357842) false).map Grid.toRows)
private def box13231_3_gram4_left : Option (Grid 12) := box13231_3_gram4_leftRows.map Grid.ofRows
private theorem box13231_3_gram4_left_eq : splitChild? row13231Orientation.signs box13231_3_gram4_run0 0 0 3 4 (40382935357842) false = box13231_3_gram4_left := by decide +kernel

private def box13231_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram4_run0 0 0 3 4 (40382935357842) true).map Grid.toRows)
private def box13231_3_gram4_right : Option (Grid 12) := box13231_3_gram4_rightRows.map Grid.ofRows
private theorem box13231_3_gram4_right_eq : splitChild? row13231Orientation.signs box13231_3_gram4_run0 0 0 3 4 (40382935357842) true = box13231_3_gram4_right := by decide +kernel

private def box13231_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram4_left.bind (run row13231Orientation.signs 32 0x4085807370635062605276a165a160717061638061707160864064a76197605276a165a1617051206197605276a1613050436052a5b465a4538454b35143504365a15120a5b45384708465b354b37183814351438043504363b963a7b6a4a584a38493845384ba7454b3748384734031))).map Grid.toRows)
private def box13231_3_gram5_run0 : Option (Grid 12) := box13231_3_gram5_run0Rows.map Grid.ofRows
private theorem box13231_3_gram5_run0_eq : (box13231_3_gram4_left.bind (run row13231Orientation.signs 32 0x4085807370635062605276a165a160717061638061707160864064a76197605276a165a1617051206197605276a1613050436052a5b465a4538454b35143504365a15120a5b45384708465b354b37183814351438043504363b963a7b6a4a584a38493845384ba7454b3748384734031)) = box13231_3_gram5_run0 := by decide +kernel

private def box13231_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram5_run0.bind (run row13231Orientation.signs 24 0x4085807370635062605276a165a160717061638061707160864064a76197605276a165a1617051206197605276a16130))).map Grid.toRows)
private def box13231_3_gram5_run32 : Option (Grid 12) := box13231_3_gram5_run32Rows.map Grid.ofRows
private theorem box13231_3_gram5_run32_eq : (box13231_3_gram5_run0.bind (run row13231Orientation.signs 24 0x4085807370635062605276a165a160717061638061707160864064a76197605276a165a1617051206197605276a16130)) = box13231_3_gram5_run32 := by decide +kernel

private theorem box13231_3_gram5_run : box13231_3_gram4_left.bind (run row13231Orientation.signs 56 0x4085807370635062605276a165a160717061638061707160864064a76197605276a165a1617051206197605276a1613050436052a5b465a4538454b35143504365a15120a5b45384708465b354b37183814351438043504363b963a7b6a4a584a38493845384ba7454b3748384734031) = box13231_3_gram5_run32 :=
  run_from_eq row13231Orientation.signs 32 24 0x4085807370635062605276a165a160717061638061707160864064a76197605276a165a1617051206197605276a1613050436052a5b465a4538454b35143504365a15120a5b45384708465b354b37183814351438043504363b963a7b6a4a584a38493845384ba7454b3748384734031 box13231_3_gram5_run0_eq (box13231_3_gram5_run32_eq)

def box13231_3_gram5 : Tree 12 := .close 56 0x4085807370635062605276a165a160717061638061707160864064a76197605276a165a1617051206197605276a1613050436052a5b465a4538454b35143504365a15120a5b45384708465b354b37183814351438043504363b963a7b6a4a584a38493845384ba7454b3748384734031
private theorem box13231_3_gram5_checked : box13231_3_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram5_run (by decide +kernel)

private def box13231_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram4_right.bind (run row13231Orientation.signs 32 0x70969076605276a1907160716170a184708465b371838143804370435043605276a16071903163b963a7b6a476a4a384538470845084ba7493747483718370838473814380434031))).map Grid.toRows)
private def box13231_3_gram6_run0 : Option (Grid 12) := box13231_3_gram6_run0Rows.map Grid.ofRows
private theorem box13231_3_gram6_run0_eq : (box13231_3_gram4_right.bind (run row13231Orientation.signs 32 0x70969076605276a1907160716170a184708465b371838143804370435043605276a16071903163b963a7b6a476a4a384538470845084ba7493747483718370838473814380434031)) = box13231_3_gram6_run0 := by decide +kernel

private def box13231_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram6_run0.bind (run row13231Orientation.signs 4 0x70969076605276a1))).map Grid.toRows)
private def box13231_3_gram6_run32 : Option (Grid 12) := box13231_3_gram6_run32Rows.map Grid.ofRows
private theorem box13231_3_gram6_run32_eq : (box13231_3_gram6_run0.bind (run row13231Orientation.signs 4 0x70969076605276a1)) = box13231_3_gram6_run32 := by decide +kernel

private theorem box13231_3_gram6_run : box13231_3_gram4_right.bind (run row13231Orientation.signs 36 0x70969076605276a1907160716170a184708465b371838143804370435043605276a16071903163b963a7b6a476a4a384538470845084ba7493747483718370838473814380434031) = box13231_3_gram6_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x70969076605276a1907160716170a184708465b371838143804370435043605276a16071903163b963a7b6a476a4a384538470845084ba7493747483718370838473814380434031 box13231_3_gram6_run0_eq (box13231_3_gram6_run32_eq)

def box13231_3_gram6 : Tree 12 := .close 36 0x70969076605276a1907160716170a184708465b371838143804370435043605276a16071903163b963a7b6a476a4a384538470845084ba7493747483718370838473814380434031
private theorem box13231_3_gram6_checked : box13231_3_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram6_run (by decide +kernel)

def box13231_3_gram4 : Tree 12 := .split 7 0x76a4619464979374917481748473 3 4 (40382935357842) box13231_3_gram5 box13231_3_gram6
private theorem box13231_3_gram4_checked : box13231_3_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram4_run box13231_3_gram4_left_eq box13231_3_gram4_right_eq box13231_3_gram5_checked box13231_3_gram6_checked

private theorem box13231_3_gram7_run : box13231_3_gram3_right.bind (run row13231Orientation.signs 0 0x0) = box13231_3_gram3_right :=
  run_from_zero row13231Orientation.signs 0 box13231_3_gram3_right

private def box13231_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram3_right 0 0 3 4 (40382935357842) false).map Grid.toRows)
private def box13231_3_gram7_left : Option (Grid 12) := box13231_3_gram7_leftRows.map Grid.ofRows
private theorem box13231_3_gram7_left_eq : splitChild? row13231Orientation.signs box13231_3_gram3_right 0 0 3 4 (40382935357842) false = box13231_3_gram7_left := by decide +kernel

private def box13231_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram3_right 0 0 3 4 (40382935357842) true).map Grid.toRows)
private def box13231_3_gram7_right : Option (Grid 12) := box13231_3_gram7_rightRows.map Grid.ofRows
private theorem box13231_3_gram7_right_eq : splitChild? row13231Orientation.signs box13231_3_gram3_right 0 0 3 4 (40382935357842) true = box13231_3_gram7_right := by decide +kernel

private def box13231_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram7_left.bind (run row13231Orientation.signs 3 0xb05454b34031))).map Grid.toRows)
private def box13231_3_gram8_run0 : Option (Grid 12) := box13231_3_gram8_run0Rows.map Grid.ofRows
private theorem box13231_3_gram8_run0_eq : (box13231_3_gram7_left.bind (run row13231Orientation.signs 3 0xb05454b34031)) = box13231_3_gram8_run0 := by decide +kernel

private theorem box13231_3_gram8_run : box13231_3_gram7_left.bind (run row13231Orientation.signs 3 0xb05454b34031) = box13231_3_gram8_run0 :=
  box13231_3_gram8_run0_eq

private def box13231_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram8_run0 0 0 4 7 (-121941446837226) false).map Grid.toRows)
private def box13231_3_gram8_left : Option (Grid 12) := box13231_3_gram8_leftRows.map Grid.ofRows
private theorem box13231_3_gram8_left_eq : splitChild? row13231Orientation.signs box13231_3_gram8_run0 0 0 4 7 (-121941446837226) false = box13231_3_gram8_left := by decide +kernel

private def box13231_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram8_run0 0 0 4 7 (-121941446837226) true).map Grid.toRows)
private def box13231_3_gram8_right : Option (Grid 12) := box13231_3_gram8_rightRows.map Grid.ofRows
private theorem box13231_3_gram8_right_eq : splitChild? row13231Orientation.signs box13231_3_gram8_run0 0 0 4 7 (-121941446837226) true = box13231_3_gram8_right := by decide +kernel

private def box13231_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram8_left.bind (run row13231Orientation.signs 17 0x54b370b3b043a5b7b3a775b4a3b47543b3a7a3b4b6a476a4a9b7b3a76497a3b4ba74))).map Grid.toRows)
private def box13231_3_gram9_run0 : Option (Grid 12) := box13231_3_gram9_run0Rows.map Grid.ofRows
private theorem box13231_3_gram9_run0_eq : (box13231_3_gram8_left.bind (run row13231Orientation.signs 17 0x54b370b3b043a5b7b3a775b4a3b47543b3a7a3b4b6a476a4a9b7b3a76497a3b4ba74)) = box13231_3_gram9_run0 := by decide +kernel

private theorem box13231_3_gram9_run : box13231_3_gram8_left.bind (run row13231Orientation.signs 17 0x54b370b3b043a5b7b3a775b4a3b47543b3a7a3b4b6a476a4a9b7b3a76497a3b4ba74) = box13231_3_gram9_run0 :=
  box13231_3_gram9_run0_eq

private def box13231_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram9_run0 0 0 3 4 (28605600257242) false).map Grid.toRows)
private def box13231_3_gram9_left : Option (Grid 12) := box13231_3_gram9_leftRows.map Grid.ofRows
private theorem box13231_3_gram9_left_eq : splitChild? row13231Orientation.signs box13231_3_gram9_run0 0 0 3 4 (28605600257242) false = box13231_3_gram9_left := by decide +kernel

private def box13231_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram9_run0 0 0 3 4 (28605600257242) true).map Grid.toRows)
private def box13231_3_gram9_right : Option (Grid 12) := box13231_3_gram9_rightRows.map Grid.ofRows
private theorem box13231_3_gram9_right_eq : splitChild? row13231Orientation.signs box13231_3_gram9_run0 0 0 3 4 (28605600257242) true = box13231_3_gram9_right := by decide +kernel

private def box13231_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram9_left.bind (run row13231Orientation.signs 19 0x976076406430632063a790a66052a071907165a4a584a37454b38473a0737043504390414031))).map Grid.toRows)
private def box13231_3_gram10_run0 : Option (Grid 12) := box13231_3_gram10_run0Rows.map Grid.ofRows
private theorem box13231_3_gram10_run0_eq : (box13231_3_gram9_left.bind (run row13231Orientation.signs 19 0x976076406430632063a790a66052a071907165a4a584a37454b38473a0737043504390414031)) = box13231_3_gram10_run0 := by decide +kernel

private theorem box13231_3_gram10_run : box13231_3_gram9_left.bind (run row13231Orientation.signs 19 0x976076406430632063a790a66052a071907165a4a584a37454b38473a0737043504390414031) = box13231_3_gram10_run0 :=
  box13231_3_gram10_run0_eq

def box13231_3_gram10 : Tree 12 := .close 19 0x976076406430632063a790a66052a071907165a4a584a37454b38473a0737043504390414031
private theorem box13231_3_gram10_checked : box13231_3_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram10_run (by decide +kernel)

private def box13231_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram9_right.bind (run row13231Orientation.signs 32 0x4096609490626052907192b092a690a665a465b354b371838143b0436052a0719071a25121b0b2505140a5b7b3a763a7b1a775b46394a584a3749374a07460748473a0735143b0437043504390414031))).map Grid.toRows)
private def box13231_3_gram11_run0 : Option (Grid 12) := box13231_3_gram11_run0Rows.map Grid.ofRows
private theorem box13231_3_gram11_run0_eq : (box13231_3_gram9_right.bind (run row13231Orientation.signs 32 0x4096609490626052907192b092a690a665a465b354b371838143b0436052a0719071a25121b0b2505140a5b7b3a763a7b1a775b46394a584a3749374a07460748473a0735143b0437043504390414031)) = box13231_3_gram11_run0 := by decide +kernel

private def box13231_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram11_run0.bind (run row13231Orientation.signs 8 0x4096609490626052907192b092a690a6))).map Grid.toRows)
private def box13231_3_gram11_run32 : Option (Grid 12) := box13231_3_gram11_run32Rows.map Grid.ofRows
private theorem box13231_3_gram11_run32_eq : (box13231_3_gram11_run0.bind (run row13231Orientation.signs 8 0x4096609490626052907192b092a690a6)) = box13231_3_gram11_run32 := by decide +kernel

private theorem box13231_3_gram11_run : box13231_3_gram9_right.bind (run row13231Orientation.signs 40 0x4096609490626052907192b092a690a665a465b354b371838143b0436052a0719071a25121b0b2505140a5b7b3a763a7b1a775b46394a584a3749374a07460748473a0735143b0437043504390414031) = box13231_3_gram11_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x4096609490626052907192b092a690a665a465b354b371838143b0436052a0719071a25121b0b2505140a5b7b3a763a7b1a775b46394a584a3749374a07460748473a0735143b0437043504390414031 box13231_3_gram11_run0_eq (box13231_3_gram11_run32_eq)

def box13231_3_gram11 : Tree 12 := .close 40 0x4096609490626052907192b092a690a665a465b354b371838143b0436052a0719071a25121b0b2505140a5b7b3a763a7b1a775b46394a584a3749374a07460748473a0735143b0437043504390414031
private theorem box13231_3_gram11_checked : box13231_3_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram11_run (by decide +kernel)

def box13231_3_gram9 : Tree 12 := .split 17 0x54b370b3b043a5b7b3a775b4a3b47543b3a7a3b4b6a476a4a9b7b3a76497a3b4ba74 3 4 (28605600257242) box13231_3_gram10 box13231_3_gram11
private theorem box13231_3_gram9_checked : box13231_3_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram9_run box13231_3_gram9_left_eq box13231_3_gram9_right_eq box13231_3_gram10_checked box13231_3_gram11_checked

private def box13231_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram8_right.bind (run row13231Orientation.signs 30 0x9076605276a190716170612090a6704350436052a031a3b4a1b4a0b465a4b17454b370b3b0439041a9b7a5b7b3a7b1a7a3b476a46194ba7491747543))).map Grid.toRows)
private def box13231_3_gram12_run0 : Option (Grid 12) := box13231_3_gram12_run0Rows.map Grid.ofRows
private theorem box13231_3_gram12_run0_eq : (box13231_3_gram8_right.bind (run row13231Orientation.signs 30 0x9076605276a190716170612090a6704350436052a031a3b4a1b4a0b465a4b17454b370b3b0439041a9b7a5b7b3a7b1a7a3b476a46194ba7491747543)) = box13231_3_gram12_run0 := by decide +kernel

private theorem box13231_3_gram12_run : box13231_3_gram8_right.bind (run row13231Orientation.signs 30 0x9076605276a190716170612090a6704350436052a031a3b4a1b4a0b465a4b17454b370b3b0439041a9b7a5b7b3a7b1a7a3b476a46194ba7491747543) = box13231_3_gram12_run0 :=
  box13231_3_gram12_run0_eq

def box13231_3_gram12 : Tree 12 := .close 30 0x9076605276a190716170612090a6704350436052a031a3b4a1b4a0b465a4b17454b370b3b0439041a9b7a5b7b3a7b1a7a3b476a46194ba7491747543
private theorem box13231_3_gram12_checked : box13231_3_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram12_run (by decide +kernel)

def box13231_3_gram8 : Tree 12 := .split 3 0xb05454b34031 4 7 (-121941446837226) box13231_3_gram9 box13231_3_gram12
private theorem box13231_3_gram8_checked : box13231_3_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram8_run box13231_3_gram8_left_eq box13231_3_gram8_right_eq box13231_3_gram9_checked box13231_3_gram12_checked

private def box13231_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram7_right.bind (run row13231Orientation.signs 5 0xb1405140b04350434031))).map Grid.toRows)
private def box13231_3_gram13_run0 : Option (Grid 12) := box13231_3_gram13_run0Rows.map Grid.ofRows
private theorem box13231_3_gram13_run0_eq : (box13231_3_gram7_right.bind (run row13231Orientation.signs 5 0xb1405140b04350434031)) = box13231_3_gram13_run0 := by decide +kernel

private theorem box13231_3_gram13_run : box13231_3_gram7_right.bind (run row13231Orientation.signs 5 0xb1405140b04350434031) = box13231_3_gram13_run0 :=
  box13231_3_gram13_run0_eq

private def box13231_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram13_run0 0 0 4 7 (-121941446837226) false).map Grid.toRows)
private def box13231_3_gram13_left : Option (Grid 12) := box13231_3_gram13_leftRows.map Grid.ofRows
private theorem box13231_3_gram13_left_eq : splitChild? row13231Orientation.signs box13231_3_gram13_run0 0 0 4 7 (-121941446837226) false = box13231_3_gram13_left := by decide +kernel

private def box13231_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram13_run0 0 0 4 7 (-121941446837226) true).map Grid.toRows)
private def box13231_3_gram13_right : Option (Grid 12) := box13231_3_gram13_rightRows.map Grid.ofRows
private theorem box13231_3_gram13_right_eq : splitChild? row13231Orientation.signs box13231_3_gram13_run0 0 0 4 7 (-121941446837226) true = box13231_3_gram13_right := by decide +kernel

private def box13231_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram13_left.bind (run row13231Orientation.signs 11 0xb6a476a4a5b3a9b76497a5b4a3b4b8a4ba7491748473))).map Grid.toRows)
private def box13231_3_gram14_run0 : Option (Grid 12) := box13231_3_gram14_run0Rows.map Grid.ofRows
private theorem box13231_3_gram14_run0_eq : (box13231_3_gram13_left.bind (run row13231Orientation.signs 11 0xb6a476a4a5b3a9b76497a5b4a3b4b8a4ba7491748473)) = box13231_3_gram14_run0 := by decide +kernel

private theorem box13231_3_gram14_run : box13231_3_gram13_left.bind (run row13231Orientation.signs 11 0xb6a476a4a5b3a9b76497a5b4a3b4b8a4ba7491748473) = box13231_3_gram14_run0 :=
  box13231_3_gram14_run0_eq

private def box13231_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram14_run0 0 0 3 4 (52160270458442) false).map Grid.toRows)
private def box13231_3_gram14_left : Option (Grid 12) := box13231_3_gram14_leftRows.map Grid.ofRows
private theorem box13231_3_gram14_left_eq : splitChild? row13231Orientation.signs box13231_3_gram14_run0 0 0 3 4 (52160270458442) false = box13231_3_gram14_left := by decide +kernel

private def box13231_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram14_run0 0 0 3 4 (52160270458442) true).map Grid.toRows)
private def box13231_3_gram14_right : Option (Grid 12) := box13231_3_gram14_rightRows.map Grid.ofRows
private theorem box13231_3_gram14_right_eq : splitChild? row13231Orientation.signs box13231_3_gram14_run0 0 0 3 4 (52160270458442) true = box13231_3_gram14_right := by decide +kernel

private def box13231_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram14_left.bind (run row13231Orientation.signs 32 0x432032b992a642a6a296a2b392b3b253a971b2503240b3a742a6a1b4a3747183b1438143a25142512150a3b4a1b4a5849384b17454b3718384738143514350434031))).map Grid.toRows)
private def box13231_3_gram15_run0 : Option (Grid 12) := box13231_3_gram15_run0Rows.map Grid.ofRows
private theorem box13231_3_gram15_run0_eq : (box13231_3_gram14_left.bind (run row13231Orientation.signs 32 0x432032b992a642a6a296a2b392b3b253a971b2503240b3a742a6a1b4a3747183b1438143a25142512150a3b4a1b4a5849384b17454b3718384738143514350434031)) = box13231_3_gram15_run0 := by decide +kernel

private def box13231_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram15_run0.bind (run row13231Orientation.signs 1 0x4320))).map Grid.toRows)
private def box13231_3_gram15_run32 : Option (Grid 12) := box13231_3_gram15_run32Rows.map Grid.ofRows
private theorem box13231_3_gram15_run32_eq : (box13231_3_gram15_run0.bind (run row13231Orientation.signs 1 0x4320)) = box13231_3_gram15_run32 := by decide +kernel

private theorem box13231_3_gram15_run : box13231_3_gram14_left.bind (run row13231Orientation.signs 33 0x432032b992a642a6a296a2b392b3b253a971b2503240b3a742a6a1b4a3747183b1438143a25142512150a3b4a1b4a5849384b17454b3718384738143514350434031) = box13231_3_gram15_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0x432032b992a642a6a296a2b392b3b253a971b2503240b3a742a6a1b4a3747183b1438143a25142512150a3b4a1b4a5849384b17454b3718384738143514350434031 box13231_3_gram15_run0_eq (box13231_3_gram15_run32_eq)

def box13231_3_gram15 : Tree 12 := .close 33 0x432032b992a642a6a296a2b392b3b253a971b2503240b3a742a6a1b4a3747183b1438143a25142512150a3b4a1b4a5849384b17454b3718384738143514350434031
private theorem box13231_3_gram15_checked : box13231_3_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram15_run (by decide +kernel)

private def box13231_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram14_right.bind (run row13231Orientation.signs 32 0xb052b29092a690a6a084508454b3a2b3b253b0436052a971a871b2503240b38742a6a1b4609465b37183b14381439043804342512150b840b140a23063b963a7b1a760a7a3b4a0b4a38493849374708384735143b04380437043504390414031))).map Grid.toRows)
private def box13231_3_gram16_run0 : Option (Grid 12) := box13231_3_gram16_run0Rows.map Grid.ofRows
private theorem box13231_3_gram16_run0_eq : (box13231_3_gram14_right.bind (run row13231Orientation.signs 32 0xb052b29092a690a6a084508454b3a2b3b253b0436052a971a871b2503240b38742a6a1b4609465b37183b14381439043804342512150b840b140a23063b963a7b1a760a7a3b4a0b4a38493849374708384735143b04380437043504390414031)) = box13231_3_gram16_run0 := by decide +kernel

private def box13231_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram16_run0.bind (run row13231Orientation.signs 16 0xb052b29092a690a6a084508454b3a2b3b253b0436052a971a871b2503240b387))).map Grid.toRows)
private def box13231_3_gram16_run32 : Option (Grid 12) := box13231_3_gram16_run32Rows.map Grid.ofRows
private theorem box13231_3_gram16_run32_eq : (box13231_3_gram16_run0.bind (run row13231Orientation.signs 16 0xb052b29092a690a6a084508454b3a2b3b253b0436052a971a871b2503240b387)) = box13231_3_gram16_run32 := by decide +kernel

private theorem box13231_3_gram16_run : box13231_3_gram14_right.bind (run row13231Orientation.signs 48 0xb052b29092a690a6a084508454b3a2b3b253b0436052a971a871b2503240b38742a6a1b4609465b37183b14381439043804342512150b840b140a23063b963a7b1a760a7a3b4a0b4a38493849374708384735143b04380437043504390414031) = box13231_3_gram16_run32 :=
  run_from_eq row13231Orientation.signs 32 16 0xb052b29092a690a6a084508454b3a2b3b253b0436052a971a871b2503240b38742a6a1b4609465b37183b14381439043804342512150b840b140a23063b963a7b1a760a7a3b4a0b4a38493849374708384735143b04380437043504390414031 box13231_3_gram16_run0_eq (box13231_3_gram16_run32_eq)

def box13231_3_gram16 : Tree 12 := .close 48 0xb052b29092a690a6a084508454b3a2b3b253b0436052a971a871b2503240b38742a6a1b4609465b37183b14381439043804342512150b840b140a23063b963a7b1a760a7a3b4a0b4a38493849374708384735143b04380437043504390414031
private theorem box13231_3_gram16_checked : box13231_3_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram16_run (by decide +kernel)

def box13231_3_gram14 : Tree 12 := .split 11 0xb6a476a4a5b3a9b76497a5b4a3b4b8a4ba7491748473 3 4 (52160270458442) box13231_3_gram15 box13231_3_gram16
private theorem box13231_3_gram14_checked : box13231_3_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram14_run box13231_3_gram14_left_eq box13231_3_gram14_right_eq box13231_3_gram15_checked box13231_3_gram16_checked

private def box13231_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram13_right.bind (run row13231Orientation.signs 32 0xa296a29492b342b3b2533240b3a74296a3b44250b3a792a6a2514251b2502150a5b7a1b4754351435043b1a7a3b4a1b454b3b143b3a7b1a7a1b4b9a4a974a374a9b7b1a7a3b4ba74))).map Grid.toRows)
private def box13231_3_gram17_run0 : Option (Grid 12) := box13231_3_gram17_run0Rows.map Grid.ofRows
private theorem box13231_3_gram17_run0_eq : (box13231_3_gram13_right.bind (run row13231Orientation.signs 32 0xa296a29492b342b3b2533240b3a74296a3b44250b3a792a6a2514251b2502150a5b7a1b4754351435043b1a7a3b4a1b454b3b143b3a7b1a7a1b4b9a4a974a374a9b7b1a7a3b4ba74)) = box13231_3_gram17_run0 := by decide +kernel

private def box13231_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram17_run0.bind (run row13231Orientation.signs 4 0xa296a29492b342b3))).map Grid.toRows)
private def box13231_3_gram17_run32 : Option (Grid 12) := box13231_3_gram17_run32Rows.map Grid.ofRows
private theorem box13231_3_gram17_run32_eq : (box13231_3_gram17_run0.bind (run row13231Orientation.signs 4 0xa296a29492b342b3)) = box13231_3_gram17_run32 := by decide +kernel

private theorem box13231_3_gram17_run : box13231_3_gram13_right.bind (run row13231Orientation.signs 36 0xa296a29492b342b3b2533240b3a74296a3b44250b3a792a6a2514251b2502150a5b7a1b4754351435043b1a7a3b4a1b454b3b143b3a7b1a7a1b4b9a4a974a374a9b7b1a7a3b4ba74) = box13231_3_gram17_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0xa296a29492b342b3b2533240b3a74296a3b44250b3a792a6a2514251b2502150a5b7a1b4754351435043b1a7a3b4a1b454b3b143b3a7b1a7a1b4b9a4a974a374a9b7b1a7a3b4ba74 box13231_3_gram17_run0_eq (box13231_3_gram17_run32_eq)

def box13231_3_gram17 : Tree 12 := .close 36 0xa296a29492b342b3b2533240b3a74296a3b44250b3a792a6a2514251b2502150a5b7a1b4754351435043b1a7a3b4a1b454b3b143b3a7b1a7a1b4b9a4a974a374a9b7b1a7a3b4ba74
private theorem box13231_3_gram17_checked : box13231_3_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram17_run (by decide +kernel)

def box13231_3_gram13 : Tree 12 := .split 5 0xb1405140b04350434031 4 7 (-121941446837226) box13231_3_gram14 box13231_3_gram17
private theorem box13231_3_gram13_checked : box13231_3_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_3_gram13_run box13231_3_gram13_left_eq box13231_3_gram13_right_eq box13231_3_gram14_checked box13231_3_gram17_checked

def box13231_3_gram7 : Tree 12 := .split 0 0x0 3 4 (40382935357842) box13231_3_gram8 box13231_3_gram13
private theorem box13231_3_gram7_checked : box13231_3_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_3_gram7_run box13231_3_gram7_left_eq box13231_3_gram7_right_eq box13231_3_gram8_checked box13231_3_gram13_checked

def box13231_3_gram3 : Tree 12 := .split 4 0xb054504354b34031 4 7 (-140038457971449) box13231_3_gram4 box13231_3_gram7
private theorem box13231_3_gram3_checked : box13231_3_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram3_run box13231_3_gram3_left_eq box13231_3_gram3_right_eq box13231_3_gram4_checked box13231_3_gram7_checked

private def box13231_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram2_right.bind (run row13231Orientation.signs 1 0x7483))).map Grid.toRows)
private def box13231_3_gram18_run0 : Option (Grid 12) := box13231_3_gram18_run0Rows.map Grid.ofRows
private theorem box13231_3_gram18_run0_eq : (box13231_3_gram2_right.bind (run row13231Orientation.signs 1 0x7483)) = box13231_3_gram18_run0 := by decide +kernel

private theorem box13231_3_gram18_run : box13231_3_gram2_right.bind (run row13231Orientation.signs 1 0x7483) = box13231_3_gram18_run0 :=
  box13231_3_gram18_run0_eq

private def box13231_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram18_run0 0 0 4 7 (-128061894460295) false).map Grid.toRows)
private def box13231_3_gram18_left : Option (Grid 12) := box13231_3_gram18_leftRows.map Grid.ofRows
private theorem box13231_3_gram18_left_eq : splitChild? row13231Orientation.signs box13231_3_gram18_run0 0 0 4 7 (-128061894460295) false = box13231_3_gram18_left := by decide +kernel

private def box13231_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram18_run0 0 0 4 7 (-128061894460295) true).map Grid.toRows)
private def box13231_3_gram18_right : Option (Grid 12) := box13231_3_gram18_rightRows.map Grid.ofRows
private theorem box13231_3_gram18_right_eq : splitChild? row13231Orientation.signs box13231_3_gram18_run0 0 0 4 7 (-128061894460295) true = box13231_3_gram18_right := by decide +kernel

private def box13231_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram18_left.bind (run row13231Orientation.signs 32 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b3748384738073814390436052904140316480864063b9b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b387438770845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4b8a37483847354b7a3b7b3a764974387a3b4ba74937481748473))).map Grid.toRows)
private def box13231_3_gram19_run0 : Option (Grid 12) := box13231_3_gram19_run0Rows.map Grid.ofRows
private theorem box13231_3_gram19_run0_eq : (box13231_3_gram18_left.bind (run row13231Orientation.signs 32 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b3748384738073814390436052904140316480864063b9b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b387438770845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4b8a37483847354b7a3b7b3a764974387a3b4ba74937481748473)) = box13231_3_gram19_run0 := by decide +kernel

private def box13231_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram19_run0.bind (run row13231Orientation.signs 32 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b3748384738073814390436052904140316480864063b9b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387))).map Grid.toRows)
private def box13231_3_gram19_run32 : Option (Grid 12) := box13231_3_gram19_run32Rows.map Grid.ofRows
private theorem box13231_3_gram19_run32_eq : (box13231_3_gram19_run0.bind (run row13231Orientation.signs 32 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b3748384738073814390436052904140316480864063b9b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387)) = box13231_3_gram19_run32 := by decide +kernel

private def box13231_3_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram19_run32.bind (run row13231Orientation.signs 32 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b374838473807381439043))).map Grid.toRows)
private def box13231_3_gram19_run64 : Option (Grid 12) := box13231_3_gram19_run64Rows.map Grid.ofRows
private theorem box13231_3_gram19_run64_eq : (box13231_3_gram19_run32.bind (run row13231Orientation.signs 32 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b374838473807381439043)) = box13231_3_gram19_run64 := by decide +kernel

private theorem box13231_3_gram19_run : box13231_3_gram18_left.bind (run row13231Orientation.signs 96 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b3748384738073814390436052904140316480864063b9b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b387438770845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4b8a37483847354b7a3b7b3a764974387a3b4ba74937481748473) = box13231_3_gram19_run64 :=
  run_from_eq row13231Orientation.signs 32 64 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b3748384738073814390436052904140316480864063b9b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b387438770845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4b8a37483847354b7a3b7b3a764974387a3b4ba74937481748473 box13231_3_gram19_run0_eq (run_from_eq row13231Orientation.signs 32 32 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b3748384738073814390436052904140316480864063b9b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387 box13231_3_gram19_run32_eq (box13231_3_gram19_run64_eq))

def box13231_3_gram19 : Tree 12 := .close 96 0x316061306310639861979176619460949043605276a14031648061806170864061306398438776a46194609470845084907465b354b3748384738073814390436052904140316480864063b9b3a763a7b3874387a3b4b8a4b6a470845084ba74917465b354b3b8a374838473807370436052403163b9a3b7b3a763a7b387438770845084ba7465b354b3b8a3748384738043403163b9a3b7b3a763a7b3874387a3b4b8a4b6a4b8a37483847354b7a3b7b3a764974387a3b4ba74937481748473
private theorem box13231_3_gram19_checked : box13231_3_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram19_run (by decide +kernel)

private def box13231_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram18_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74))).map Grid.toRows)
private def box13231_3_gram20_run0 : Option (Grid 12) := box13231_3_gram20_run0Rows.map Grid.ofRows
private theorem box13231_3_gram20_run0_eq : (box13231_3_gram18_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74)) = box13231_3_gram20_run0 := by decide +kernel

private theorem box13231_3_gram20_run : box13231_3_gram18_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74) = box13231_3_gram20_run0 :=
  box13231_3_gram20_run0_eq

private def box13231_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram20_run0 0 0 3 4 (87492275760242) false).map Grid.toRows)
private def box13231_3_gram20_left : Option (Grid 12) := box13231_3_gram20_leftRows.map Grid.ofRows
private theorem box13231_3_gram20_left_eq : splitChild? row13231Orientation.signs box13231_3_gram20_run0 0 0 3 4 (87492275760242) false = box13231_3_gram20_left := by decide +kernel

private def box13231_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram20_run0 0 0 3 4 (87492275760242) true).map Grid.toRows)
private def box13231_3_gram20_right : Option (Grid 12) := box13231_3_gram20_rightRows.map Grid.ofRows
private theorem box13231_3_gram20_right_eq : splitChild? row13231Orientation.signs box13231_3_gram20_run0 0 0 3 4 (87492275760242) true = box13231_3_gram20_right := by decide +kernel

private def box13231_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram20_left.bind (run row13231Orientation.signs 6 0x8043421054b38473b0434031))).map Grid.toRows)
private def box13231_3_gram21_run0 : Option (Grid 12) := box13231_3_gram21_run0Rows.map Grid.ofRows
private theorem box13231_3_gram21_run0_eq : (box13231_3_gram20_left.bind (run row13231Orientation.signs 6 0x8043421054b38473b0434031)) = box13231_3_gram21_run0 := by decide +kernel

private theorem box13231_3_gram21_run : box13231_3_gram20_left.bind (run row13231Orientation.signs 6 0x8043421054b38473b0434031) = box13231_3_gram21_run0 :=
  box13231_3_gram21_run0_eq

private def box13231_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram21_run0 0 0 4 7 (-115953165081649) false).map Grid.toRows)
private def box13231_3_gram21_left : Option (Grid 12) := box13231_3_gram21_leftRows.map Grid.ofRows
private theorem box13231_3_gram21_left_eq : splitChild? row13231Orientation.signs box13231_3_gram21_run0 0 0 4 7 (-115953165081649) false = box13231_3_gram21_left := by decide +kernel

private def box13231_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_3_gram21_run0 0 0 4 7 (-115953165081649) true).map Grid.toRows)
private def box13231_3_gram21_right : Option (Grid 12) := box13231_3_gram21_rightRows.map Grid.ofRows
private theorem box13231_3_gram21_right_eq : splitChild? row13231Orientation.signs box13231_3_gram21_run0 0 0 4 7 (-115953165081649) true = box13231_3_gram21_right := by decide +kernel

private def box13231_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram21_left.bind (run row13231Orientation.signs 19 0xa296a2b392b3b253324042533240b38742a6b8a3a2306497a296a3b4a0b4b9a4b8a4ba74a974))).map Grid.toRows)
private def box13231_3_gram22_run0 : Option (Grid 12) := box13231_3_gram22_run0Rows.map Grid.ofRows
private theorem box13231_3_gram22_run0_eq : (box13231_3_gram21_left.bind (run row13231Orientation.signs 19 0xa296a2b392b3b253324042533240b38742a6b8a3a2306497a296a3b4a0b4b9a4b8a4ba74a974)) = box13231_3_gram22_run0 := by decide +kernel

private theorem box13231_3_gram22_run : box13231_3_gram21_left.bind (run row13231Orientation.signs 19 0xa296a2b392b3b253324042533240b38742a6b8a3a2306497a296a3b4a0b4b9a4b8a4ba74a974) = box13231_3_gram22_run0 :=
  box13231_3_gram22_run0_eq

def box13231_3_gram22 : Tree 12 := .close 19 0xa296a2b392b3b253324042533240b38742a6b8a3a2306497a296a3b4a0b4b9a4b8a4ba74a974
private theorem box13231_3_gram22_checked : box13231_3_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box13231_3_gram22_run (by decide +kernel)

private def box13231_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram21_right.bind (run row13231Orientation.signs 18 0xa296a29492b3b2534253324042b992a6b285b9a482a0b840a230a296a3b4a0b4ba74a974))).map Grid.toRows)
private def box13231_3_gram23_run0 : Option (Grid 12) := box13231_3_gram23_run0Rows.map Grid.ofRows
private theorem box13231_3_gram23_run0_eq : (box13231_3_gram21_right.bind (run row13231Orientation.signs 18 0xa296a29492b3b2534253324042b992a6b285b9a482a0b840a230a296a3b4a0b4ba74a974)) = box13231_3_gram23_run0 := by decide +kernel

private theorem box13231_3_gram23_run : box13231_3_gram21_right.bind (run row13231Orientation.signs 18 0xa296a29492b3b2534253324042b992a6b285b9a482a0b840a230a296a3b4a0b4ba74a974) = box13231_3_gram23_run0 :=
  box13231_3_gram23_run0_eq

def box13231_3_gram23 : Tree 12 := .close 18 0xa296a29492b3b2534253324042b992a6b285b9a482a0b840a230a296a3b4a0b4ba74a974
private theorem box13231_3_gram23_checked : box13231_3_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram23_run (by decide +kernel)

def box13231_3_gram21 : Tree 12 := .split 6 0x8043421054b38473b0434031 4 7 (-115953165081649) box13231_3_gram22 box13231_3_gram23
private theorem box13231_3_gram21_checked : box13231_3_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram21_run box13231_3_gram21_left_eq box13231_3_gram21_right_eq box13231_3_gram22_checked box13231_3_gram23_checked

private def box13231_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram20_right.bind (run row13231Orientation.signs 32 0x209882b590b2b05292b0b290b840824092a64296b285b04390438043504342314031b84082403240a2304310421092a642a6a3b4a0b4907454b38473b0438043704390414031a2304310a3b4a0b493748473b0434031))).map Grid.toRows)
private def box13231_3_gram24_run0 : Option (Grid 12) := box13231_3_gram24_run0Rows.map Grid.ofRows
private theorem box13231_3_gram24_run0_eq : (box13231_3_gram20_right.bind (run row13231Orientation.signs 32 0x209882b590b2b05292b0b290b840824092a64296b285b04390438043504342314031b84082403240a2304310421092a642a6a3b4a0b4907454b38473b0438043704390414031a2304310a3b4a0b493748473b0434031)) = box13231_3_gram24_run0 := by decide +kernel

private def box13231_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_3_gram24_run0.bind (run row13231Orientation.signs 11 0x209882b590b2b05292b0b290b840824092a64296b285))).map Grid.toRows)
private def box13231_3_gram24_run32 : Option (Grid 12) := box13231_3_gram24_run32Rows.map Grid.ofRows
private theorem box13231_3_gram24_run32_eq : (box13231_3_gram24_run0.bind (run row13231Orientation.signs 11 0x209882b590b2b05292b0b290b840824092a64296b285)) = box13231_3_gram24_run32 := by decide +kernel

private theorem box13231_3_gram24_run : box13231_3_gram20_right.bind (run row13231Orientation.signs 43 0x209882b590b2b05292b0b290b840824092a64296b285b04390438043504342314031b84082403240a2304310421092a642a6a3b4a0b4907454b38473b0438043704390414031a2304310a3b4a0b493748473b0434031) = box13231_3_gram24_run32 :=
  run_from_eq row13231Orientation.signs 32 11 0x209882b590b2b05292b0b290b840824092a64296b285b04390438043504342314031b84082403240a2304310421092a642a6a3b4a0b4907454b38473b0438043704390414031a2304310a3b4a0b493748473b0434031 box13231_3_gram24_run0_eq (box13231_3_gram24_run32_eq)

def box13231_3_gram24 : Tree 12 := .close 43 0x209882b590b2b05292b0b290b840824092a64296b285b04390438043504342314031b84082403240a2304310421092a642a6a3b4a0b4907454b38473b0438043704390414031a2304310a3b4a0b493748473b0434031
private theorem box13231_3_gram24_checked : box13231_3_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box13231_3_gram24_run (by decide +kernel)

def box13231_3_gram20 : Tree 12 := .split 5 0xb041a9b754b7b1a7ba74 3 4 (87492275760242) box13231_3_gram21 box13231_3_gram24
private theorem box13231_3_gram20_checked : box13231_3_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box13231_3_gram20_run box13231_3_gram20_left_eq box13231_3_gram20_right_eq box13231_3_gram21_checked box13231_3_gram24_checked

def box13231_3_gram18 : Tree 12 := .split 1 0x7483 4 7 (-128061894460295) box13231_3_gram19 box13231_3_gram20
private theorem box13231_3_gram18_checked : box13231_3_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_3_gram18_run box13231_3_gram18_left_eq box13231_3_gram18_right_eq box13231_3_gram19_checked box13231_3_gram20_checked

def box13231_3_gram2 : Tree 12 := .split 2 0x64977584 3 4 (63937605559042) box13231_3_gram3 box13231_3_gram18
theorem box13231_3_gram2_checked : box13231_3_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_3_gram2_run box13231_3_gram2_left_eq box13231_3_gram2_right_eq box13231_3_gram3_checked box13231_3_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
