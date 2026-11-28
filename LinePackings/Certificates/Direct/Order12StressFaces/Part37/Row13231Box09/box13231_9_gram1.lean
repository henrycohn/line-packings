module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box09.Bounds

/-! # Gram checks for row 13231 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371))).map Grid.toRows)
private def box13231_9_gram1_run0 : Option (Grid 12) := box13231_9_gram1_run0Rows.map Grid.ofRows
private theorem box13231_9_gram1_run0_eq : (box13231_9_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371)) = box13231_9_gram1_run0 := by decide +kernel

private theorem box13231_9_gram1_run : box13231_9_gram0_left.bind (run row13231Orientation.signs 4 0x54b7649775844371) = box13231_9_gram1_run0 :=
  box13231_9_gram1_run0_eq

private def box13231_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram1_run0 0 0 3 4 (78100499458383) false).map Grid.toRows)
private def box13231_9_gram1_left : Option (Grid 12) := box13231_9_gram1_leftRows.map Grid.ofRows
private theorem box13231_9_gram1_left_eq : splitChild? row13231Orientation.signs box13231_9_gram1_run0 0 0 3 4 (78100499458383) false = box13231_9_gram1_left := by decide +kernel

private def box13231_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram1_run0 0 0 3 4 (78100499458383) true).map Grid.toRows)
private def box13231_9_gram1_right : Option (Grid 12) := box13231_9_gram1_rightRows.map Grid.ofRows
private theorem box13231_9_gram1_right_eq : splitChild? row13231Orientation.signs box13231_9_gram1_run0 0 0 3 4 (78100499458383) true = box13231_9_gram1_right := by decide +kernel

private def box13231_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram1_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_9_gram2_run0 : Option (Grid 12) := box13231_9_gram2_run0Rows.map Grid.ofRows
private theorem box13231_9_gram2_run0_eq : (box13231_9_gram1_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_9_gram2_run0 := by decide +kernel

private theorem box13231_9_gram2_run : box13231_9_gram1_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_9_gram2_run0 :=
  box13231_9_gram2_run0_eq

private def box13231_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram2_run0 0 0 4 7 (-143034492847238) false).map Grid.toRows)
private def box13231_9_gram2_left : Option (Grid 12) := box13231_9_gram2_leftRows.map Grid.ofRows
private theorem box13231_9_gram2_left_eq : splitChild? row13231Orientation.signs box13231_9_gram2_run0 0 0 4 7 (-143034492847238) false = box13231_9_gram2_left := by decide +kernel

private def box13231_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram2_run0 0 0 4 7 (-143034492847238) true).map Grid.toRows)
private def box13231_9_gram2_right : Option (Grid 12) := box13231_9_gram2_rightRows.map Grid.ofRows
private theorem box13231_9_gram2_right_eq : splitChild? row13231Orientation.signs box13231_9_gram2_run0 0 0 4 7 (-143034492847238) true = box13231_9_gram2_right := by decide +kernel

private def box13231_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram2_left.bind (run row13231Orientation.signs 8 0x74838143649761949374917481748473))).map Grid.toRows)
private def box13231_9_gram3_run0 : Option (Grid 12) := box13231_9_gram3_run0Rows.map Grid.ofRows
private theorem box13231_9_gram3_run0_eq : (box13231_9_gram2_left.bind (run row13231Orientation.signs 8 0x74838143649761949374917481748473)) = box13231_9_gram3_run0 := by decide +kernel

private theorem box13231_9_gram3_run : box13231_9_gram2_left.bind (run row13231Orientation.signs 8 0x74838143649761949374917481748473) = box13231_9_gram3_run0 :=
  box13231_9_gram3_run0_eq

private def box13231_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram3_run0 0 0 3 4 (50058756966110) false).map Grid.toRows)
private def box13231_9_gram3_left : Option (Grid 12) := box13231_9_gram3_leftRows.map Grid.ofRows
private theorem box13231_9_gram3_left_eq : splitChild? row13231Orientation.signs box13231_9_gram3_run0 0 0 3 4 (50058756966110) false = box13231_9_gram3_left := by decide +kernel

private def box13231_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram3_run0 0 0 3 4 (50058756966110) true).map Grid.toRows)
private def box13231_9_gram3_right : Option (Grid 12) := box13231_9_gram3_rightRows.map Grid.ofRows
private theorem box13231_9_gram3_right_eq : splitChild? row13231Orientation.signs box13231_9_gram3_run0 0 0 3 4 (50058756966110) true = box13231_9_gram3_right := by decide +kernel

private def box13231_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram3_left.bind (run row13231Orientation.signs 32 0x807676a46094708486907690649086b764a7609740969076b6a4605276a1617065a4a5b354b36052b38765a47084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031))).map Grid.toRows)
private def box13231_9_gram4_run0 : Option (Grid 12) := box13231_9_gram4_run0Rows.map Grid.ofRows
private theorem box13231_9_gram4_run0_eq : (box13231_9_gram3_left.bind (run row13231Orientation.signs 32 0x807676a46094708486907690649086b764a7609740969076b6a4605276a1617065a4a5b354b36052b38765a47084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031)) = box13231_9_gram4_run0 := by decide +kernel

private def box13231_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram4_run0.bind (run row13231Orientation.signs 12 0x807676a46094708486907690649086b764a7609740969076))).map Grid.toRows)
private def box13231_9_gram4_run32 : Option (Grid 12) := box13231_9_gram4_run32Rows.map Grid.ofRows
private theorem box13231_9_gram4_run32_eq : (box13231_9_gram4_run0.bind (run row13231Orientation.signs 12 0x807676a46094708486907690649086b764a7609740969076)) = box13231_9_gram4_run32 := by decide +kernel

private theorem box13231_9_gram4_run : box13231_9_gram3_left.bind (run row13231Orientation.signs 44 0x807676a46094708486907690649086b764a7609740969076b6a4605276a1617065a4a5b354b36052b38765a47084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031) = box13231_9_gram4_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0x807676a46094708486907690649086b764a7609740969076b6a4605276a1617065a4a5b354b36052b38765a47084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031 box13231_9_gram4_run0_eq (box13231_9_gram4_run32_eq)

def box13231_9_gram4 : Tree 12 := .close 44 0x807676a46094708486907690649086b764a7609740969076b6a4605276a1617065a4a5b354b36052b38765a47084a5b354b37183b8438143804350439031a5b4a3b4b8a476a4a584a38493845384ba7454b3748384734031
private theorem box13231_9_gram4_checked : box13231_9_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram4_run (by decide +kernel)

private def box13231_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram3_right.bind (run row13231Orientation.signs 2 0x87438431))).map Grid.toRows)
private def box13231_9_gram5_run0 : Option (Grid 12) := box13231_9_gram5_run0Rows.map Grid.ofRows
private theorem box13231_9_gram5_run0_eq : (box13231_9_gram3_right.bind (run row13231Orientation.signs 2 0x87438431)) = box13231_9_gram5_run0 := by decide +kernel

private theorem box13231_9_gram5_run : box13231_9_gram3_right.bind (run row13231Orientation.signs 2 0x87438431) = box13231_9_gram5_run0 :=
  box13231_9_gram5_run0_eq

def box13231_9_gram5 : Tree 12 := .close 2 0x87438431
private theorem box13231_9_gram5_checked : box13231_9_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram5_run (by decide +kernel)

def box13231_9_gram3 : Tree 12 := .split 8 0x74838143649761949374917481748473 3 4 (50058756966110) box13231_9_gram4 box13231_9_gram5
private theorem box13231_9_gram3_checked : box13231_9_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram3_run box13231_9_gram3_left_eq box13231_9_gram3_right_eq box13231_9_gram4_checked box13231_9_gram5_checked

private def box13231_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram2_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_9_gram6_run0 : Option (Grid 12) := box13231_9_gram6_run0Rows.map Grid.ofRows
private theorem box13231_9_gram6_run0_eq : (box13231_9_gram2_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_9_gram6_run0 := by decide +kernel

private theorem box13231_9_gram6_run : box13231_9_gram2_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_9_gram6_run0 :=
  box13231_9_gram6_run0_eq

private def box13231_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram6_run0 0 0 3 4 (50708953160148) false).map Grid.toRows)
private def box13231_9_gram6_left : Option (Grid 12) := box13231_9_gram6_leftRows.map Grid.ofRows
private theorem box13231_9_gram6_left_eq : splitChild? row13231Orientation.signs box13231_9_gram6_run0 0 0 3 4 (50708953160148) false = box13231_9_gram6_left := by decide +kernel

private def box13231_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram6_run0 0 0 3 4 (50708953160148) true).map Grid.toRows)
private def box13231_9_gram6_right : Option (Grid 12) := box13231_9_gram6_rightRows.map Grid.ofRows
private theorem box13231_9_gram6_right_eq : splitChild? row13231Orientation.signs box13231_9_gram6_run0 0 0 3 4 (50708953160148) true = box13231_9_gram6_right := by decide +kernel

private def box13231_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram6_left.bind (run row13231Orientation.signs 6 0xb054a0735043a3b490414031))).map Grid.toRows)
private def box13231_9_gram7_run0 : Option (Grid 12) := box13231_9_gram7_run0Rows.map Grid.ofRows
private theorem box13231_9_gram7_run0_eq : (box13231_9_gram6_left.bind (run row13231Orientation.signs 6 0xb054a0735043a3b490414031)) = box13231_9_gram7_run0 := by decide +kernel

private theorem box13231_9_gram7_run : box13231_9_gram6_left.bind (run row13231Orientation.signs 6 0xb054a0735043a3b490414031) = box13231_9_gram7_run0 :=
  box13231_9_gram7_run0_eq

private def box13231_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram7_run0 0 0 4 7 (-129217158691058) false).map Grid.toRows)
private def box13231_9_gram7_left : Option (Grid 12) := box13231_9_gram7_leftRows.map Grid.ofRows
private theorem box13231_9_gram7_left_eq : splitChild? row13231Orientation.signs box13231_9_gram7_run0 0 0 4 7 (-129217158691058) false = box13231_9_gram7_left := by decide +kernel

private def box13231_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram7_run0 0 0 4 7 (-129217158691058) true).map Grid.toRows)
private def box13231_9_gram7_right : Option (Grid 12) := box13231_9_gram7_rightRows.map Grid.ofRows
private theorem box13231_9_gram7_right_eq : splitChild? row13231Orientation.signs box13231_9_gram7_run0 0 0 4 7 (-129217158691058) true = box13231_9_gram7_right := by decide +kernel

private def box13231_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram7_left.bind (run row13231Orientation.signs 15 0xb0a8b6a476a46194a5b36497a9b4a5b4a3b4b8a4a084ba74a97491748473))).map Grid.toRows)
private def box13231_9_gram8_run0 : Option (Grid 12) := box13231_9_gram8_run0Rows.map Grid.ofRows
private theorem box13231_9_gram8_run0_eq : (box13231_9_gram7_left.bind (run row13231Orientation.signs 15 0xb0a8b6a476a46194a5b36497a9b4a5b4a3b4b8a4a084ba74a97491748473)) = box13231_9_gram8_run0 := by decide +kernel

private theorem box13231_9_gram8_run : box13231_9_gram7_left.bind (run row13231Orientation.signs 15 0xb0a8b6a476a46194a5b36497a9b4a5b4a3b4b8a4a084ba74a97491748473) = box13231_9_gram8_run0 :=
  box13231_9_gram8_run0_eq

private def box13231_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram8_run0 0 0 3 4 (37013180011031) false).map Grid.toRows)
private def box13231_9_gram8_left : Option (Grid 12) := box13231_9_gram8_leftRows.map Grid.ofRows
private theorem box13231_9_gram8_left_eq : splitChild? row13231Orientation.signs box13231_9_gram8_run0 0 0 3 4 (37013180011031) false = box13231_9_gram8_left := by decide +kernel

private def box13231_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram8_run0 0 0 3 4 (37013180011031) true).map Grid.toRows)
private def box13231_9_gram8_right : Option (Grid 12) := box13231_9_gram8_rightRows.map Grid.ofRows
private theorem box13231_9_gram8_right_eq : splitChild? row13231Orientation.signs box13231_9_gram8_run0 0 0 3 4 (37013180011031) true = box13231_9_gram8_right := by decide +kernel

private def box13231_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram8_left.bind (run row13231Orientation.signs 30 0x76106197709690767043605276a1617090a665a4a084a5b354b370b37183a8738143b043804350436052b3a765a4a584a37454b38473504390414031))).map Grid.toRows)
private def box13231_9_gram9_run0 : Option (Grid 12) := box13231_9_gram9_run0Rows.map Grid.ofRows
private theorem box13231_9_gram9_run0_eq : (box13231_9_gram8_left.bind (run row13231Orientation.signs 30 0x76106197709690767043605276a1617090a665a4a084a5b354b370b37183a8738143b043804350436052b3a765a4a584a37454b38473504390414031)) = box13231_9_gram9_run0 := by decide +kernel

private theorem box13231_9_gram9_run : box13231_9_gram8_left.bind (run row13231Orientation.signs 30 0x76106197709690767043605276a1617090a665a4a084a5b354b370b37183a8738143b043804350436052b3a765a4a584a37454b38473504390414031) = box13231_9_gram9_run0 :=
  box13231_9_gram9_run0_eq

def box13231_9_gram9 : Tree 12 := .close 30 0x76106197709690767043605276a1617090a665a4a084a5b354b370b37183a8738143b043804350436052b3a765a4a584a37454b38473504390414031
private theorem box13231_9_gram9_checked : box13231_9_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram9_run (by decide +kernel)

private def box13231_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram8_right.bind (run row13231Orientation.signs 29 0x409690766094605276a190716480617086b765a4a5b354b371838043704350436052b3a7a3b465a4a5847084a37454b384738143804350434031))).map Grid.toRows)
private def box13231_9_gram10_run0 : Option (Grid 12) := box13231_9_gram10_run0Rows.map Grid.ofRows
private theorem box13231_9_gram10_run0_eq : (box13231_9_gram8_right.bind (run row13231Orientation.signs 29 0x409690766094605276a190716480617086b765a4a5b354b371838043704350436052b3a7a3b465a4a5847084a37454b384738143804350434031)) = box13231_9_gram10_run0 := by decide +kernel

private theorem box13231_9_gram10_run : box13231_9_gram8_right.bind (run row13231Orientation.signs 29 0x409690766094605276a190716480617086b765a4a5b354b371838043704350436052b3a7a3b465a4a5847084a37454b384738143804350434031) = box13231_9_gram10_run0 :=
  box13231_9_gram10_run0_eq

def box13231_9_gram10 : Tree 12 := .close 29 0x409690766094605276a190716480617086b765a4a5b354b371838043704350436052b3a7a3b465a4a5847084a37454b384738143804350434031
private theorem box13231_9_gram10_checked : box13231_9_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram10_run (by decide +kernel)

def box13231_9_gram8 : Tree 12 := .split 15 0xb0a8b6a476a46194a5b36497a9b4a5b4a3b4b8a4a084ba74a97491748473 3 4 (37013180011031) box13231_9_gram9 box13231_9_gram10
private theorem box13231_9_gram8_checked : box13231_9_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram8_run box13231_9_gram8_left_eq box13231_9_gram8_right_eq box13231_9_gram9_checked box13231_9_gram10_checked

private def box13231_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram7_right.bind (run row13231Orientation.signs 32 0x6197907665a4605276a1907160716170a5b7619775b4504376a1607161706197605276a160716170619790a665a454b375435043605276a1a0716170a5b7b3a775b4a3b465a4a07454b37543704350436052a5b7b3a775b4a3b4a0b465a454b370b3b0435043a5b7b3a775b4a3b47543b3a7a3b4b3a7a3b4b05454b3a9b7b3a776a46194ba74a3749174))).map Grid.toRows)
private def box13231_9_gram11_run0 : Option (Grid 12) := box13231_9_gram11_run0Rows.map Grid.ofRows
private theorem box13231_9_gram11_run0_eq : (box13231_9_gram7_right.bind (run row13231Orientation.signs 32 0x6197907665a4605276a1907160716170a5b7619775b4504376a1607161706197605276a160716170619790a665a454b375435043605276a1a0716170a5b7b3a775b4a3b465a4a07454b37543704350436052a5b7b3a775b4a3b4a0b465a454b370b3b0435043a5b7b3a775b4a3b47543b3a7a3b4b3a7a3b4b05454b3a9b7b3a776a46194ba74a3749174)) = box13231_9_gram11_run0 := by decide +kernel

private def box13231_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram11_run0.bind (run row13231Orientation.signs 32 0x6197907665a4605276a1907160716170a5b7619775b4504376a1607161706197605276a160716170619790a665a454b375435043605276a1a0716170a5b7b3a775b4a3b465a4a07454b3))).map Grid.toRows)
private def box13231_9_gram11_run32 : Option (Grid 12) := box13231_9_gram11_run32Rows.map Grid.ofRows
private theorem box13231_9_gram11_run32_eq : (box13231_9_gram11_run0.bind (run row13231Orientation.signs 32 0x6197907665a4605276a1907160716170a5b7619775b4504376a1607161706197605276a160716170619790a665a454b375435043605276a1a0716170a5b7b3a775b4a3b465a4a07454b3)) = box13231_9_gram11_run32 := by decide +kernel

private def box13231_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram11_run32.bind (run row13231Orientation.signs 5 0x6197907665a4605276a1))).map Grid.toRows)
private def box13231_9_gram11_run64 : Option (Grid 12) := box13231_9_gram11_run64Rows.map Grid.ofRows
private theorem box13231_9_gram11_run64_eq : (box13231_9_gram11_run32.bind (run row13231Orientation.signs 5 0x6197907665a4605276a1)) = box13231_9_gram11_run64 := by decide +kernel

private theorem box13231_9_gram11_run : box13231_9_gram7_right.bind (run row13231Orientation.signs 69 0x6197907665a4605276a1907160716170a5b7619775b4504376a1607161706197605276a160716170619790a665a454b375435043605276a1a0716170a5b7b3a775b4a3b465a4a07454b37543704350436052a5b7b3a775b4a3b4a0b465a454b370b3b0435043a5b7b3a775b4a3b47543b3a7a3b4b3a7a3b4b05454b3a9b7b3a776a46194ba74a3749174) = box13231_9_gram11_run64 :=
  run_from_eq row13231Orientation.signs 32 37 0x6197907665a4605276a1907160716170a5b7619775b4504376a1607161706197605276a160716170619790a665a454b375435043605276a1a0716170a5b7b3a775b4a3b465a4a07454b37543704350436052a5b7b3a775b4a3b4a0b465a454b370b3b0435043a5b7b3a775b4a3b47543b3a7a3b4b3a7a3b4b05454b3a9b7b3a776a46194ba74a3749174 box13231_9_gram11_run0_eq (run_from_eq row13231Orientation.signs 32 5 0x6197907665a4605276a1907160716170a5b7619775b4504376a1607161706197605276a160716170619790a665a454b375435043605276a1a0716170a5b7b3a775b4a3b465a4a07454b3 box13231_9_gram11_run32_eq (box13231_9_gram11_run64_eq))

private def box13231_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram11_run64 0 0 3 4 (37013180011031) false).map Grid.toRows)
private def box13231_9_gram11_left : Option (Grid 12) := box13231_9_gram11_leftRows.map Grid.ofRows
private theorem box13231_9_gram11_left_eq : splitChild? row13231Orientation.signs box13231_9_gram11_run64 0 0 3 4 (37013180011031) false = box13231_9_gram11_left := by decide +kernel

private def box13231_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram11_run64 0 0 3 4 (37013180011031) true).map Grid.toRows)
private def box13231_9_gram11_right : Option (Grid 12) := box13231_9_gram11_rightRows.map Grid.ofRows
private theorem box13231_9_gram11_right_eq : splitChild? row13231Orientation.signs box13231_9_gram11_run64 0 0 3 4 (37013180011031) true = box13231_9_gram11_right := by decide +kernel

private def box13231_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram11_left.bind (run row13231Orientation.signs 32 0x605265a16071a56161705140652051204098a5b761976097907675b454b3718384737543814351438043704350435062605276a1607190414031849091706170))).map Grid.toRows)
private def box13231_9_gram12_run0 : Option (Grid 12) := box13231_9_gram12_run0Rows.map Grid.ofRows
private theorem box13231_9_gram12_run0_eq : (box13231_9_gram11_left.bind (run row13231Orientation.signs 32 0x605265a16071a56161705140652051204098a5b761976097907675b454b3718384737543814351438043704350435062605276a1607190414031849091706170)) = box13231_9_gram12_run0 := by decide +kernel

private theorem box13231_9_gram12_run : box13231_9_gram11_left.bind (run row13231Orientation.signs 32 0x605265a16071a56161705140652051204098a5b761976097907675b454b3718384737543814351438043704350435062605276a1607190414031849091706170) = box13231_9_gram12_run0 :=
  box13231_9_gram12_run0_eq

def box13231_9_gram12 : Tree 12 := .close 32 0x605265a16071a56161705140652051204098a5b761976097907675b454b3718384737543814351438043704350435062605276a1607190414031849091706170
private theorem box13231_9_gram12_checked : box13231_9_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram12_run (by decide +kernel)

private def box13231_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram11_right.bind (run row13231Orientation.signs 11 0x43104098907684738043704376a19071403184909170))).map Grid.toRows)
private def box13231_9_gram13_run0 : Option (Grid 12) := box13231_9_gram13_run0Rows.map Grid.ofRows
private theorem box13231_9_gram13_run0_eq : (box13231_9_gram11_right.bind (run row13231Orientation.signs 11 0x43104098907684738043704376a19071403184909170)) = box13231_9_gram13_run0 := by decide +kernel

private theorem box13231_9_gram13_run : box13231_9_gram11_right.bind (run row13231Orientation.signs 11 0x43104098907684738043704376a19071403184909170) = box13231_9_gram13_run0 :=
  box13231_9_gram13_run0_eq

def box13231_9_gram13 : Tree 12 := .close 11 0x43104098907684738043704376a19071403184909170
private theorem box13231_9_gram13_checked : box13231_9_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram13_run (by decide +kernel)

def box13231_9_gram11 : Tree 12 := .split 69 0x6197907665a4605276a1907160716170a5b7619775b4504376a1607161706197605276a160716170619790a665a454b375435043605276a1a0716170a5b7b3a775b4a3b465a4a07454b37543704350436052a5b7b3a775b4a3b4a0b465a454b370b3b0435043a5b7b3a775b4a3b47543b3a7a3b4b3a7a3b4b05454b3a9b7b3a776a46194ba74a3749174 3 4 (37013180011031) box13231_9_gram12 box13231_9_gram13
private theorem box13231_9_gram11_checked : box13231_9_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram11_run box13231_9_gram11_left_eq box13231_9_gram11_right_eq box13231_9_gram12_checked box13231_9_gram13_checked

def box13231_9_gram7 : Tree 12 := .split 6 0xb054a0735043a3b490414031 4 7 (-129217158691058) box13231_9_gram8 box13231_9_gram11
private theorem box13231_9_gram7_checked : box13231_9_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram7_run box13231_9_gram7_left_eq box13231_9_gram7_right_eq box13231_9_gram8_checked box13231_9_gram11_checked

private def box13231_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031))).map Grid.toRows)
private def box13231_9_gram14_run0 : Option (Grid 12) := box13231_9_gram14_run0Rows.map Grid.ofRows
private theorem box13231_9_gram14_run0_eq : (box13231_9_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031)) = box13231_9_gram14_run0 := by decide +kernel

private theorem box13231_9_gram14_run : box13231_9_gram6_right.bind (run row13231Orientation.signs 7 0x708380439374b054847350434031) = box13231_9_gram14_run0 :=
  box13231_9_gram14_run0_eq

private def box13231_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram14_run0 0 0 4 7 (-129217158691058) false).map Grid.toRows)
private def box13231_9_gram14_left : Option (Grid 12) := box13231_9_gram14_leftRows.map Grid.ofRows
private theorem box13231_9_gram14_left_eq : splitChild? row13231Orientation.signs box13231_9_gram14_run0 0 0 4 7 (-129217158691058) false = box13231_9_gram14_left := by decide +kernel

private def box13231_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram14_run0 0 0 4 7 (-129217158691058) true).map Grid.toRows)
private def box13231_9_gram14_right : Option (Grid 12) := box13231_9_gram14_rightRows.map Grid.ofRows
private theorem box13231_9_gram14_right_eq : splitChild? row13231Orientation.signs box13231_9_gram14_run0 0 0 4 7 (-129217158691058) true = box13231_9_gram14_right := by decide +kernel

private def box13231_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram14_left.bind (run row13231Orientation.signs 32 0x316063106398609886b7619790b6b6a476a1648063806180617086406197605276a1648061708640508465b354b3b0436052907163b9b3a7b387a3b4b6a476a461947084508465b354b3b8a3718381438043903163b986b7b3a763a76497a3b4b8a4b6a476a4a3849384ba749374917481748473))).map Grid.toRows)
private def box13231_9_gram15_run0 : Option (Grid 12) := box13231_9_gram15_run0Rows.map Grid.ofRows
private theorem box13231_9_gram15_run0_eq : (box13231_9_gram14_left.bind (run row13231Orientation.signs 32 0x316063106398609886b7619790b6b6a476a1648063806180617086406197605276a1648061708640508465b354b3b0436052907163b9b3a7b387a3b4b6a476a461947084508465b354b3b8a3718381438043903163b986b7b3a763a76497a3b4b8a4b6a476a4a3849384ba749374917481748473)) = box13231_9_gram15_run0 := by decide +kernel

private def box13231_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram15_run0.bind (run row13231Orientation.signs 26 0x316063106398609886b7619790b6b6a476a1648063806180617086406197605276a1648061708640508465b354b3b04360529071))).map Grid.toRows)
private def box13231_9_gram15_run32 : Option (Grid 12) := box13231_9_gram15_run32Rows.map Grid.ofRows
private theorem box13231_9_gram15_run32_eq : (box13231_9_gram15_run0.bind (run row13231Orientation.signs 26 0x316063106398609886b7619790b6b6a476a1648063806180617086406197605276a1648061708640508465b354b3b04360529071)) = box13231_9_gram15_run32 := by decide +kernel

private theorem box13231_9_gram15_run : box13231_9_gram14_left.bind (run row13231Orientation.signs 58 0x316063106398609886b7619790b6b6a476a1648063806180617086406197605276a1648061708640508465b354b3b0436052907163b9b3a7b387a3b4b6a476a461947084508465b354b3b8a3718381438043903163b986b7b3a763a76497a3b4b8a4b6a476a4a3849384ba749374917481748473) = box13231_9_gram15_run32 :=
  run_from_eq row13231Orientation.signs 32 26 0x316063106398609886b7619790b6b6a476a1648063806180617086406197605276a1648061708640508465b354b3b0436052907163b9b3a7b387a3b4b6a476a461947084508465b354b3b8a3718381438043903163b986b7b3a763a76497a3b4b8a4b6a476a4a3849384ba749374917481748473 box13231_9_gram15_run0_eq (box13231_9_gram15_run32_eq)

def box13231_9_gram15 : Tree 12 := .close 58 0x316063106398609886b7619790b6b6a476a1648063806180617086406197605276a1648061708640508465b354b3b0436052907163b9b3a7b387a3b4b6a476a461947084508465b354b3b8a3718381438043903163b986b7b3a763a76497a3b4b8a4b6a476a4a3849384ba749374917481748473
private theorem box13231_9_gram15_checked : box13231_9_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram15_run (by decide +kernel)

private def box13231_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174))).map Grid.toRows)
private def box13231_9_gram16_run0 : Option (Grid 12) := box13231_9_gram16_run0Rows.map Grid.ofRows
private theorem box13231_9_gram16_run0_eq : (box13231_9_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174)) = box13231_9_gram16_run0 := by decide +kernel

private theorem box13231_9_gram16_run : box13231_9_gram14_right.bind (run row13231Orientation.signs 6 0xb6a476a46194ba74a9749174) = box13231_9_gram16_run0 :=
  box13231_9_gram16_run0_eq

private def box13231_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram16_run0 0 0 3 4 (64404726309265) false).map Grid.toRows)
private def box13231_9_gram16_left : Option (Grid 12) := box13231_9_gram16_leftRows.map Grid.ofRows
private theorem box13231_9_gram16_left_eq : splitChild? row13231Orientation.signs box13231_9_gram16_run0 0 0 3 4 (64404726309265) false = box13231_9_gram16_left := by decide +kernel

private def box13231_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram16_run0 0 0 3 4 (64404726309265) true).map Grid.toRows)
private def box13231_9_gram16_right : Option (Grid 12) := box13231_9_gram16_rightRows.map Grid.ofRows
private theorem box13231_9_gram16_right_eq : splitChild? row13231Orientation.signs box13231_9_gram16_run0 0 0 3 4 (64404726309265) true = box13231_9_gram16_right := by decide +kernel

private def box13231_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram16_left.bind (run row13231Orientation.signs 32 0x709690766074605276a1617065b35043605276a163a090a6a3b4a1b4a0b4607465b354b3b143b0435043605276a1a971907163b9b3a763a7b1a7a1b4a37465b354b37183b143b14063b963a7a3b49384b374b074847381437043504390414031))).map Grid.toRows)
private def box13231_9_gram17_run0 : Option (Grid 12) := box13231_9_gram17_run0Rows.map Grid.ofRows
private theorem box13231_9_gram17_run0_eq : (box13231_9_gram16_left.bind (run row13231Orientation.signs 32 0x709690766074605276a1617065b35043605276a163a090a6a3b4a1b4a0b4607465b354b3b143b0435043605276a1a971907163b9b3a763a7b1a7a1b4a37465b354b37183b143b14063b963a7a3b49384b374b074847381437043504390414031)) = box13231_9_gram17_run0 := by decide +kernel

private def box13231_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram17_run0.bind (run row13231Orientation.signs 16 0x709690766074605276a1617065b35043605276a163a090a6a3b4a1b4a0b46074))).map Grid.toRows)
private def box13231_9_gram17_run32 : Option (Grid 12) := box13231_9_gram17_run32Rows.map Grid.ofRows
private theorem box13231_9_gram17_run32_eq : (box13231_9_gram17_run0.bind (run row13231Orientation.signs 16 0x709690766074605276a1617065b35043605276a163a090a6a3b4a1b4a0b46074)) = box13231_9_gram17_run32 := by decide +kernel

private theorem box13231_9_gram17_run : box13231_9_gram16_left.bind (run row13231Orientation.signs 48 0x709690766074605276a1617065b35043605276a163a090a6a3b4a1b4a0b4607465b354b3b143b0435043605276a1a971907163b9b3a763a7b1a7a1b4a37465b354b37183b143b14063b963a7a3b49384b374b074847381437043504390414031) = box13231_9_gram17_run32 :=
  run_from_eq row13231Orientation.signs 32 16 0x709690766074605276a1617065b35043605276a163a090a6a3b4a1b4a0b4607465b354b3b143b0435043605276a1a971907163b9b3a763a7b1a7a1b4a37465b354b37183b143b14063b963a7a3b49384b374b074847381437043504390414031 box13231_9_gram17_run0_eq (box13231_9_gram17_run32_eq)

def box13231_9_gram17 : Tree 12 := .close 48 0x709690766074605276a1617065b35043605276a163a090a6a3b4a1b4a0b4607465b354b3b143b0435043605276a1a971907163b9b3a763a7b1a7a1b4a37465b354b37183b143b14063b963a7a3b49384b374b074847381437043504390414031
private theorem box13231_9_gram17_checked : box13231_9_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram17_run (by decide +kernel)

private def box13231_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram16_right.bind (run row13231Orientation.signs 32 0x32ba32b9b38792a6a296b2859384a2b3b253b84392b084908240324090b642a690a6a2b3b253b0436052a97142503240b387b285a3b4a1b4b8a4a384508465b354b34253b143b8408240324063b960b9a8b7b38742a671838143904380435043b840b140a230421063a7b1a7a3b4a0b4b8a4a3849384937454b38473b04390414031))).map Grid.toRows)
private def box13231_9_gram18_run0 : Option (Grid 12) := box13231_9_gram18_run0Rows.map Grid.ofRows
private theorem box13231_9_gram18_run0_eq : (box13231_9_gram16_right.bind (run row13231Orientation.signs 32 0x32ba32b9b38792a6a296b2859384a2b3b253b84392b084908240324090b642a690a6a2b3b253b0436052a97142503240b387b285a3b4a1b4b8a4a384508465b354b34253b143b8408240324063b960b9a8b7b38742a671838143904380435043b840b140a230421063a7b1a7a3b4a0b4b8a4a3849384937454b38473b04390414031)) = box13231_9_gram18_run0 := by decide +kernel

private def box13231_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram18_run0.bind (run row13231Orientation.signs 32 0x32ba32b9b38792a6a296b2859384a2b3b253b84392b084908240324090b642a690a6a2b3b253b0436052a97142503240b387b285a3b4a1b4b8a4a384508465b354b3))).map Grid.toRows)
private def box13231_9_gram18_run32 : Option (Grid 12) := box13231_9_gram18_run32Rows.map Grid.ofRows
private theorem box13231_9_gram18_run32_eq : (box13231_9_gram18_run0.bind (run row13231Orientation.signs 32 0x32ba32b9b38792a6a296b2859384a2b3b253b84392b084908240324090b642a690a6a2b3b253b0436052a97142503240b387b285a3b4a1b4b8a4a384508465b354b3)) = box13231_9_gram18_run32 := by decide +kernel

private def box13231_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram18_run32.bind (run row13231Orientation.signs 1 0x32ba))).map Grid.toRows)
private def box13231_9_gram18_run64 : Option (Grid 12) := box13231_9_gram18_run64Rows.map Grid.ofRows
private theorem box13231_9_gram18_run64_eq : (box13231_9_gram18_run32.bind (run row13231Orientation.signs 1 0x32ba)) = box13231_9_gram18_run64 := by decide +kernel

private theorem box13231_9_gram18_run : box13231_9_gram16_right.bind (run row13231Orientation.signs 65 0x32ba32b9b38792a6a296b2859384a2b3b253b84392b084908240324090b642a690a6a2b3b253b0436052a97142503240b387b285a3b4a1b4b8a4a384508465b354b34253b143b8408240324063b960b9a8b7b38742a671838143904380435043b840b140a230421063a7b1a7a3b4a0b4b8a4a3849384937454b38473b04390414031) = box13231_9_gram18_run64 :=
  run_from_eq row13231Orientation.signs 32 33 0x32ba32b9b38792a6a296b2859384a2b3b253b84392b084908240324090b642a690a6a2b3b253b0436052a97142503240b387b285a3b4a1b4b8a4a384508465b354b34253b143b8408240324063b960b9a8b7b38742a671838143904380435043b840b140a230421063a7b1a7a3b4a0b4b8a4a3849384937454b38473b04390414031 box13231_9_gram18_run0_eq (run_from_eq row13231Orientation.signs 32 1 0x32ba32b9b38792a6a296b2859384a2b3b253b84392b084908240324090b642a690a6a2b3b253b0436052a97142503240b387b285a3b4a1b4b8a4a384508465b354b3 box13231_9_gram18_run32_eq (box13231_9_gram18_run64_eq))

def box13231_9_gram18 : Tree 12 := .close 65 0x32ba32b9b38792a6a296b2859384a2b3b253b84392b084908240324090b642a690a6a2b3b253b0436052a97142503240b387b285a3b4a1b4b8a4a384508465b354b34253b143b8408240324063b960b9a8b7b38742a671838143904380435043b840b140a230421063a7b1a7a3b4a0b4b8a4a3849384937454b38473b04390414031
private theorem box13231_9_gram18_checked : box13231_9_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram18_run (by decide +kernel)

def box13231_9_gram16 : Tree 12 := .split 6 0xb6a476a46194ba74a9749174 3 4 (64404726309265) box13231_9_gram17 box13231_9_gram18
private theorem box13231_9_gram16_checked : box13231_9_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram16_run box13231_9_gram16_left_eq box13231_9_gram16_right_eq box13231_9_gram17_checked box13231_9_gram18_checked

def box13231_9_gram14 : Tree 12 := .split 7 0x708380439374b054847350434031 4 7 (-129217158691058) box13231_9_gram15 box13231_9_gram16
private theorem box13231_9_gram14_checked : box13231_9_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram14_run box13231_9_gram14_left_eq box13231_9_gram14_right_eq box13231_9_gram15_checked box13231_9_gram16_checked

def box13231_9_gram6 : Tree 12 := .split 1 0xba74 3 4 (50708953160148) box13231_9_gram7 box13231_9_gram14
private theorem box13231_9_gram6_checked : box13231_9_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram6_run box13231_9_gram6_left_eq box13231_9_gram6_right_eq box13231_9_gram7_checked box13231_9_gram14_checked

def box13231_9_gram2 : Tree 12 := .split 1 0x54b3 4 7 (-143034492847238) box13231_9_gram3 box13231_9_gram6
private theorem box13231_9_gram2_checked : box13231_9_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram2_run box13231_9_gram2_left_eq box13231_9_gram2_right_eq box13231_9_gram3_checked box13231_9_gram6_checked

private def box13231_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram1_right.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a461947084b8a37483847380738143b04370434031a8b7a3b7b3874387a3b4b8a47084ba749174b8a374838473807370434031a8b7a3b7b3874387a3b4b8a47084ba74b8a3748384738073b0a7b3874387a3b4a0b4b8a4a0847084ba74b8a3748384738073b0437043a5b754b7a3b74387a3b47084ba74937474838473a04190414031))).map Grid.toRows)
private def box13231_9_gram19_run0 : Option (Grid 12) := box13231_9_gram19_run0Rows.map Grid.ofRows
private theorem box13231_9_gram19_run0_eq : (box13231_9_gram1_right.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a461947084b8a37483847380738143b04370434031a8b7a3b7b3874387a3b4b8a47084ba749174b8a374838473807370434031a8b7a3b7b3874387a3b4b8a47084ba74b8a3748384738073b0a7b3874387a3b4a0b4b8a4a0847084ba74b8a3748384738073b0437043a5b754b7a3b74387a3b47084ba74937474838473a04190414031)) = box13231_9_gram19_run0 := by decide +kernel

private def box13231_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_run0.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a461947084b8a37483847380738143b04370434031a8b7a3b7b3874387a3b4b8a47084ba749174b8a374838473807370434031a8b7a3b7b3874387a3b4b8a47084ba74))).map Grid.toRows)
private def box13231_9_gram19_run32 : Option (Grid 12) := box13231_9_gram19_run32Rows.map Grid.ofRows
private theorem box13231_9_gram19_run32_eq : (box13231_9_gram19_run0.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a461947084b8a37483847380738143b04370434031a8b7a3b7b3874387a3b4b8a47084ba749174b8a374838473807370434031a8b7a3b7b3874387a3b4b8a47084ba74)) = box13231_9_gram19_run32 := by decide +kernel

private def box13231_9_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_run32.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a46194))).map Grid.toRows)
private def box13231_9_gram19_run64 : Option (Grid 12) := box13231_9_gram19_run64Rows.map Grid.ofRows
private theorem box13231_9_gram19_run64_eq : (box13231_9_gram19_run32.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a46194)) = box13231_9_gram19_run64 := by decide +kernel

private def box13231_9_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_run64.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387))).map Grid.toRows)
private def box13231_9_gram19_run96 : Option (Grid 12) := box13231_9_gram19_run96Rows.map Grid.ofRows
private theorem box13231_9_gram19_run96_eq : (box13231_9_gram19_run64.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387)) = box13231_9_gram19_run96 := by decide +kernel

private def box13231_9_gram19_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_run96.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7))).map Grid.toRows)
private def box13231_9_gram19_run128 : Option (Grid 12) := box13231_9_gram19_run128Rows.map Grid.ofRows
private theorem box13231_9_gram19_run128_eq : (box13231_9_gram19_run96.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7)) = box13231_9_gram19_run128 := by decide +kernel

private def box13231_9_gram19_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_run128.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130))).map Grid.toRows)
private def box13231_9_gram19_run160 : Option (Grid 12) := box13231_9_gram19_run160Rows.map Grid.ofRows
private theorem box13231_9_gram19_run160_eq : (box13231_9_gram19_run128.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130)) = box13231_9_gram19_run160 := by decide +kernel

private def box13231_9_gram19_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_run160.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840))).map Grid.toRows)
private def box13231_9_gram19_run192 : Option (Grid 12) := box13231_9_gram19_run192Rows.map Grid.ofRows
private theorem box13231_9_gram19_run192_eq : (box13231_9_gram19_run160.bind (run row13231Orientation.signs 32 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840)) = box13231_9_gram19_run192 := by decide +kernel

private def box13231_9_gram19_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_run192.bind (run row13231Orientation.signs 25 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052))).map Grid.toRows)
private def box13231_9_gram19_run224 : Option (Grid 12) := box13231_9_gram19_run224Rows.map Grid.ofRows
private theorem box13231_9_gram19_run224_eq : (box13231_9_gram19_run192.bind (run row13231Orientation.signs 25 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052)) = box13231_9_gram19_run224 := by decide +kernel

private theorem box13231_9_gram19_run : box13231_9_gram1_right.bind (run row13231Orientation.signs 249 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a461947084b8a37483847380738143b04370434031a8b7a3b7b3874387a3b4b8a47084ba749174b8a374838473807370434031a8b7a3b7b3874387a3b4b8a47084ba74b8a3748384738073b0a7b3874387a3b4a0b4b8a4a0847084ba74b8a3748384738073b0437043a5b754b7a3b74387a3b47084ba74937474838473a04190414031) = box13231_9_gram19_run224 :=
  run_from_eq row13231Orientation.signs 32 217 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a461947084b8a37483847380738143b04370434031a8b7a3b7b3874387a3b4b8a47084ba749174b8a374838473807370434031a8b7a3b7b3874387a3b4b8a47084ba74b8a3748384738073b0a7b3874387a3b4a0b4b8a4a0847084ba74b8a3748384738073b0437043a5b754b7a3b74387a3b47084ba74937474838473a04190414031 box13231_9_gram19_run0_eq (run_from_eq row13231Orientation.signs 32 185 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a461947084b8a37483847380738143b04370434031a8b7a3b7b3874387a3b4b8a47084ba749174b8a374838473807370434031a8b7a3b7b3874387a3b4b8a47084ba74 box13231_9_gram19_run32_eq (run_from_eq row13231Orientation.signs 32 153 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a46194 box13231_9_gram19_run64_eq (run_from_eq row13231Orientation.signs 32 121 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387 box13231_9_gram19_run96_eq (run_from_eq row13231Orientation.signs 32 89 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7 box13231_9_gram19_run128_eq (run_from_eq row13231Orientation.signs 32 57 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130 box13231_9_gram19_run160_eq (run_from_eq row13231Orientation.signs 32 25 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840 box13231_9_gram19_run192_eq (box13231_9_gram19_run224_eq)))))))

private def box13231_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram19_run224 0 0 3 4 (92912857305509) false).map Grid.toRows)
private def box13231_9_gram19_left : Option (Grid 12) := box13231_9_gram19_leftRows.map Grid.ofRows
private theorem box13231_9_gram19_left_eq : splitChild? row13231Orientation.signs box13231_9_gram19_run224 0 0 3 4 (92912857305509) false = box13231_9_gram19_left := by decide +kernel

private def box13231_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_9_gram19_run224 0 0 3 4 (92912857305509) true).map Grid.toRows)
private def box13231_9_gram19_right : Option (Grid 12) := box13231_9_gram19_rightRows.map Grid.ofRows
private theorem box13231_9_gram19_right_eq : splitChild? row13231Orientation.signs box13231_9_gram19_run224 0 0 3 4 (92912857305509) true = box13231_9_gram19_right := by decide +kernel

private def box13231_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_left.bind (run row13231Orientation.signs 32 0xb096b6a4b653b043605263b06480b9408640652053a8a8b786b7b3a763a7b38790b6a3b4b8a4b6a46094a584a3845084ba74b874a5b365b354b374838473b043904380435043605276a1403163a071306120))).map Grid.toRows)
private def box13231_9_gram20_run0 : Option (Grid 12) := box13231_9_gram20_run0Rows.map Grid.ofRows
private theorem box13231_9_gram20_run0_eq : (box13231_9_gram19_left.bind (run row13231Orientation.signs 32 0xb096b6a4b653b043605263b06480b9408640652053a8a8b786b7b3a763a7b38790b6a3b4b8a4b6a46094a584a3845084ba74b874a5b365b354b374838473b043904380435043605276a1403163a071306120)) = box13231_9_gram20_run0 := by decide +kernel

private def box13231_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram20_run0.bind (run row13231Orientation.signs 9 0xb096b6a4b653b043605263b06480b9408640))).map Grid.toRows)
private def box13231_9_gram20_run32 : Option (Grid 12) := box13231_9_gram20_run32Rows.map Grid.ofRows
private theorem box13231_9_gram20_run32_eq : (box13231_9_gram20_run0.bind (run row13231Orientation.signs 9 0xb096b6a4b653b043605263b06480b9408640)) = box13231_9_gram20_run32 := by decide +kernel

private theorem box13231_9_gram20_run : box13231_9_gram19_left.bind (run row13231Orientation.signs 41 0xb096b6a4b653b043605263b06480b9408640652053a8a8b786b7b3a763a7b38790b6a3b4b8a4b6a46094a584a3845084ba74b874a5b365b354b374838473b043904380435043605276a1403163a071306120) = box13231_9_gram20_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0xb096b6a4b653b043605263b06480b9408640652053a8a8b786b7b3a763a7b38790b6a3b4b8a4b6a46094a584a3845084ba74b874a5b365b354b374838473b043904380435043605276a1403163a071306120 box13231_9_gram20_run0_eq (box13231_9_gram20_run32_eq)

def box13231_9_gram20 : Tree 12 := .close 41 0xb096b6a4b653b043605263b06480b9408640652053a8a8b786b7b3a763a7b38790b6a3b4b8a4b6a46094a584a3845084ba74b874a5b365b354b374838473b043904380435043605276a1403163a071306120
private theorem box13231_9_gram20_checked : box13231_9_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box13231_9_gram20_run (by decide +kernel)

private def box13231_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_9_gram19_right.bind (run row13231Orientation.signs 1 0x7043))).map Grid.toRows)
private def box13231_9_gram21_run0 : Option (Grid 12) := box13231_9_gram21_run0Rows.map Grid.ofRows
private theorem box13231_9_gram21_run0_eq : (box13231_9_gram19_right.bind (run row13231Orientation.signs 1 0x7043)) = box13231_9_gram21_run0 := by decide +kernel

private theorem box13231_9_gram21_run : box13231_9_gram19_right.bind (run row13231Orientation.signs 1 0x7043) = box13231_9_gram21_run0 :=
  box13231_9_gram21_run0_eq

def box13231_9_gram21 : Tree 12 := .close 1 0x7043
private theorem box13231_9_gram21_checked : box13231_9_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box13231_9_gram21_run (by decide +kernel)

def box13231_9_gram19 : Tree 12 := .split 249 0xa8b7a3b763a7b387a3b4a1b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b143b043904370436052403163a0b8402130a8b7a3b763a7b1a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b840a2302130a8b7a3b763a7b3874387a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b043904370436052403163a0b84032404210a8b7a3b763a7b387438742a6a3b4a0b4b8a4b6a4609470845084ba74b074907465b354b3748384738073b0439043704360524031b840a230213063b9a8b7a3b763a7b3874387a3b4a0b4b8a4b6a470845084ba74b07465b354b3748384738073b0437043403132a0b840a23063b9a8b7a3b763a7b3874387b187a3b4a0b4b8a4b6a476a461947084b8a37483847380738143b04370434031a8b7a3b7b3874387a3b4b8a47084ba749174b8a374838473807370434031a8b7a3b7b3874387a3b4b8a47084ba74b8a3748384738073b0a7b3874387a3b4a0b4b8a4a0847084ba74b8a3748384738073b0437043a5b754b7a3b74387a3b47084ba74937474838473a04190414031 3 4 (92912857305509) box13231_9_gram20 box13231_9_gram21
private theorem box13231_9_gram19_checked : box13231_9_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_9_gram19_run box13231_9_gram19_left_eq box13231_9_gram19_right_eq box13231_9_gram20_checked box13231_9_gram21_checked

def box13231_9_gram1 : Tree 12 := .split 4 0x54b7649775844371 3 4 (78100499458383) box13231_9_gram2 box13231_9_gram19
theorem box13231_9_gram1_checked : box13231_9_gram1.checkToFrom row13231Orientation.signs (fun _ => false) box13231_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13231_9_gram1_run box13231_9_gram1_left_eq box13231_9_gram1_right_eq box13231_9_gram2_checked box13231_9_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
