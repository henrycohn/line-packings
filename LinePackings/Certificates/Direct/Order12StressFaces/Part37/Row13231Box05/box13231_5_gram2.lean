module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05.Bounds

/-! # Gram checks for row 13231 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram1_left.bind (run row13231Orientation.signs 2 0x64977584))).map Grid.toRows)
private def box13231_5_gram2_run0 : Option (Grid 12) := box13231_5_gram2_run0Rows.map Grid.ofRows
private theorem box13231_5_gram2_run0_eq : (box13231_5_gram1_left.bind (run row13231Orientation.signs 2 0x64977584)) = box13231_5_gram2_run0 := by decide +kernel

private theorem box13231_5_gram2_run : box13231_5_gram1_left.bind (run row13231Orientation.signs 2 0x64977584) = box13231_5_gram2_run0 :=
  box13231_5_gram2_run0_eq

private def box13231_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram2_run0 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box13231_5_gram2_left : Option (Grid 12) := box13231_5_gram2_leftRows.map Grid.ofRows
private theorem box13231_5_gram2_left_eq : splitChild? row13231Orientation.signs box13231_5_gram2_run0 0 0 3 4 (65738790323292) false = box13231_5_gram2_left := by decide +kernel

private def box13231_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram2_run0 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box13231_5_gram2_right : Option (Grid 12) := box13231_5_gram2_rightRows.map Grid.ofRows
private theorem box13231_5_gram2_right_eq : splitChild? row13231Orientation.signs box13231_5_gram2_run0 0 0 3 4 (65738790323292) true = box13231_5_gram2_right := by decide +kernel

private def box13231_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram2_left.bind (run row13231Orientation.signs 4 0xb053504354b34031))).map Grid.toRows)
private def box13231_5_gram3_run0 : Option (Grid 12) := box13231_5_gram3_run0Rows.map Grid.ofRows
private theorem box13231_5_gram3_run0_eq : (box13231_5_gram2_left.bind (run row13231Orientation.signs 4 0xb053504354b34031)) = box13231_5_gram3_run0 := by decide +kernel

private theorem box13231_5_gram3_run : box13231_5_gram2_left.bind (run row13231Orientation.signs 4 0xb053504354b34031) = box13231_5_gram3_run0 :=
  box13231_5_gram3_run0_eq

private def box13231_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram3_run0 0 0 4 7 (-138512305581273) false).map Grid.toRows)
private def box13231_5_gram3_left : Option (Grid 12) := box13231_5_gram3_leftRows.map Grid.ofRows
private theorem box13231_5_gram3_left_eq : splitChild? row13231Orientation.signs box13231_5_gram3_run0 0 0 4 7 (-138512305581273) false = box13231_5_gram3_left := by decide +kernel

private def box13231_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram3_run0 0 0 4 7 (-138512305581273) true).map Grid.toRows)
private def box13231_5_gram3_right : Option (Grid 12) := box13231_5_gram3_rightRows.map Grid.ofRows
private theorem box13231_5_gram3_right_eq : splitChild? row13231Orientation.signs box13231_5_gram3_run0 0 0 4 7 (-138512305581273) true = box13231_5_gram3_right := by decide +kernel

private def box13231_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram3_left.bind (run row13231Orientation.signs 5 0x61946497937491748174))).map Grid.toRows)
private def box13231_5_gram4_run0 : Option (Grid 12) := box13231_5_gram4_run0Rows.map Grid.ofRows
private theorem box13231_5_gram4_run0_eq : (box13231_5_gram3_left.bind (run row13231Orientation.signs 5 0x61946497937491748174)) = box13231_5_gram4_run0 := by decide +kernel

private theorem box13231_5_gram4_run : box13231_5_gram3_left.bind (run row13231Orientation.signs 5 0x61946497937491748174) = box13231_5_gram4_run0 :=
  box13231_5_gram4_run0_eq

private def box13231_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram4_run0 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box13231_5_gram4_left : Option (Grid 12) := box13231_5_gram4_leftRows.map Grid.ofRows
private theorem box13231_5_gram4_left_eq : splitChild? row13231Orientation.signs box13231_5_gram4_run0 0 0 3 4 (42361172280489) false = box13231_5_gram4_left := by decide +kernel

private def box13231_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram4_run0 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box13231_5_gram4_right : Option (Grid 12) := box13231_5_gram4_rightRows.map Grid.ofRows
private theorem box13231_5_gram4_right_eq : splitChild? row13231Orientation.signs box13231_5_gram4_run0 0 0 3 4 (42361172280489) true = box13231_5_gram4_right := by decide +kernel

private def box13231_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram4_left.bind (run row13231Orientation.signs 24 0x504365a454b3b843b3877183b8438143804365a190315120a5b4b8a4a584a384ba7454b3748384735143504393414031))).map Grid.toRows)
private def box13231_5_gram5_run0 : Option (Grid 12) := box13231_5_gram5_run0Rows.map Grid.ofRows
private theorem box13231_5_gram5_run0_eq : (box13231_5_gram4_left.bind (run row13231Orientation.signs 24 0x504365a454b3b843b3877183b8438143804365a190315120a5b4b8a4a584a384ba7454b3748384735143504393414031)) = box13231_5_gram5_run0 := by decide +kernel

private theorem box13231_5_gram5_run : box13231_5_gram4_left.bind (run row13231Orientation.signs 24 0x504365a454b3b843b3877183b8438143804365a190315120a5b4b8a4a584a384ba7454b3748384735143504393414031) = box13231_5_gram5_run0 :=
  box13231_5_gram5_run0_eq

private def box13231_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram5_run0 0 0 4 7 (-152349561438566) false).map Grid.toRows)
private def box13231_5_gram5_left : Option (Grid 12) := box13231_5_gram5_leftRows.map Grid.ofRows
private theorem box13231_5_gram5_left_eq : splitChild? row13231Orientation.signs box13231_5_gram5_run0 0 0 4 7 (-152349561438566) false = box13231_5_gram5_left := by decide +kernel

private def box13231_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram5_run0 0 0 4 7 (-152349561438566) true).map Grid.toRows)
private def box13231_5_gram5_right : Option (Grid 12) := box13231_5_gram5_rightRows.map Grid.ofRows
private theorem box13231_5_gram5_right_eq : splitChild? row13231Orientation.signs box13231_5_gram5_run0 0 0 4 7 (-152349561438566) true = box13231_5_gram5_right := by decide +kernel

private def box13231_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram5_left.bind (run row13231Orientation.signs 20 0x907670848043605276a165a19031617051a8a5b476a4719493847084ba7493749174817484736052))).map Grid.toRows)
private def box13231_5_gram6_run0 : Option (Grid 12) := box13231_5_gram6_run0Rows.map Grid.ofRows
private theorem box13231_5_gram6_run0_eq : (box13231_5_gram5_left.bind (run row13231Orientation.signs 20 0x907670848043605276a165a19031617051a8a5b476a4719493847084ba7493749174817484736052)) = box13231_5_gram6_run0 := by decide +kernel

private theorem box13231_5_gram6_run : box13231_5_gram5_left.bind (run row13231Orientation.signs 20 0x907670848043605276a165a19031617051a8a5b476a4719493847084ba7493749174817484736052) = box13231_5_gram6_run0 :=
  box13231_5_gram6_run0_eq

def box13231_5_gram6 : Tree 12 := .close 20 0x907670848043605276a165a19031617051a8a5b476a4719493847084ba7493749174817484736052
private theorem box13231_5_gram6_checked : box13231_5_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram6_run (by decide +kernel)

private def box13231_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram5_right.bind (run row13231Orientation.signs 32 0x4096907670849074907380736073605276a165a170616480638061708640512086b764a76197a5b454b351435043605276a165a161706197b387a5b4538454b3b843605276a165a16170613063b963a7b387a5b4b8a4b6a476a47084ba74a374514360525120))).map Grid.toRows)
private def box13231_5_gram7_run0 : Option (Grid 12) := box13231_5_gram7_run0Rows.map Grid.ofRows
private theorem box13231_5_gram7_run0_eq : (box13231_5_gram5_right.bind (run row13231Orientation.signs 32 0x4096907670849074907380736073605276a165a170616480638061708640512086b764a76197a5b454b351435043605276a165a161706197b387a5b4538454b3b843605276a165a16170613063b963a7b387a5b4b8a4b6a476a47084ba74a374514360525120)) = box13231_5_gram7_run0 := by decide +kernel

private def box13231_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram7_run0.bind (run row13231Orientation.signs 19 0x4096907670849074907380736073605276a165a170616480638061708640512086b764a76197))).map Grid.toRows)
private def box13231_5_gram7_run32 : Option (Grid 12) := box13231_5_gram7_run32Rows.map Grid.ofRows
private theorem box13231_5_gram7_run32_eq : (box13231_5_gram7_run0.bind (run row13231Orientation.signs 19 0x4096907670849074907380736073605276a165a170616480638061708640512086b764a76197)) = box13231_5_gram7_run32 := by decide +kernel

private theorem box13231_5_gram7_run : box13231_5_gram5_right.bind (run row13231Orientation.signs 51 0x4096907670849074907380736073605276a165a170616480638061708640512086b764a76197a5b454b351435043605276a165a161706197b387a5b4538454b3b843605276a165a16170613063b963a7b387a5b4b8a4b6a476a47084ba74a374514360525120) = box13231_5_gram7_run32 :=
  run_from_eq row13231Orientation.signs 32 19 0x4096907670849074907380736073605276a165a170616480638061708640512086b764a76197a5b454b351435043605276a165a161706197b387a5b4538454b3b843605276a165a16170613063b963a7b387a5b4b8a4b6a476a47084ba74a374514360525120 box13231_5_gram7_run0_eq (box13231_5_gram7_run32_eq)

def box13231_5_gram7 : Tree 12 := .close 51 0x4096907670849074907380736073605276a165a170616480638061708640512086b764a76197a5b454b351435043605276a165a161706197b387a5b4538454b3b843605276a165a16170613063b963a7b387a5b4b8a4b6a476a47084ba74a374514360525120
private theorem box13231_5_gram7_checked : box13231_5_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram7_run (by decide +kernel)

def box13231_5_gram5 : Tree 12 := .split 24 0x504365a454b3b843b3877183b8438143804365a190315120a5b4b8a4a584a384ba7454b3748384735143504393414031 4 7 (-152349561438566) box13231_5_gram6 box13231_5_gram7
private theorem box13231_5_gram5_checked : box13231_5_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram5_run box13231_5_gram5_left_eq box13231_5_gram5_right_eq box13231_5_gram6_checked box13231_5_gram7_checked

private def box13231_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram4_right.bind (run row13231Orientation.signs 30 0x40969076605276a190716071a1847084508465b371838143804370435043903163b9b3a763a7a3b4b6a476a4a38493845384ba749374748384734031))).map Grid.toRows)
private def box13231_5_gram8_run0 : Option (Grid 12) := box13231_5_gram8_run0Rows.map Grid.ofRows
private theorem box13231_5_gram8_run0_eq : (box13231_5_gram4_right.bind (run row13231Orientation.signs 30 0x40969076605276a190716071a1847084508465b371838143804370435043903163b9b3a763a7a3b4b6a476a4a38493845384ba749374748384734031)) = box13231_5_gram8_run0 := by decide +kernel

private theorem box13231_5_gram8_run : box13231_5_gram4_right.bind (run row13231Orientation.signs 30 0x40969076605276a190716071a1847084508465b371838143804370435043903163b9b3a763a7a3b4b6a476a4a38493845384ba749374748384734031) = box13231_5_gram8_run0 :=
  box13231_5_gram8_run0_eq

def box13231_5_gram8 : Tree 12 := .close 30 0x40969076605276a190716071a1847084508465b371838143804370435043903163b9b3a763a7a3b4b6a476a4a38493845384ba749374748384734031
private theorem box13231_5_gram8_checked : box13231_5_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram8_run (by decide +kernel)

def box13231_5_gram4 : Tree 12 := .split 5 0x61946497937491748174 3 4 (42361172280489) box13231_5_gram5 box13231_5_gram8
private theorem box13231_5_gram4_checked : box13231_5_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram4_run box13231_5_gram4_left_eq box13231_5_gram4_right_eq box13231_5_gram5_checked box13231_5_gram8_checked

private theorem box13231_5_gram9_run : box13231_5_gram3_right.bind (run row13231Orientation.signs 0 0x0) = box13231_5_gram3_right :=
  run_from_zero row13231Orientation.signs 0 box13231_5_gram3_right

private def box13231_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram3_right 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box13231_5_gram9_left : Option (Grid 12) := box13231_5_gram9_leftRows.map Grid.ofRows
private theorem box13231_5_gram9_left_eq : splitChild? row13231Orientation.signs box13231_5_gram3_right 0 0 3 4 (42361172280489) false = box13231_5_gram9_left := by decide +kernel

private def box13231_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram3_right 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box13231_5_gram9_right : Option (Grid 12) := box13231_5_gram9_rightRows.map Grid.ofRows
private theorem box13231_5_gram9_right_eq : splitChild? row13231Orientation.signs box13231_5_gram3_right 0 0 3 4 (42361172280489) true = box13231_5_gram9_right := by decide +kernel

private def box13231_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram9_left.bind (run row13231Orientation.signs 3 0xb05454b34031))).map Grid.toRows)
private def box13231_5_gram10_run0 : Option (Grid 12) := box13231_5_gram10_run0Rows.map Grid.ofRows
private theorem box13231_5_gram10_run0_eq : (box13231_5_gram9_left.bind (run row13231Orientation.signs 3 0xb05454b34031)) = box13231_5_gram10_run0 := by decide +kernel

private theorem box13231_5_gram10_run : box13231_5_gram9_left.bind (run row13231Orientation.signs 3 0xb05454b34031) = box13231_5_gram10_run0 :=
  box13231_5_gram10_run0_eq

private def box13231_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram10_run0 0 0 4 7 (-121024528103997) false).map Grid.toRows)
private def box13231_5_gram10_left : Option (Grid 12) := box13231_5_gram10_leftRows.map Grid.ofRows
private theorem box13231_5_gram10_left_eq : splitChild? row13231Orientation.signs box13231_5_gram10_run0 0 0 4 7 (-121024528103997) false = box13231_5_gram10_left := by decide +kernel

private def box13231_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram10_run0 0 0 4 7 (-121024528103997) true).map Grid.toRows)
private def box13231_5_gram10_right : Option (Grid 12) := box13231_5_gram10_rightRows.map Grid.ofRows
private theorem box13231_5_gram10_right_eq : splitChild? row13231Orientation.signs box13231_5_gram10_run0 0 0 4 7 (-121024528103997) true = box13231_5_gram10_right := by decide +kernel

private def box13231_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram10_left.bind (run row13231Orientation.signs 22 0xa5b7b3a763a775b4a3b454b370b37543b043b3a7a3b4b3a7a3b4b6a476a46394a9b7b3a76497a3b4ba749374))).map Grid.toRows)
private def box13231_5_gram11_run0 : Option (Grid 12) := box13231_5_gram11_run0Rows.map Grid.ofRows
private theorem box13231_5_gram11_run0_eq : (box13231_5_gram10_left.bind (run row13231Orientation.signs 22 0xa5b7b3a763a775b4a3b454b370b37543b043b3a7a3b4b3a7a3b4b6a476a46394a9b7b3a76497a3b4ba749374)) = box13231_5_gram11_run0 := by decide +kernel

private theorem box13231_5_gram11_run : box13231_5_gram10_left.bind (run row13231Orientation.signs 22 0xa5b7b3a763a775b4a3b454b370b37543b043b3a7a3b4b3a7a3b4b6a476a46394a9b7b3a76497a3b4ba749374) = box13231_5_gram11_run0 :=
  box13231_5_gram11_run0_eq

private def box13231_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram11_run0 0 0 3 4 (30672363259087) false).map Grid.toRows)
private def box13231_5_gram11_left : Option (Grid 12) := box13231_5_gram11_leftRows.map Grid.ofRows
private theorem box13231_5_gram11_left_eq : splitChild? row13231Orientation.signs box13231_5_gram11_run0 0 0 3 4 (30672363259087) false = box13231_5_gram11_left := by decide +kernel

private def box13231_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram11_run0 0 0 3 4 (30672363259087) true).map Grid.toRows)
private def box13231_5_gram11_right : Option (Grid 12) := box13231_5_gram11_rightRows.map Grid.ofRows
private theorem box13231_5_gram11_right_eq : splitChild? row13231Orientation.signs box13231_5_gram11_run0 0 0 3 4 (30672363259087) true = box13231_5_gram11_right := by decide +kernel

private def box13231_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram11_left.bind (run row13231Orientation.signs 19 0x976076406430632063a790a6a3b46052a071907165a4a58454b38473a0737043504390414031))).map Grid.toRows)
private def box13231_5_gram12_run0 : Option (Grid 12) := box13231_5_gram12_run0Rows.map Grid.ofRows
private theorem box13231_5_gram12_run0_eq : (box13231_5_gram11_left.bind (run row13231Orientation.signs 19 0x976076406430632063a790a6a3b46052a071907165a4a58454b38473a0737043504390414031)) = box13231_5_gram12_run0 := by decide +kernel

private theorem box13231_5_gram12_run : box13231_5_gram11_left.bind (run row13231Orientation.signs 19 0x976076406430632063a790a6a3b46052a071907165a4a58454b38473a0737043504390414031) = box13231_5_gram12_run0 :=
  box13231_5_gram12_run0_eq

def box13231_5_gram12 : Tree 12 := .close 19 0x976076406430632063a790a6a3b46052a071907165a4a58454b38473a0737043504390414031
private theorem box13231_5_gram12_checked : box13231_5_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram12_run (by decide +kernel)

private def box13231_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram11_right.bind (run row13231Orientation.signs 19 0x409890b690a6a0b4b04380436052a071907165a4a584607465b354b384737043504390414031))).map Grid.toRows)
private def box13231_5_gram13_run0 : Option (Grid 12) := box13231_5_gram13_run0Rows.map Grid.ofRows
private theorem box13231_5_gram13_run0_eq : (box13231_5_gram11_right.bind (run row13231Orientation.signs 19 0x409890b690a6a0b4b04380436052a071907165a4a584607465b354b384737043504390414031)) = box13231_5_gram13_run0 := by decide +kernel

private theorem box13231_5_gram13_run : box13231_5_gram11_right.bind (run row13231Orientation.signs 19 0x409890b690a6a0b4b04380436052a071907165a4a584607465b354b384737043504390414031) = box13231_5_gram13_run0 :=
  box13231_5_gram13_run0_eq

def box13231_5_gram13 : Tree 12 := .close 19 0x409890b690a6a0b4b04380436052a071907165a4a584607465b354b384737043504390414031
private theorem box13231_5_gram13_checked : box13231_5_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram13_run (by decide +kernel)

def box13231_5_gram11 : Tree 12 := .split 22 0xa5b7b3a763a775b4a3b454b370b37543b043b3a7a3b4b3a7a3b4b6a476a46394a9b7b3a76497a3b4ba749374 3 4 (30672363259087) box13231_5_gram12 box13231_5_gram13
private theorem box13231_5_gram11_checked : box13231_5_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram11_run box13231_5_gram11_left_eq box13231_5_gram11_right_eq box13231_5_gram12_checked box13231_5_gram13_checked

private def box13231_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram10_right.bind (run row13231Orientation.signs 32 0x70969076605276a190716170612090a665a454b3704350436052a071a031a9b7b3a7a3b4a1b465a4b17454b370b3a073b0439041a5b7b3a7b1a7a3b476a46194ba7491747543))).map Grid.toRows)
private def box13231_5_gram14_run0 : Option (Grid 12) := box13231_5_gram14_run0Rows.map Grid.ofRows
private theorem box13231_5_gram14_run0_eq : (box13231_5_gram10_right.bind (run row13231Orientation.signs 32 0x70969076605276a190716170612090a665a454b3704350436052a071a031a9b7b3a7a3b4a1b465a4b17454b370b3a073b0439041a5b7b3a7b1a7a3b476a46194ba7491747543)) = box13231_5_gram14_run0 := by decide +kernel

private def box13231_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram14_run0.bind (run row13231Orientation.signs 3 0x709690766052))).map Grid.toRows)
private def box13231_5_gram14_run32 : Option (Grid 12) := box13231_5_gram14_run32Rows.map Grid.ofRows
private theorem box13231_5_gram14_run32_eq : (box13231_5_gram14_run0.bind (run row13231Orientation.signs 3 0x709690766052)) = box13231_5_gram14_run32 := by decide +kernel

private theorem box13231_5_gram14_run : box13231_5_gram10_right.bind (run row13231Orientation.signs 35 0x70969076605276a190716170612090a665a454b3704350436052a071a031a9b7b3a7a3b4a1b465a4b17454b370b3a073b0439041a5b7b3a7b1a7a3b476a46194ba7491747543) = box13231_5_gram14_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x70969076605276a190716170612090a665a454b3704350436052a071a031a9b7b3a7a3b4a1b465a4b17454b370b3a073b0439041a5b7b3a7b1a7a3b476a46194ba7491747543 box13231_5_gram14_run0_eq (box13231_5_gram14_run32_eq)

def box13231_5_gram14 : Tree 12 := .close 35 0x70969076605276a190716170612090a665a454b3704350436052a071a031a9b7b3a7a3b4a1b465a4b17454b370b3a073b0439041a5b7b3a7b1a7a3b476a46194ba7491747543
private theorem box13231_5_gram14_checked : box13231_5_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram14_run (by decide +kernel)

def box13231_5_gram10 : Tree 12 := .split 3 0xb05454b34031 4 7 (-121024528103997) box13231_5_gram11 box13231_5_gram14
private theorem box13231_5_gram10_checked : box13231_5_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram10_run box13231_5_gram10_left_eq box13231_5_gram10_right_eq box13231_5_gram11_checked box13231_5_gram14_checked

private def box13231_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram9_right.bind (run row13231Orientation.signs 8 0x70838043514054b38473504390414031))).map Grid.toRows)
private def box13231_5_gram15_run0 : Option (Grid 12) := box13231_5_gram15_run0Rows.map Grid.ofRows
private theorem box13231_5_gram15_run0_eq : (box13231_5_gram9_right.bind (run row13231Orientation.signs 8 0x70838043514054b38473504390414031)) = box13231_5_gram15_run0 := by decide +kernel

private theorem box13231_5_gram15_run : box13231_5_gram9_right.bind (run row13231Orientation.signs 8 0x70838043514054b38473504390414031) = box13231_5_gram15_run0 :=
  box13231_5_gram15_run0_eq

private def box13231_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram15_run0 0 0 4 7 (-121024528103997) false).map Grid.toRows)
private def box13231_5_gram15_left : Option (Grid 12) := box13231_5_gram15_leftRows.map Grid.ofRows
private theorem box13231_5_gram15_left_eq : splitChild? row13231Orientation.signs box13231_5_gram15_run0 0 0 4 7 (-121024528103997) false = box13231_5_gram15_left := by decide +kernel

private def box13231_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram15_run0 0 0 4 7 (-121024528103997) true).map Grid.toRows)
private def box13231_5_gram15_right : Option (Grid 12) := box13231_5_gram15_rightRows.map Grid.ofRows
private theorem box13231_5_gram15_right_eq : splitChild? row13231Orientation.signs box13231_5_gram15_run0 0 0 4 7 (-121024528103997) true = box13231_5_gram15_right := by decide +kernel

private def box13231_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram15_left.bind (run row13231Orientation.signs 11 0xb6a476a46194a9b76497a5b4b8a4ba74937491748473))).map Grid.toRows)
private def box13231_5_gram16_run0 : Option (Grid 12) := box13231_5_gram16_run0Rows.map Grid.ofRows
private theorem box13231_5_gram16_run0_eq : (box13231_5_gram15_left.bind (run row13231Orientation.signs 11 0xb6a476a46194a9b76497a5b4b8a4ba74937491748473)) = box13231_5_gram16_run0 := by decide +kernel

private theorem box13231_5_gram16_run : box13231_5_gram15_left.bind (run row13231Orientation.signs 11 0xb6a476a46194a9b76497a5b4b8a4ba74937491748473) = box13231_5_gram16_run0 :=
  box13231_5_gram16_run0_eq

private def box13231_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram16_run0 0 0 3 4 (54049981301890) false).map Grid.toRows)
private def box13231_5_gram16_left : Option (Grid 12) := box13231_5_gram16_leftRows.map Grid.ofRows
private theorem box13231_5_gram16_left_eq : splitChild? row13231Orientation.signs box13231_5_gram16_run0 0 0 3 4 (54049981301890) false = box13231_5_gram16_left := by decide +kernel

private def box13231_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram16_run0 0 0 3 4 (54049981301890) true).map Grid.toRows)
private def box13231_5_gram16_right : Option (Grid 12) := box13231_5_gram16_rightRows.map Grid.ofRows
private theorem box13231_5_gram16_right_eq : splitChild? row13231Orientation.signs box13231_5_gram16_run0 0 0 3 4 (54049981301890) true = box13231_5_gram16_right := by decide +kernel

private def box13231_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram16_left.bind (run row13231Orientation.signs 32 0x4096907660949062605276a165a1907164706170612092a66074a5b351435043605276a1a971a2512150a1b4a374a5b365b354b37183b14381435143b14063b963a7b1a7a3b4a5849384b374b074704350434031))).map Grid.toRows)
private def box13231_5_gram17_run0 : Option (Grid 12) := box13231_5_gram17_run0Rows.map Grid.ofRows
private theorem box13231_5_gram17_run0_eq : (box13231_5_gram16_left.bind (run row13231Orientation.signs 32 0x4096907660949062605276a165a1907164706170612092a66074a5b351435043605276a1a971a2512150a1b4a374a5b365b354b37183b14381435143b14063b963a7b1a7a3b4a5849384b374b074704350434031)) = box13231_5_gram17_run0 := by decide +kernel

private def box13231_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram17_run0.bind (run row13231Orientation.signs 10 0x4096907660949062605276a165a1907164706170))).map Grid.toRows)
private def box13231_5_gram17_run32 : Option (Grid 12) := box13231_5_gram17_run32Rows.map Grid.ofRows
private theorem box13231_5_gram17_run32_eq : (box13231_5_gram17_run0.bind (run row13231Orientation.signs 10 0x4096907660949062605276a165a1907164706170)) = box13231_5_gram17_run32 := by decide +kernel

private theorem box13231_5_gram17_run : box13231_5_gram16_left.bind (run row13231Orientation.signs 42 0x4096907660949062605276a165a1907164706170612092a66074a5b351435043605276a1a971a2512150a1b4a374a5b365b354b37183b14381435143b14063b963a7b1a7a3b4a5849384b374b074704350434031) = box13231_5_gram17_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0x4096907660949062605276a165a1907164706170612092a66074a5b351435043605276a1a971a2512150a1b4a374a5b365b354b37183b14381435143b14063b963a7b1a7a3b4a5849384b374b074704350434031 box13231_5_gram17_run0_eq (box13231_5_gram17_run32_eq)

def box13231_5_gram17 : Tree 12 := .close 42 0x4096907660949062605276a165a1907164706170612092a66074a5b351435043605276a1a971a2512150a1b4a374a5b365b354b37183b14381435143b14063b963a7b1a7a3b4a5849384b374b074704350434031
private theorem box13231_5_gram17_checked : box13231_5_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram17_run (by decide +kernel)

private def box13231_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram16_right.bind (run row13231Orientation.signs 32 0xb0929062b052605292b0b290654092a690a6a084508454b3a2b3b253b0436052a971a8713240b38742a6a1b4609465b37183b143814390434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937484735143b043804350434031))).map Grid.toRows)
private def box13231_5_gram18_run0 : Option (Grid 12) := box13231_5_gram18_run0Rows.map Grid.ofRows
private theorem box13231_5_gram18_run0_eq : (box13231_5_gram16_right.bind (run row13231Orientation.signs 32 0xb0929062b052605292b0b290654092a690a6a084508454b3a2b3b253b0436052a971a8713240b38742a6a1b4609465b37183b143814390434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937484735143b043804350434031)) = box13231_5_gram18_run0 := by decide +kernel

private def box13231_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram18_run0.bind (run row13231Orientation.signs 16 0xb0929062b052605292b0b290654092a690a6a084508454b3a2b3b253b0436052))).map Grid.toRows)
private def box13231_5_gram18_run32 : Option (Grid 12) := box13231_5_gram18_run32Rows.map Grid.ofRows
private theorem box13231_5_gram18_run32_eq : (box13231_5_gram18_run0.bind (run row13231Orientation.signs 16 0xb0929062b052605292b0b290654092a690a6a084508454b3a2b3b253b0436052)) = box13231_5_gram18_run32 := by decide +kernel

private theorem box13231_5_gram18_run : box13231_5_gram16_right.bind (run row13231Orientation.signs 48 0xb0929062b052605292b0b290654092a690a6a084508454b3a2b3b253b0436052a971a8713240b38742a6a1b4609465b37183b143814390434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937484735143b043804350434031) = box13231_5_gram18_run32 :=
  run_from_eq row13231Orientation.signs 32 16 0xb0929062b052605292b0b290654092a690a6a084508454b3a2b3b253b0436052a971a8713240b38742a6a1b4609465b37183b143814390434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937484735143b043804350434031 box13231_5_gram18_run0_eq (box13231_5_gram18_run32_eq)

def box13231_5_gram18 : Tree 12 := .close 48 0xb0929062b052605292b0b290654092a690a6a084508454b3a2b3b253b0436052a971a8713240b38742a6a1b4609465b37183b143814390434251b2502150b840b140a23063b963a7b1a7a3b4a0b4a3849384937484735143b043804350434031
private theorem box13231_5_gram18_checked : box13231_5_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram18_run (by decide +kernel)

def box13231_5_gram16 : Tree 12 := .split 11 0xb6a476a46194a9b76497a5b4b8a4ba74937491748473 3 4 (54049981301890) box13231_5_gram17 box13231_5_gram18
private theorem box13231_5_gram16_checked : box13231_5_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram16_run box13231_5_gram16_left_eq box13231_5_gram16_right_eq box13231_5_gram17_checked box13231_5_gram18_checked

private def box13231_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram15_right.bind (run row13231Orientation.signs 31 0x54b3514350436052a5b7b3a7a3b4a1b454b37543b1435043b3a7b1a7a3b4a1b454b3a9b7b3a7b9a4a974a374b174a9b7b1a7a3b4b6a476a46194ba749174))).map Grid.toRows)
private def box13231_5_gram19_run0 : Option (Grid 12) := box13231_5_gram19_run0Rows.map Grid.ofRows
private theorem box13231_5_gram19_run0_eq : (box13231_5_gram15_right.bind (run row13231Orientation.signs 31 0x54b3514350436052a5b7b3a7a3b4a1b454b37543b1435043b3a7b1a7a3b4a1b454b3a9b7b3a7b9a4a974a374b174a9b7b1a7a3b4b6a476a46194ba749174)) = box13231_5_gram19_run0 := by decide +kernel

private theorem box13231_5_gram19_run : box13231_5_gram15_right.bind (run row13231Orientation.signs 31 0x54b3514350436052a5b7b3a7a3b4a1b454b37543b1435043b3a7b1a7a3b4a1b454b3a9b7b3a7b9a4a974a374b174a9b7b1a7a3b4b6a476a46194ba749174) = box13231_5_gram19_run0 :=
  box13231_5_gram19_run0_eq

private def box13231_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram19_run0 0 0 3 4 (54049981301890) false).map Grid.toRows)
private def box13231_5_gram19_left : Option (Grid 12) := box13231_5_gram19_leftRows.map Grid.ofRows
private theorem box13231_5_gram19_left_eq : splitChild? row13231Orientation.signs box13231_5_gram19_run0 0 0 3 4 (54049981301890) false = box13231_5_gram19_left := by decide +kernel

private def box13231_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram19_run0 0 0 3 4 (54049981301890) true).map Grid.toRows)
private def box13231_5_gram19_right : Option (Grid 12) := box13231_5_gram19_rightRows.map Grid.ofRows
private theorem box13231_5_gram19_right_eq : splitChild? row13231Orientation.signs box13231_5_gram19_run0 0 0 3 4 (54049981301890) true = box13231_5_gram19_right := by decide +kernel

private def box13231_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram19_left.bind (run row13231Orientation.signs 25 0x9062605292b0b25060b992a690a6a0b465a4a58490849074607454b38473b043804370435043605276a1a251403121506120))).map Grid.toRows)
private def box13231_5_gram20_run0 : Option (Grid 12) := box13231_5_gram20_run0Rows.map Grid.ofRows
private theorem box13231_5_gram20_run0_eq : (box13231_5_gram19_left.bind (run row13231Orientation.signs 25 0x9062605292b0b25060b992a690a6a0b465a4a58490849074607454b38473b043804370435043605276a1a251403121506120)) = box13231_5_gram20_run0 := by decide +kernel

private theorem box13231_5_gram20_run : box13231_5_gram19_left.bind (run row13231Orientation.signs 25 0x9062605292b0b25060b992a690a6a0b465a4a58490849074607454b38473b043804370435043605276a1a251403121506120) = box13231_5_gram20_run0 :=
  box13231_5_gram20_run0_eq

def box13231_5_gram20 : Tree 12 := .close 25 0x9062605292b0b25060b992a690a6a0b465a4a58490849074607454b38473b043804370435043605276a1a251403121506120
private theorem box13231_5_gram20_checked : box13231_5_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram20_run (by decide +kernel)

private def box13231_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram19_right.bind (run row13231Orientation.signs 29 0x20b9b2a992a690a6a29660949084a2b3b2538043605292b032b08490b25090a6a3b4a0b4907460748473b043804370435043605276a140316120))).map Grid.toRows)
private def box13231_5_gram21_run0 : Option (Grid 12) := box13231_5_gram21_run0Rows.map Grid.ofRows
private theorem box13231_5_gram21_run0_eq : (box13231_5_gram19_right.bind (run row13231Orientation.signs 29 0x20b9b2a992a690a6a29660949084a2b3b2538043605292b032b08490b25090a6a3b4a0b4907460748473b043804370435043605276a140316120)) = box13231_5_gram21_run0 := by decide +kernel

private theorem box13231_5_gram21_run : box13231_5_gram19_right.bind (run row13231Orientation.signs 29 0x20b9b2a992a690a6a29660949084a2b3b2538043605292b032b08490b25090a6a3b4a0b4907460748473b043804370435043605276a140316120) = box13231_5_gram21_run0 :=
  box13231_5_gram21_run0_eq

def box13231_5_gram21 : Tree 12 := .close 29 0x20b9b2a992a690a6a29660949084a2b3b2538043605292b032b08490b25090a6a3b4a0b4907460748473b043804370435043605276a140316120
private theorem box13231_5_gram21_checked : box13231_5_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram21_run (by decide +kernel)

def box13231_5_gram19 : Tree 12 := .split 31 0x54b3514350436052a5b7b3a7a3b4a1b454b37543b1435043b3a7b1a7a3b4a1b454b3a9b7b3a7b9a4a974a374b174a9b7b1a7a3b4b6a476a46194ba749174 3 4 (54049981301890) box13231_5_gram20 box13231_5_gram21
private theorem box13231_5_gram19_checked : box13231_5_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram19_run box13231_5_gram19_left_eq box13231_5_gram19_right_eq box13231_5_gram20_checked box13231_5_gram21_checked

def box13231_5_gram15 : Tree 12 := .split 8 0x70838043514054b38473504390414031 4 7 (-121024528103997) box13231_5_gram16 box13231_5_gram19
private theorem box13231_5_gram15_checked : box13231_5_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram15_run box13231_5_gram15_left_eq box13231_5_gram15_right_eq box13231_5_gram16_checked box13231_5_gram19_checked

def box13231_5_gram9 : Tree 12 := .split 0 0x0 3 4 (42361172280489) box13231_5_gram10 box13231_5_gram15
private theorem box13231_5_gram9_checked : box13231_5_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram9_run box13231_5_gram9_left_eq box13231_5_gram9_right_eq box13231_5_gram10_checked box13231_5_gram15_checked

def box13231_5_gram3 : Tree 12 := .split 4 0xb053504354b34031 4 7 (-138512305581273) box13231_5_gram4 box13231_5_gram9
private theorem box13231_5_gram3_checked : box13231_5_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram3_run box13231_5_gram3_left_eq box13231_5_gram3_right_eq box13231_5_gram4_checked box13231_5_gram9_checked

private def box13231_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram2_right.bind (run row13231Orientation.signs 2 0x54b77483))).map Grid.toRows)
private def box13231_5_gram22_run0 : Option (Grid 12) := box13231_5_gram22_run0Rows.map Grid.ofRows
private theorem box13231_5_gram22_run0_eq : (box13231_5_gram2_right.bind (run row13231Orientation.signs 2 0x54b77483)) = box13231_5_gram22_run0 := by decide +kernel

private theorem box13231_5_gram22_run : box13231_5_gram2_right.bind (run row13231Orientation.signs 2 0x54b77483) = box13231_5_gram22_run0 :=
  box13231_5_gram22_run0_eq

private def box13231_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram22_run0 0 0 3 4 (89116408366095) false).map Grid.toRows)
private def box13231_5_gram22_left : Option (Grid 12) := box13231_5_gram22_leftRows.map Grid.ofRows
private theorem box13231_5_gram22_left_eq : splitChild? row13231Orientation.signs box13231_5_gram22_run0 0 0 3 4 (89116408366095) false = box13231_5_gram22_left := by decide +kernel

private def box13231_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram22_run0 0 0 3 4 (89116408366095) true).map Grid.toRows)
private def box13231_5_gram22_right : Option (Grid 12) := box13231_5_gram22_rightRows.map Grid.ofRows
private theorem box13231_5_gram22_right_eq : splitChild? row13231Orientation.signs box13231_5_gram22_run0 0 0 3 4 (89116408366095) true = box13231_5_gram22_right := by decide +kernel

private def box13231_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram22_left.bind (run row13231Orientation.signs 12 0xb840b0437083b05380435043421054b37483847390414031))).map Grid.toRows)
private def box13231_5_gram23_run0 : Option (Grid 12) := box13231_5_gram23_run0Rows.map Grid.ofRows
private theorem box13231_5_gram23_run0_eq : (box13231_5_gram22_left.bind (run row13231Orientation.signs 12 0xb840b0437083b05380435043421054b37483847390414031)) = box13231_5_gram23_run0 := by decide +kernel

private theorem box13231_5_gram23_run : box13231_5_gram22_left.bind (run row13231Orientation.signs 12 0xb840b0437083b05380435043421054b37483847390414031) = box13231_5_gram23_run0 :=
  box13231_5_gram23_run0_eq

private def box13231_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram23_run0 0 0 4 7 (-122859257110136) false).map Grid.toRows)
private def box13231_5_gram23_left : Option (Grid 12) := box13231_5_gram23_leftRows.map Grid.ofRows
private theorem box13231_5_gram23_left_eq : splitChild? row13231Orientation.signs box13231_5_gram23_run0 0 0 4 7 (-122859257110136) false = box13231_5_gram23_left := by decide +kernel

private def box13231_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram23_run0 0 0 4 7 (-122859257110136) true).map Grid.toRows)
private def box13231_5_gram23_right : Option (Grid 12) := box13231_5_gram23_rightRows.map Grid.ofRows
private theorem box13231_5_gram23_right_eq : splitChild? row13231Orientation.signs box13231_5_gram23_run0 0 0 4 7 (-122859257110136) true = box13231_5_gram23_right := by decide +kernel

private def box13231_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram23_left.bind (run row13231Orientation.signs 32 0x4096609490626052648092a665b36052a971a23063a7a1b4a0b4508465b354b3b143b04363b9a3b7b3a763a7b387b187a3b4b6a4814390438043b840a3b7b1a76497b8a4ba74937491748473))).map Grid.toRows)
private def box13231_5_gram24_run0 : Option (Grid 12) := box13231_5_gram24_run0Rows.map Grid.ofRows
private theorem box13231_5_gram24_run0_eq : (box13231_5_gram23_left.bind (run row13231Orientation.signs 32 0x4096609490626052648092a665b36052a971a23063a7a1b4a0b4508465b354b3b143b04363b9a3b7b3a763a7b387b187a3b4b6a4814390438043b840a3b7b1a76497b8a4ba74937491748473)) = box13231_5_gram24_run0 := by decide +kernel

private def box13231_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram24_run0.bind (run row13231Orientation.signs 6 0x4096609490626052648092a6))).map Grid.toRows)
private def box13231_5_gram24_run32 : Option (Grid 12) := box13231_5_gram24_run32Rows.map Grid.ofRows
private theorem box13231_5_gram24_run32_eq : (box13231_5_gram24_run0.bind (run row13231Orientation.signs 6 0x4096609490626052648092a6)) = box13231_5_gram24_run32 := by decide +kernel

private theorem box13231_5_gram24_run : box13231_5_gram23_left.bind (run row13231Orientation.signs 38 0x4096609490626052648092a665b36052a971a23063a7a1b4a0b4508465b354b3b143b04363b9a3b7b3a763a7b387b187a3b4b6a4814390438043b840a3b7b1a76497b8a4ba74937491748473) = box13231_5_gram24_run32 :=
  run_from_eq row13231Orientation.signs 32 6 0x4096609490626052648092a665b36052a971a23063a7a1b4a0b4508465b354b3b143b04363b9a3b7b3a763a7b387b187a3b4b6a4814390438043b840a3b7b1a76497b8a4ba74937491748473 box13231_5_gram24_run0_eq (box13231_5_gram24_run32_eq)

def box13231_5_gram24 : Tree 12 := .close 38 0x4096609490626052648092a665b36052a971a23063a7a1b4a0b4508465b354b3b143b04363b9a3b7b3a763a7b387b187a3b4b6a4814390438043b840a3b7b1a76497b8a4ba74937491748473
private theorem box13231_5_gram24_checked : box13231_5_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram24_run (by decide +kernel)

private def box13231_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram23_right.bind (run row13231Orientation.signs 22 0x425332404253324042533240425332404253421021303240429692a6b9a4a974a230a9b7a3b4a0b4ba749174))).map Grid.toRows)
private def box13231_5_gram25_run0 : Option (Grid 12) := box13231_5_gram25_run0Rows.map Grid.ofRows
private theorem box13231_5_gram25_run0_eq : (box13231_5_gram23_right.bind (run row13231Orientation.signs 22 0x425332404253324042533240425332404253421021303240429692a6b9a4a974a230a9b7a3b4a0b4ba749174)) = box13231_5_gram25_run0 := by decide +kernel

private theorem box13231_5_gram25_run : box13231_5_gram23_right.bind (run row13231Orientation.signs 22 0x425332404253324042533240425332404253421021303240429692a6b9a4a974a230a9b7a3b4a0b4ba749174) = box13231_5_gram25_run0 :=
  box13231_5_gram25_run0_eq

private def box13231_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram25_run0 0 0 3 4 (77427599344693) false).map Grid.toRows)
private def box13231_5_gram25_left : Option (Grid 12) := box13231_5_gram25_leftRows.map Grid.ofRows
private theorem box13231_5_gram25_left_eq : splitChild? row13231Orientation.signs box13231_5_gram25_run0 0 0 3 4 (77427599344693) false = box13231_5_gram25_left := by decide +kernel

private def box13231_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram25_run0 0 0 3 4 (77427599344693) true).map Grid.toRows)
private def box13231_5_gram25_right : Option (Grid 12) := box13231_5_gram25_rightRows.map Grid.ofRows
private theorem box13231_5_gram25_right_eq : splitChild? row13231Orientation.signs box13231_5_gram25_run0 0 0 3 4 (77427599344693) true = box13231_5_gram25_right := by decide +kernel

private def box13231_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram25_left.bind (run row13231Orientation.signs 27 0x972172404230213072b932b9b38792a642a6a296a2b392b3b253b84032407230b285a3b4b07484734253b04380437043403182403240))).map Grid.toRows)
private def box13231_5_gram26_run0 : Option (Grid 12) := box13231_5_gram26_run0Rows.map Grid.ofRows
private theorem box13231_5_gram26_run0_eq : (box13231_5_gram25_left.bind (run row13231Orientation.signs 27 0x972172404230213072b932b9b38792a642a6a296a2b392b3b253b84032407230b285a3b4b07484734253b04380437043403182403240)) = box13231_5_gram26_run0 := by decide +kernel

private theorem box13231_5_gram26_run : box13231_5_gram25_left.bind (run row13231Orientation.signs 27 0x972172404230213072b932b9b38792a642a6a296a2b392b3b253b84032407230b285a3b4b07484734253b04380437043403182403240) = box13231_5_gram26_run0 :=
  box13231_5_gram26_run0_eq

def box13231_5_gram26 : Tree 12 := .close 27 0x972172404230213072b932b9b38792a642a6a296a2b392b3b253b84032407230b285a3b4b07484734253b04380437043403182403240
private theorem box13231_5_gram26_checked : box13231_5_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram26_run (by decide +kernel)

private def box13231_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram25_right.bind (run row13231Orientation.signs 15 0x432032b992a642a6a296a2b392b3b2533240b28542314031824032402130))).map Grid.toRows)
private def box13231_5_gram27_run0 : Option (Grid 12) := box13231_5_gram27_run0Rows.map Grid.ofRows
private theorem box13231_5_gram27_run0_eq : (box13231_5_gram25_right.bind (run row13231Orientation.signs 15 0x432032b992a642a6a296a2b392b3b2533240b28542314031824032402130)) = box13231_5_gram27_run0 := by decide +kernel

private theorem box13231_5_gram27_run : box13231_5_gram25_right.bind (run row13231Orientation.signs 15 0x432032b992a642a6a296a2b392b3b2533240b28542314031824032402130) = box13231_5_gram27_run0 :=
  box13231_5_gram27_run0_eq

def box13231_5_gram27 : Tree 12 := .close 15 0x432032b992a642a6a296a2b392b3b2533240b28542314031824032402130
private theorem box13231_5_gram27_checked : box13231_5_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram27_run (by decide +kernel)

def box13231_5_gram25 : Tree 12 := .split 22 0x425332404253324042533240425332404253421021303240429692a6b9a4a974a230a9b7a3b4a0b4ba749174 3 4 (77427599344693) box13231_5_gram26 box13231_5_gram27
private theorem box13231_5_gram25_checked : box13231_5_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram25_run box13231_5_gram25_left_eq box13231_5_gram25_right_eq box13231_5_gram26_checked box13231_5_gram27_checked

def box13231_5_gram23 : Tree 12 := .split 12 0xb840b0437083b05380435043421054b37483847390414031 4 7 (-122859257110136) box13231_5_gram24 box13231_5_gram25
private theorem box13231_5_gram23_checked : box13231_5_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram23_run box13231_5_gram23_left_eq box13231_5_gram23_right_eq box13231_5_gram24_checked box13231_5_gram25_checked

private def box13231_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram22_right.bind (run row13231Orientation.signs 32 0x312021a83298a8b782b5a1b4b1438143b290b840824092a642a6b043904380434031b140a23043104210a9b7a3b4a0b4ba74b0749074748370838473b04380437043904140314310b0a7a084ba749374748384737043a0414031))).map Grid.toRows)
private def box13231_5_gram28_run0 : Option (Grid 12) := box13231_5_gram28_run0Rows.map Grid.ofRows
private theorem box13231_5_gram28_run0_eq : (box13231_5_gram22_right.bind (run row13231Orientation.signs 32 0x312021a83298a8b782b5a1b4b1438143b290b840824092a642a6b043904380434031b140a23043104210a9b7a3b4a0b4ba74b0749074748370838473b04380437043904140314310b0a7a084ba749374748384737043a0414031)) = box13231_5_gram28_run0 := by decide +kernel

private def box13231_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram28_run0.bind (run row13231Orientation.signs 13 0x312021a83298a8b782b5a1b4b1438143b290b840824092a642a6))).map Grid.toRows)
private def box13231_5_gram28_run32 : Option (Grid 12) := box13231_5_gram28_run32Rows.map Grid.ofRows
private theorem box13231_5_gram28_run32_eq : (box13231_5_gram28_run0.bind (run row13231Orientation.signs 13 0x312021a83298a8b782b5a1b4b1438143b290b840824092a642a6)) = box13231_5_gram28_run32 := by decide +kernel

private theorem box13231_5_gram28_run : box13231_5_gram22_right.bind (run row13231Orientation.signs 45 0x312021a83298a8b782b5a1b4b1438143b290b840824092a642a6b043904380434031b140a23043104210a9b7a3b4a0b4ba74b0749074748370838473b04380437043904140314310b0a7a084ba749374748384737043a0414031) = box13231_5_gram28_run32 :=
  run_from_eq row13231Orientation.signs 32 13 0x312021a83298a8b782b5a1b4b1438143b290b840824092a642a6b043904380434031b140a23043104210a9b7a3b4a0b4ba74b0749074748370838473b04380437043904140314310b0a7a084ba749374748384737043a0414031 box13231_5_gram28_run0_eq (box13231_5_gram28_run32_eq)

def box13231_5_gram28 : Tree 12 := .close 45 0x312021a83298a8b782b5a1b4b1438143b290b840824092a642a6b043904380434031b140a23043104210a9b7a3b4a0b4ba74b0749074748370838473b04380437043904140314310b0a7a084ba749374748384737043a0414031
private theorem box13231_5_gram28_checked : box13231_5_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram28_run (by decide +kernel)

def box13231_5_gram22 : Tree 12 := .split 2 0x54b77483 3 4 (89116408366095) box13231_5_gram23 box13231_5_gram28
private theorem box13231_5_gram22_checked : box13231_5_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram22_run box13231_5_gram22_left_eq box13231_5_gram22_right_eq box13231_5_gram23_checked box13231_5_gram28_checked

def box13231_5_gram2 : Tree 12 := .split 2 0x64977584 3 4 (65738790323292) box13231_5_gram3 box13231_5_gram22
theorem box13231_5_gram2_checked : box13231_5_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram2_run box13231_5_gram2_left_eq box13231_5_gram2_right_eq box13231_5_gram3_checked box13231_5_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
