module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box02.Bounds

/-! # Gram checks for row 13231 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram1_left.bind (run row13231Orientation.signs 2 0x64977584))).map Grid.toRows)
private def box13231_2_gram2_run0 : Option (Grid 12) := box13231_2_gram2_run0Rows.map Grid.ofRows
private theorem box13231_2_gram2_run0_eq : (box13231_2_gram1_left.bind (run row13231Orientation.signs 2 0x64977584)) = box13231_2_gram2_run0 := by decide +kernel

private theorem box13231_2_gram2_run : box13231_2_gram1_left.bind (run row13231Orientation.signs 2 0x64977584) = box13231_2_gram2_run0 :=
  box13231_2_gram2_run0_eq

private def box13231_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram2_run0 0 0 3 4 (63039195157742) false).map Grid.toRows)
private def box13231_2_gram2_left : Option (Grid 12) := box13231_2_gram2_leftRows.map Grid.ofRows
private theorem box13231_2_gram2_left_eq : splitChild? row13231Orientation.signs box13231_2_gram2_run0 0 0 3 4 (63039195157742) false = box13231_2_gram2_left := by decide +kernel

private def box13231_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram2_run0 0 0 3 4 (63039195157742) true).map Grid.toRows)
private def box13231_2_gram2_right : Option (Grid 12) := box13231_2_gram2_rightRows.map Grid.ofRows
private theorem box13231_2_gram2_right_eq : splitChild? row13231Orientation.signs box13231_2_gram2_run0 0 0 3 4 (63039195157742) true = box13231_2_gram2_right := by decide +kernel

private def box13231_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031))).map Grid.toRows)
private def box13231_2_gram3_run0 : Option (Grid 12) := box13231_2_gram3_run0Rows.map Grid.ofRows
private theorem box13231_2_gram3_run0_eq : (box13231_2_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031)) = box13231_2_gram3_run0 := by decide +kernel

private theorem box13231_2_gram3_run : box13231_2_gram2_left.bind (run row13231Orientation.signs 4 0xb054504354b34031) = box13231_2_gram3_run0 :=
  box13231_2_gram3_run0_eq

private def box13231_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram3_run0 0 0 4 7 (-140793578988716) false).map Grid.toRows)
private def box13231_2_gram3_left : Option (Grid 12) := box13231_2_gram3_leftRows.map Grid.ofRows
private theorem box13231_2_gram3_left_eq : splitChild? row13231Orientation.signs box13231_2_gram3_run0 0 0 4 7 (-140793578988716) false = box13231_2_gram3_left := by decide +kernel

private def box13231_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram3_run0 0 0 4 7 (-140793578988716) true).map Grid.toRows)
private def box13231_2_gram3_right : Option (Grid 12) := box13231_2_gram3_rightRows.map Grid.ofRows
private theorem box13231_2_gram3_right_eq : splitChild? row13231Orientation.signs box13231_2_gram3_run0 0 0 4 7 (-140793578988716) true = box13231_2_gram3_right := by decide +kernel

private def box13231_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram3_left.bind (run row13231Orientation.signs 3 0x649793748174))).map Grid.toRows)
private def box13231_2_gram4_run0 : Option (Grid 12) := box13231_2_gram4_run0Rows.map Grid.ofRows
private theorem box13231_2_gram4_run0_eq : (box13231_2_gram3_left.bind (run row13231Orientation.signs 3 0x649793748174)) = box13231_2_gram4_run0 := by decide +kernel

private theorem box13231_2_gram4_run : box13231_2_gram3_left.bind (run row13231Orientation.signs 3 0x649793748174) = box13231_2_gram4_run0 :=
  box13231_2_gram4_run0_eq

private def box13231_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram4_run0 0 0 3 4 (39396362540814) false).map Grid.toRows)
private def box13231_2_gram4_left : Option (Grid 12) := box13231_2_gram4_leftRows.map Grid.ofRows
private theorem box13231_2_gram4_left_eq : splitChild? row13231Orientation.signs box13231_2_gram4_run0 0 0 3 4 (39396362540814) false = box13231_2_gram4_left := by decide +kernel

private def box13231_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram4_run0 0 0 3 4 (39396362540814) true).map Grid.toRows)
private def box13231_2_gram4_right : Option (Grid 12) := box13231_2_gram4_rightRows.map Grid.ofRows
private theorem box13231_2_gram4_right_eq : splitChild? row13231Orientation.signs box13231_2_gram4_run0 0 0 3 4 (39396362540814) true = box13231_2_gram4_right := by decide +kernel

private def box13231_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram4_left.bind (run row13231Orientation.signs 14 0x514350435120538454b3b84380435043a584538454b3748384734031))).map Grid.toRows)
private def box13231_2_gram5_run0 : Option (Grid 12) := box13231_2_gram5_run0Rows.map Grid.ofRows
private theorem box13231_2_gram5_run0_eq : (box13231_2_gram4_left.bind (run row13231Orientation.signs 14 0x514350435120538454b3b84380435043a584538454b3748384734031)) = box13231_2_gram5_run0 := by decide +kernel

private theorem box13231_2_gram5_run : box13231_2_gram4_left.bind (run row13231Orientation.signs 14 0x514350435120538454b3b84380435043a584538454b3748384734031) = box13231_2_gram5_run0 :=
  box13231_2_gram5_run0_eq

private def box13231_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram5_run0 0 0 4 7 (-155533375731781) false).map Grid.toRows)
private def box13231_2_gram5_left : Option (Grid 12) := box13231_2_gram5_leftRows.map Grid.ofRows
private theorem box13231_2_gram5_left_eq : splitChild? row13231Orientation.signs box13231_2_gram5_run0 0 0 4 7 (-155533375731781) false = box13231_2_gram5_left := by decide +kernel

private def box13231_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram5_run0 0 0 4 7 (-155533375731781) true).map Grid.toRows)
private def box13231_2_gram5_right : Option (Grid 12) := box13231_2_gram5_rightRows.map Grid.ofRows
private theorem box13231_2_gram5_right_eq : splitChild? row13231Orientation.signs box13231_2_gram5_run0 0 0 4 7 (-155533375731781) true = box13231_2_gram5_right := by decide +kernel

private def box13231_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram5_left.bind (run row13231Orientation.signs 18 0x907670848043605276a165a190316197a5b476a471946194a5849384ba74937491748473))).map Grid.toRows)
private def box13231_2_gram6_run0 : Option (Grid 12) := box13231_2_gram6_run0Rows.map Grid.ofRows
private theorem box13231_2_gram6_run0_eq : (box13231_2_gram5_left.bind (run row13231Orientation.signs 18 0x907670848043605276a165a190316197a5b476a471946194a5849384ba74937491748473)) = box13231_2_gram6_run0 := by decide +kernel

private theorem box13231_2_gram6_run : box13231_2_gram5_left.bind (run row13231Orientation.signs 18 0x907670848043605276a165a190316197a5b476a471946194a5849384ba74937491748473) = box13231_2_gram6_run0 :=
  box13231_2_gram6_run0_eq

def box13231_2_gram6 : Tree 12 := .close 18 0x907670848043605276a165a190316197a5b476a471946194a5849384ba74937491748473
private theorem box13231_2_gram6_checked : box13231_2_gram6.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram6_run (by decide +kernel)

private def box13231_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram5_right.bind (run row13231Orientation.signs 32 0x4053506265a1607170616170716051206197605276a16170613065a45384605265a1a5b465b354b363b963a76197b387a3b4b8a4b6a476a461947084ba749174))).map Grid.toRows)
private def box13231_2_gram7_run0 : Option (Grid 12) := box13231_2_gram7_run0Rows.map Grid.ofRows
private theorem box13231_2_gram7_run0_eq : (box13231_2_gram5_right.bind (run row13231Orientation.signs 32 0x4053506265a1607170616170716051206197605276a16170613065a45384605265a1a5b465b354b363b963a76197b387a3b4b8a4b6a476a461947084ba749174)) = box13231_2_gram7_run0 := by decide +kernel

private theorem box13231_2_gram7_run : box13231_2_gram5_right.bind (run row13231Orientation.signs 32 0x4053506265a1607170616170716051206197605276a16170613065a45384605265a1a5b465b354b363b963a76197b387a3b4b8a4b6a476a461947084ba749174) = box13231_2_gram7_run0 :=
  box13231_2_gram7_run0_eq

def box13231_2_gram7 : Tree 12 := .close 32 0x4053506265a1607170616170716051206197605276a16170613065a45384605265a1a5b465b354b363b963a76197b387a3b4b8a4b6a476a461947084ba749174
private theorem box13231_2_gram7_checked : box13231_2_gram7.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram7_run (by decide +kernel)

def box13231_2_gram5 : Tree 12 := .split 14 0x514350435120538454b3b84380435043a584538454b3748384734031 4 7 (-155533375731781) box13231_2_gram6 box13231_2_gram7
private theorem box13231_2_gram5_checked : box13231_2_gram5.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram5_run box13231_2_gram5_left_eq box13231_2_gram5_right_eq box13231_2_gram6_checked box13231_2_gram7_checked

private def box13231_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram4_right.bind (run row13231Orientation.signs 26 0x76106197605276a16071a184708465b37183814380437043504363b963a7b6a476a46194a3845384ba7493749174748384734031))).map Grid.toRows)
private def box13231_2_gram8_run0 : Option (Grid 12) := box13231_2_gram8_run0Rows.map Grid.ofRows
private theorem box13231_2_gram8_run0_eq : (box13231_2_gram4_right.bind (run row13231Orientation.signs 26 0x76106197605276a16071a184708465b37183814380437043504363b963a7b6a476a46194a3845384ba7493749174748384734031)) = box13231_2_gram8_run0 := by decide +kernel

private theorem box13231_2_gram8_run : box13231_2_gram4_right.bind (run row13231Orientation.signs 26 0x76106197605276a16071a184708465b37183814380437043504363b963a7b6a476a46194a3845384ba7493749174748384734031) = box13231_2_gram8_run0 :=
  box13231_2_gram8_run0_eq

def box13231_2_gram8 : Tree 12 := .close 26 0x76106197605276a16071a184708465b37183814380437043504363b963a7b6a476a46194a3845384ba7493749174748384734031
private theorem box13231_2_gram8_checked : box13231_2_gram8.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram8_run (by decide +kernel)

def box13231_2_gram4 : Tree 12 := .split 3 0x649793748174 3 4 (39396362540814) box13231_2_gram5 box13231_2_gram8
private theorem box13231_2_gram4_checked : box13231_2_gram4.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram4_run box13231_2_gram4_left_eq box13231_2_gram4_right_eq box13231_2_gram5_checked box13231_2_gram8_checked

private theorem box13231_2_gram9_run : box13231_2_gram3_right.bind (run row13231Orientation.signs 0 0x0) = box13231_2_gram3_right :=
  run_from_zero row13231Orientation.signs 0 box13231_2_gram3_right

private def box13231_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram3_right 0 0 3 4 (39396362540814) false).map Grid.toRows)
private def box13231_2_gram9_left : Option (Grid 12) := box13231_2_gram9_leftRows.map Grid.ofRows
private theorem box13231_2_gram9_left_eq : splitChild? row13231Orientation.signs box13231_2_gram3_right 0 0 3 4 (39396362540814) false = box13231_2_gram9_left := by decide +kernel

private def box13231_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram3_right 0 0 3 4 (39396362540814) true).map Grid.toRows)
private def box13231_2_gram9_right : Option (Grid 12) := box13231_2_gram9_rightRows.map Grid.ofRows
private theorem box13231_2_gram9_right_eq : splitChild? row13231Orientation.signs box13231_2_gram3_right 0 0 3 4 (39396362540814) true = box13231_2_gram9_right := by decide +kernel

private def box13231_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram9_left.bind (run row13231Orientation.signs 3 0xb05450434031))).map Grid.toRows)
private def box13231_2_gram10_run0 : Option (Grid 12) := box13231_2_gram10_run0Rows.map Grid.ofRows
private theorem box13231_2_gram10_run0_eq : (box13231_2_gram9_left.bind (run row13231Orientation.signs 3 0xb05450434031)) = box13231_2_gram10_run0 := by decide +kernel

private theorem box13231_2_gram10_run : box13231_2_gram9_left.bind (run row13231Orientation.signs 3 0xb05450434031) = box13231_2_gram10_run0 :=
  box13231_2_gram10_run0_eq

private def box13231_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram10_run0 0 0 4 7 (-122393655385007) false).map Grid.toRows)
private def box13231_2_gram10_left : Option (Grid 12) := box13231_2_gram10_leftRows.map Grid.ofRows
private theorem box13231_2_gram10_left_eq : splitChild? row13231Orientation.signs box13231_2_gram10_run0 0 0 4 7 (-122393655385007) false = box13231_2_gram10_left := by decide +kernel

private def box13231_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram10_run0 0 0 4 7 (-122393655385007) true).map Grid.toRows)
private def box13231_2_gram10_right : Option (Grid 12) := box13231_2_gram10_rightRows.map Grid.ofRows
private theorem box13231_2_gram10_right_eq : splitChild? row13231Orientation.signs box13231_2_gram10_run0 0 0 4 7 (-122393655385007) true = box13231_2_gram10_right := by decide +kernel

private def box13231_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram10_left.bind (run row13231Orientation.signs 18 0xa5b770b37543b043b3a775b4a3b454b3b3a7a3b4b6a476a4b3a76497a3b46194ba749174))).map Grid.toRows)
private def box13231_2_gram11_run0 : Option (Grid 12) := box13231_2_gram11_run0Rows.map Grid.ofRows
private theorem box13231_2_gram11_run0_eq : (box13231_2_gram10_left.bind (run row13231Orientation.signs 18 0xa5b770b37543b043b3a775b4a3b454b3b3a7a3b4b6a476a4b3a76497a3b46194ba749174)) = box13231_2_gram11_run0 := by decide +kernel

private theorem box13231_2_gram11_run : box13231_2_gram10_left.bind (run row13231Orientation.signs 18 0xa5b770b37543b043b3a775b4a3b454b3b3a7a3b4b6a476a4b3a76497a3b46194ba749174) = box13231_2_gram11_run0 :=
  box13231_2_gram11_run0_eq

private def box13231_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram11_run0 0 0 3 4 (27574946232350) false).map Grid.toRows)
private def box13231_2_gram11_left : Option (Grid 12) := box13231_2_gram11_leftRows.map Grid.ofRows
private theorem box13231_2_gram11_left_eq : splitChild? row13231Orientation.signs box13231_2_gram11_run0 0 0 3 4 (27574946232350) false = box13231_2_gram11_left := by decide +kernel

private def box13231_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram11_run0 0 0 3 4 (27574946232350) true).map Grid.toRows)
private def box13231_2_gram11_right : Option (Grid 12) := box13231_2_gram11_rightRows.map Grid.ofRows
private theorem box13231_2_gram11_right_eq : splitChild? row13231Orientation.signs box13231_2_gram11_run0 0 0 3 4 (27574946232350) true = box13231_2_gram11_right := by decide +kernel

private def box13231_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram11_left.bind (run row13231Orientation.signs 21 0x976076406430632063a790a6a3b4a9b36052a07165a49384a57454b38473a07375437043504390414031))).map Grid.toRows)
private def box13231_2_gram12_run0 : Option (Grid 12) := box13231_2_gram12_run0Rows.map Grid.ofRows
private theorem box13231_2_gram12_run0_eq : (box13231_2_gram11_left.bind (run row13231Orientation.signs 21 0x976076406430632063a790a6a3b4a9b36052a07165a49384a57454b38473a07375437043504390414031)) = box13231_2_gram12_run0 := by decide +kernel

private theorem box13231_2_gram12_run : box13231_2_gram11_left.bind (run row13231Orientation.signs 21 0x976076406430632063a790a6a3b4a9b36052a07165a49384a57454b38473a07375437043504390414031) = box13231_2_gram12_run0 :=
  box13231_2_gram12_run0_eq

def box13231_2_gram12 : Tree 12 := .close 21 0x976076406430632063a790a6a3b4a9b36052a07165a49384a57454b38473a07375437043504390414031
private theorem box13231_2_gram12_checked : box13231_2_gram12.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram12_run (by decide +kernel)

private def box13231_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram11_right.bind (run row13231Orientation.signs 32 0x4096907660749062605276a165a190716120a5b792a675b4a1b4b17465b354b37183754381436052a971a25121b0b250b1405140b3a763a7b1a76394a584a374937484735143b0437043504390414031))).map Grid.toRows)
private def box13231_2_gram13_run0 : Option (Grid 12) := box13231_2_gram13_run0Rows.map Grid.ofRows
private theorem box13231_2_gram13_run0_eq : (box13231_2_gram11_right.bind (run row13231Orientation.signs 32 0x4096907660749062605276a165a190716120a5b792a675b4a1b4b17465b354b37183754381436052a971a25121b0b250b1405140b3a763a7b1a76394a584a374937484735143b0437043504390414031)) = box13231_2_gram13_run0 := by decide +kernel

private def box13231_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram13_run0.bind (run row13231Orientation.signs 8 0x4096907660749062605276a165a19071))).map Grid.toRows)
private def box13231_2_gram13_run32 : Option (Grid 12) := box13231_2_gram13_run32Rows.map Grid.ofRows
private theorem box13231_2_gram13_run32_eq : (box13231_2_gram13_run0.bind (run row13231Orientation.signs 8 0x4096907660749062605276a165a19071)) = box13231_2_gram13_run32 := by decide +kernel

private theorem box13231_2_gram13_run : box13231_2_gram11_right.bind (run row13231Orientation.signs 40 0x4096907660749062605276a165a190716120a5b792a675b4a1b4b17465b354b37183754381436052a971a25121b0b250b1405140b3a763a7b1a76394a584a374937484735143b0437043504390414031) = box13231_2_gram13_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x4096907660749062605276a165a190716120a5b792a675b4a1b4b17465b354b37183754381436052a971a25121b0b250b1405140b3a763a7b1a76394a584a374937484735143b0437043504390414031 box13231_2_gram13_run0_eq (box13231_2_gram13_run32_eq)

def box13231_2_gram13 : Tree 12 := .close 40 0x4096907660749062605276a165a190716120a5b792a675b4a1b4b17465b354b37183754381436052a971a25121b0b250b1405140b3a763a7b1a76394a584a374937484735143b0437043504390414031
private theorem box13231_2_gram13_checked : box13231_2_gram13.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram13_run (by decide +kernel)

def box13231_2_gram11 : Tree 12 := .split 18 0xa5b770b37543b043b3a775b4a3b454b3b3a7a3b4b6a476a4b3a76497a3b46194ba749174 3 4 (27574946232350) box13231_2_gram12 box13231_2_gram13
private theorem box13231_2_gram11_checked : box13231_2_gram11.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram11_run box13231_2_gram11_left_eq box13231_2_gram11_right_eq box13231_2_gram12_checked box13231_2_gram13_checked

private def box13231_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram10_right.bind (run row13231Orientation.signs 29 0x9076605276a190716170612090a6704350436052a031a9b7a3b4a1b4a0b465a454b370b3b0439041a5b7b3a7b1a7a3b476a46194ba7491747543))).map Grid.toRows)
private def box13231_2_gram14_run0 : Option (Grid 12) := box13231_2_gram14_run0Rows.map Grid.ofRows
private theorem box13231_2_gram14_run0_eq : (box13231_2_gram10_right.bind (run row13231Orientation.signs 29 0x9076605276a190716170612090a6704350436052a031a9b7a3b4a1b4a0b465a454b370b3b0439041a5b7b3a7b1a7a3b476a46194ba7491747543)) = box13231_2_gram14_run0 := by decide +kernel

private theorem box13231_2_gram14_run : box13231_2_gram10_right.bind (run row13231Orientation.signs 29 0x9076605276a190716170612090a6704350436052a031a9b7a3b4a1b4a0b465a454b370b3b0439041a5b7b3a7b1a7a3b476a46194ba7491747543) = box13231_2_gram14_run0 :=
  box13231_2_gram14_run0_eq

def box13231_2_gram14 : Tree 12 := .close 29 0x9076605276a190716170612090a6704350436052a031a9b7a3b4a1b4a0b465a454b370b3b0439041a5b7b3a7b1a7a3b476a46194ba7491747543
private theorem box13231_2_gram14_checked : box13231_2_gram14.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram14_run (by decide +kernel)

def box13231_2_gram10 : Tree 12 := .split 3 0xb05450434031 4 7 (-122393655385007) box13231_2_gram11 box13231_2_gram14
private theorem box13231_2_gram10_checked : box13231_2_gram10.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram10_run box13231_2_gram10_left_eq box13231_2_gram10_right_eq box13231_2_gram11_checked box13231_2_gram14_checked

private def box13231_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram9_right.bind (run row13231Orientation.signs 6 0xb140514054b3b04350434031))).map Grid.toRows)
private def box13231_2_gram15_run0 : Option (Grid 12) := box13231_2_gram15_run0Rows.map Grid.ofRows
private theorem box13231_2_gram15_run0_eq : (box13231_2_gram9_right.bind (run row13231Orientation.signs 6 0xb140514054b3b04350434031)) = box13231_2_gram15_run0 := by decide +kernel

private theorem box13231_2_gram15_run : box13231_2_gram9_right.bind (run row13231Orientation.signs 6 0xb140514054b3b04350434031) = box13231_2_gram15_run0 :=
  box13231_2_gram15_run0_eq

private def box13231_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram15_run0 0 0 4 7 (-122393655385007) false).map Grid.toRows)
private def box13231_2_gram15_left : Option (Grid 12) := box13231_2_gram15_leftRows.map Grid.ofRows
private theorem box13231_2_gram15_left_eq : splitChild? row13231Orientation.signs box13231_2_gram15_run0 0 0 4 7 (-122393655385007) false = box13231_2_gram15_left := by decide +kernel

private def box13231_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram15_run0 0 0 4 7 (-122393655385007) true).map Grid.toRows)
private def box13231_2_gram15_right : Option (Grid 12) := box13231_2_gram15_rightRows.map Grid.ofRows
private theorem box13231_2_gram15_right_eq : splitChild? row13231Orientation.signs box13231_2_gram15_run0 0 0 4 7 (-122393655385007) true = box13231_2_gram15_right := by decide +kernel

private def box13231_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram15_left.bind (run row13231Orientation.signs 7 0xa5b36497a5b4a3b4ba7491748473))).map Grid.toRows)
private def box13231_2_gram16_run0 : Option (Grid 12) := box13231_2_gram16_run0Rows.map Grid.ofRows
private theorem box13231_2_gram16_run0_eq : (box13231_2_gram15_left.bind (run row13231Orientation.signs 7 0xa5b36497a5b4a3b4ba7491748473)) = box13231_2_gram16_run0 := by decide +kernel

private theorem box13231_2_gram16_run : box13231_2_gram15_left.bind (run row13231Orientation.signs 7 0xa5b36497a5b4a3b4ba7491748473) = box13231_2_gram16_run0 :=
  box13231_2_gram16_run0_eq

private def box13231_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram16_run0 0 0 3 4 (51217778849278) false).map Grid.toRows)
private def box13231_2_gram16_left : Option (Grid 12) := box13231_2_gram16_leftRows.map Grid.ofRows
private theorem box13231_2_gram16_left_eq : splitChild? row13231Orientation.signs box13231_2_gram16_run0 0 0 3 4 (51217778849278) false = box13231_2_gram16_left := by decide +kernel

private def box13231_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram16_run0 0 0 3 4 (51217778849278) true).map Grid.toRows)
private def box13231_2_gram16_right : Option (Grid 12) := box13231_2_gram16_rightRows.map Grid.ofRows
private theorem box13231_2_gram16_right_eq : splitChild? row13231Orientation.signs box13231_2_gram16_run0 0 0 3 4 (51217778849278) true = box13231_2_gram16_right := by decide +kernel

private def box13231_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram16_left.bind (run row13231Orientation.signs 26 0x32ba32b992a6a296a2b392b3b253a9713240b3a742a6a374a2514251b2502150a3b4a1b4a5849384b17471838143514350434031))).map Grid.toRows)
private def box13231_2_gram17_run0 : Option (Grid 12) := box13231_2_gram17_run0Rows.map Grid.ofRows
private theorem box13231_2_gram17_run0_eq : (box13231_2_gram16_left.bind (run row13231Orientation.signs 26 0x32ba32b992a6a296a2b392b3b253a9713240b3a742a6a374a2514251b2502150a3b4a1b4a5849384b17471838143514350434031)) = box13231_2_gram17_run0 := by decide +kernel

private theorem box13231_2_gram17_run : box13231_2_gram16_left.bind (run row13231Orientation.signs 26 0x32ba32b992a6a296a2b392b3b253a9713240b3a742a6a374a2514251b2502150a3b4a1b4a5849384b17471838143514350434031) = box13231_2_gram17_run0 :=
  box13231_2_gram17_run0_eq

def box13231_2_gram17 : Tree 12 := .close 26 0x32ba32b992a6a296a2b392b3b253a9713240b3a742a6a374a2514251b2502150a3b4a1b4a5849384b17471838143514350434031
private theorem box13231_2_gram17_checked : box13231_2_gram17.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram17_run (by decide +kernel)

private def box13231_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram16_right.bind (run row13231Orientation.signs 32 0x972172404230213032b9729892a642a6a2b3b253a97182403240b38742a6a1b471837083b14381438043a2514251b2502150b840b140a230a3b4a0b4a584938484735143b0438043704350434031))).map Grid.toRows)
private def box13231_2_gram18_run0 : Option (Grid 12) := box13231_2_gram18_run0Rows.map Grid.ofRows
private theorem box13231_2_gram18_run0_eq : (box13231_2_gram16_right.bind (run row13231Orientation.signs 32 0x972172404230213032b9729892a642a6a2b3b253a97182403240b38742a6a1b471837083b14381438043a2514251b2502150b840b140a230a3b4a0b4a584938484735143b0438043704350434031)) = box13231_2_gram18_run0 := by decide +kernel

private def box13231_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram18_run0.bind (run row13231Orientation.signs 7 0x972172404230213032b9729892a6))).map Grid.toRows)
private def box13231_2_gram18_run32 : Option (Grid 12) := box13231_2_gram18_run32Rows.map Grid.ofRows
private theorem box13231_2_gram18_run32_eq : (box13231_2_gram18_run0.bind (run row13231Orientation.signs 7 0x972172404230213032b9729892a6)) = box13231_2_gram18_run32 := by decide +kernel

private theorem box13231_2_gram18_run : box13231_2_gram16_right.bind (run row13231Orientation.signs 39 0x972172404230213032b9729892a642a6a2b3b253a97182403240b38742a6a1b471837083b14381438043a2514251b2502150b840b140a230a3b4a0b4a584938484735143b0438043704350434031) = box13231_2_gram18_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0x972172404230213032b9729892a642a6a2b3b253a97182403240b38742a6a1b471837083b14381438043a2514251b2502150b840b140a230a3b4a0b4a584938484735143b0438043704350434031 box13231_2_gram18_run0_eq (box13231_2_gram18_run32_eq)

def box13231_2_gram18 : Tree 12 := .close 39 0x972172404230213032b9729892a642a6a2b3b253a97182403240b38742a6a1b471837083b14381438043a2514251b2502150b840b140a230a3b4a0b4a584938484735143b0438043704350434031
private theorem box13231_2_gram18_checked : box13231_2_gram18.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram18_run (by decide +kernel)

def box13231_2_gram16 : Tree 12 := .split 7 0xa5b36497a5b4a3b4ba7491748473 3 4 (51217778849278) box13231_2_gram17 box13231_2_gram18
private theorem box13231_2_gram16_checked : box13231_2_gram16.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram16_run box13231_2_gram16_left_eq box13231_2_gram16_right_eq box13231_2_gram17_checked box13231_2_gram18_checked

private def box13231_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram15_right.bind (run row13231Orientation.signs 32 0xa296a29492b3b253425332404296425092a65043a2514251b2502150a5b754b3754351435043b3a7a1b4b9a4a974a37454b3a9b7b3a7b1a7a3b4ba74b374b174))).map Grid.toRows)
private def box13231_2_gram19_run0 : Option (Grid 12) := box13231_2_gram19_run0Rows.map Grid.ofRows
private theorem box13231_2_gram19_run0_eq : (box13231_2_gram15_right.bind (run row13231Orientation.signs 32 0xa296a29492b3b253425332404296425092a65043a2514251b2502150a5b754b3754351435043b3a7a1b4b9a4a974a37454b3a9b7b3a7b1a7a3b4ba74b374b174)) = box13231_2_gram19_run0 := by decide +kernel

private theorem box13231_2_gram19_run : box13231_2_gram15_right.bind (run row13231Orientation.signs 32 0xa296a29492b3b253425332404296425092a65043a2514251b2502150a5b754b3754351435043b3a7a1b4b9a4a974a37454b3a9b7b3a7b1a7a3b4ba74b374b174) = box13231_2_gram19_run0 :=
  box13231_2_gram19_run0_eq

def box13231_2_gram19 : Tree 12 := .close 32 0xa296a29492b3b253425332404296425092a65043a2514251b2502150a5b754b3754351435043b3a7a1b4b9a4a974a37454b3a9b7b3a7b1a7a3b4ba74b374b174
private theorem box13231_2_gram19_checked : box13231_2_gram19.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram19_run (by decide +kernel)

def box13231_2_gram15 : Tree 12 := .split 6 0xb140514054b3b04350434031 4 7 (-122393655385007) box13231_2_gram16 box13231_2_gram19
private theorem box13231_2_gram15_checked : box13231_2_gram15.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box13231_2_gram15_run box13231_2_gram15_left_eq box13231_2_gram15_right_eq box13231_2_gram16_checked box13231_2_gram19_checked

def box13231_2_gram9 : Tree 12 := .split 0 0x0 3 4 (39396362540814) box13231_2_gram10 box13231_2_gram15
private theorem box13231_2_gram9_checked : box13231_2_gram9.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box13231_2_gram9_run box13231_2_gram9_left_eq box13231_2_gram9_right_eq box13231_2_gram10_checked box13231_2_gram15_checked

def box13231_2_gram3 : Tree 12 := .split 4 0xb054504354b34031 4 7 (-140793578988716) box13231_2_gram4 box13231_2_gram9
private theorem box13231_2_gram3_checked : box13231_2_gram3.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram3_run box13231_2_gram3_left_eq box13231_2_gram3_right_eq box13231_2_gram4_checked box13231_2_gram9_checked

private def box13231_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram2_right.bind (run row13231Orientation.signs 1 0x7483))).map Grid.toRows)
private def box13231_2_gram20_run0 : Option (Grid 12) := box13231_2_gram20_run0Rows.map Grid.ofRows
private theorem box13231_2_gram20_run0_eq : (box13231_2_gram2_right.bind (run row13231Orientation.signs 1 0x7483)) = box13231_2_gram20_run0 := by decide +kernel

private theorem box13231_2_gram20_run : box13231_2_gram2_right.bind (run row13231Orientation.signs 1 0x7483) = box13231_2_gram20_run0 :=
  box13231_2_gram20_run0_eq

private def box13231_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram20_run0 0 0 4 7 (-128830990257416) false).map Grid.toRows)
private def box13231_2_gram20_left : Option (Grid 12) := box13231_2_gram20_leftRows.map Grid.ofRows
private theorem box13231_2_gram20_left_eq : splitChild? row13231Orientation.signs box13231_2_gram20_run0 0 0 4 7 (-128830990257416) false = box13231_2_gram20_left := by decide +kernel

private def box13231_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram20_run0 0 0 4 7 (-128830990257416) true).map Grid.toRows)
private def box13231_2_gram20_right : Option (Grid 12) := box13231_2_gram20_rightRows.map Grid.ofRows
private theorem box13231_2_gram20_right_eq : splitChild? row13231Orientation.signs box13231_2_gram20_run0 0 0 4 7 (-128830990257416) true = box13231_2_gram20_right := by decide +kernel

private def box13231_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram20_left.bind (run row13231Orientation.signs 32 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b3874387b8a4b6a470845084ba7465b3605264808640b38765b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a374838473807363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380437043403154b7a3b7b3a764974387a3b4ba7493748473))).map Grid.toRows)
private def box13231_2_gram21_run0 : Option (Grid 12) := box13231_2_gram21_run0Rows.map Grid.ofRows
private theorem box13231_2_gram21_run0_eq : (box13231_2_gram20_left.bind (run row13231Orientation.signs 32 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b3874387b8a4b6a470845084ba7465b3605264808640b38765b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a374838473807363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380437043403154b7a3b7b3a764974387a3b4ba7493748473)) = box13231_2_gram21_run0 := by decide +kernel

private def box13231_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram21_run0.bind (run row13231Orientation.signs 32 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b3874387b8a4b6a470845084ba7465b3605264808640b38765b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74))).map Grid.toRows)
private def box13231_2_gram21_run32 : Option (Grid 12) := box13231_2_gram21_run32Rows.map Grid.ofRows
private theorem box13231_2_gram21_run32_eq : (box13231_2_gram21_run0.bind (run row13231Orientation.signs 32 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b3874387b8a4b6a470845084ba7465b3605264808640b38765b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74)) = box13231_2_gram21_run32 := by decide +kernel

private def box13231_2_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram21_run32.bind (run row13231Orientation.signs 32 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b387))).map Grid.toRows)
private def box13231_2_gram21_run64 : Option (Grid 12) := box13231_2_gram21_run64Rows.map Grid.ofRows
private theorem box13231_2_gram21_run64_eq : (box13231_2_gram21_run32.bind (run row13231Orientation.signs 32 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b387)) = box13231_2_gram21_run64 := by decide +kernel

private def box13231_2_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram21_run64.bind (run row13231Orientation.signs 3 0x613063106398))).map Grid.toRows)
private def box13231_2_gram21_run96 : Option (Grid 12) := box13231_2_gram21_run96Rows.map Grid.ofRows
private theorem box13231_2_gram21_run96_eq : (box13231_2_gram21_run64.bind (run row13231Orientation.signs 3 0x613063106398)) = box13231_2_gram21_run96 := by decide +kernel

private theorem box13231_2_gram21_run : box13231_2_gram20_left.bind (run row13231Orientation.signs 99 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b3874387b8a4b6a470845084ba7465b3605264808640b38765b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a374838473807363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380437043403154b7a3b7b3a764974387a3b4ba7493748473) = box13231_2_gram21_run96 :=
  run_from_eq row13231Orientation.signs 32 67 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b3874387b8a4b6a470845084ba7465b3605264808640b38765b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a374838473807363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380437043403154b7a3b7b3a764974387a3b4ba7493748473 box13231_2_gram21_run0_eq (run_from_eq row13231Orientation.signs 32 35 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b3874387b8a4b6a470845084ba7465b3605264808640b38765b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba74 box13231_2_gram21_run32_eq (run_from_eq row13231Orientation.signs 32 3 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b387 box13231_2_gram21_run64_eq (box13231_2_gram21_run96_eq)))

def box13231_2_gram21 : Tree 12 := .close 99 0x61306310639861976094605276a14031648061708640613063986197438776a461946094708450849174907465b354b37483847380737043605290414031648086406398b3874387b8a4b6a470845084ba7465b3605264808640b38765b354b3b8a374838473807370436052403163b9a3b7b3a763a7b3874387a3b4b8a4b6a470845084ba7465b354b3b8a374838473807363b9a3b7b3a763a7b3874387a3b4b8a4b6a47084ba74b8a37483847380437043403154b7a3b7b3a764974387a3b4ba7493748473
private theorem box13231_2_gram21_checked : box13231_2_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram21_run (by decide +kernel)

private def box13231_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74))).map Grid.toRows)
private def box13231_2_gram22_run0 : Option (Grid 12) := box13231_2_gram22_run0Rows.map Grid.ofRows
private theorem box13231_2_gram22_run0_eq : (box13231_2_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74)) = box13231_2_gram22_run0 := by decide +kernel

private theorem box13231_2_gram22_run : box13231_2_gram20_right.bind (run row13231Orientation.signs 5 0xb041a9b754b7b1a7ba74) = box13231_2_gram22_run0 :=
  box13231_2_gram22_run0_eq

private def box13231_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram22_run0 0 0 3 4 (86682027774670) false).map Grid.toRows)
private def box13231_2_gram22_left : Option (Grid 12) := box13231_2_gram22_leftRows.map Grid.ofRows
private theorem box13231_2_gram22_left_eq : splitChild? row13231Orientation.signs box13231_2_gram22_run0 0 0 3 4 (86682027774670) false = box13231_2_gram22_left := by decide +kernel

private def box13231_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram22_run0 0 0 3 4 (86682027774670) true).map Grid.toRows)
private def box13231_2_gram22_right : Option (Grid 12) := box13231_2_gram22_rightRows.map Grid.ofRows
private theorem box13231_2_gram22_right_eq : splitChild? row13231Orientation.signs box13231_2_gram22_run0 0 0 3 4 (86682027774670) true = box13231_2_gram22_right := by decide +kernel

private def box13231_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram22_left.bind (run row13231Orientation.signs 11 0x70838043a2304210a3b4a0b454b38473b04390414031))).map Grid.toRows)
private def box13231_2_gram23_run0 : Option (Grid 12) := box13231_2_gram23_run0Rows.map Grid.ofRows
private theorem box13231_2_gram23_run0_eq : (box13231_2_gram22_left.bind (run row13231Orientation.signs 11 0x70838043a2304210a3b4a0b454b38473b04390414031)) = box13231_2_gram23_run0 := by decide +kernel

private theorem box13231_2_gram23_run : box13231_2_gram22_left.bind (run row13231Orientation.signs 11 0x70838043a2304210a3b4a0b454b38473b04390414031) = box13231_2_gram23_run0 :=
  box13231_2_gram23_run0_eq

private def box13231_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram23_run0 0 0 4 7 (-116412361019357) false).map Grid.toRows)
private def box13231_2_gram23_left : Option (Grid 12) := box13231_2_gram23_leftRows.map Grid.ofRows
private theorem box13231_2_gram23_left_eq : splitChild? row13231Orientation.signs box13231_2_gram23_run0 0 0 4 7 (-116412361019357) false = box13231_2_gram23_left := by decide +kernel

private def box13231_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_2_gram23_run0 0 0 4 7 (-116412361019357) true).map Grid.toRows)
private def box13231_2_gram23_right : Option (Grid 12) := box13231_2_gram23_rightRows.map Grid.ofRows
private theorem box13231_2_gram23_right_eq : splitChild? row13231Orientation.signs box13231_2_gram23_run0 0 0 4 7 (-116412361019357) true = box13231_2_gram23_right := by decide +kernel

private def box13231_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram23_left.bind (run row13231Orientation.signs 22 0x432032b9429892a6b285a294b8a342538240324092a642a6a230a3b76497a296a3b4a0b4b9a4ba74a9748473))).map Grid.toRows)
private def box13231_2_gram24_run0 : Option (Grid 12) := box13231_2_gram24_run0Rows.map Grid.ofRows
private theorem box13231_2_gram24_run0_eq : (box13231_2_gram23_left.bind (run row13231Orientation.signs 22 0x432032b9429892a6b285a294b8a342538240324092a642a6a230a3b76497a296a3b4a0b4b9a4ba74a9748473)) = box13231_2_gram24_run0 := by decide +kernel

private theorem box13231_2_gram24_run : box13231_2_gram23_left.bind (run row13231Orientation.signs 22 0x432032b9429892a6b285a294b8a342538240324092a642a6a230a3b76497a296a3b4a0b4b9a4ba74a9748473) = box13231_2_gram24_run0 :=
  box13231_2_gram24_run0_eq

def box13231_2_gram24 : Tree 12 := .close 22 0x432032b9429892a6b285a294b8a342538240324092a642a6a230a3b76497a296a3b4a0b4b9a4ba74a9748473
private theorem box13231_2_gram24_checked : box13231_2_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box13231_2_gram24_run (by decide +kernel)

private def box13231_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram23_right.bind (run row13231Orientation.signs 28 0xa29492b342b3b253b352b290324042b992a6b285b9a4425382a0b8403240a23042b9a9b792a6a296a3b4a0b4b9a4ba74a974b07490747043))).map Grid.toRows)
private def box13231_2_gram25_run0 : Option (Grid 12) := box13231_2_gram25_run0Rows.map Grid.ofRows
private theorem box13231_2_gram25_run0_eq : (box13231_2_gram23_right.bind (run row13231Orientation.signs 28 0xa29492b342b3b253b352b290324042b992a6b285b9a4425382a0b8403240a23042b9a9b792a6a296a3b4a0b4b9a4ba74a974b07490747043)) = box13231_2_gram25_run0 := by decide +kernel

private theorem box13231_2_gram25_run : box13231_2_gram23_right.bind (run row13231Orientation.signs 28 0xa29492b342b3b253b352b290324042b992a6b285b9a4425382a0b8403240a23042b9a9b792a6a296a3b4a0b4b9a4ba74a974b07490747043) = box13231_2_gram25_run0 :=
  box13231_2_gram25_run0_eq

def box13231_2_gram25 : Tree 12 := .close 28 0xa29492b342b3b253b352b290324042b992a6b285b9a4425382a0b8403240a23042b9a9b792a6a296a3b4a0b4b9a4ba74a974b07490747043
private theorem box13231_2_gram25_checked : box13231_2_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram25_run (by decide +kernel)

def box13231_2_gram23 : Tree 12 := .split 11 0x70838043a2304210a3b4a0b454b38473b04390414031 4 7 (-116412361019357) box13231_2_gram24 box13231_2_gram25
private theorem box13231_2_gram23_checked : box13231_2_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram23_run box13231_2_gram23_left_eq box13231_2_gram23_right_eq box13231_2_gram24_checked box13231_2_gram25_checked

private def box13231_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_2_gram22_right.bind (run row13231Orientation.signs 32 0xb092b05292b0b29092a6b285b043904350434031b8408240a2304310421042a6a3b4a0b454b38473b043804390414031a2304310a3b4a0b493748473b0434031))).map Grid.toRows)
private def box13231_2_gram26_run0 : Option (Grid 12) := box13231_2_gram26_run0Rows.map Grid.ofRows
private theorem box13231_2_gram26_run0_eq : (box13231_2_gram22_right.bind (run row13231Orientation.signs 32 0xb092b05292b0b29092a6b285b043904350434031b8408240a2304310421042a6a3b4a0b454b38473b043804390414031a2304310a3b4a0b493748473b0434031)) = box13231_2_gram26_run0 := by decide +kernel

private theorem box13231_2_gram26_run : box13231_2_gram22_right.bind (run row13231Orientation.signs 32 0xb092b05292b0b29092a6b285b043904350434031b8408240a2304310421042a6a3b4a0b454b38473b043804390414031a2304310a3b4a0b493748473b0434031) = box13231_2_gram26_run0 :=
  box13231_2_gram26_run0_eq

def box13231_2_gram26 : Tree 12 := .close 32 0xb092b05292b0b29092a6b285b043904350434031b8408240a2304310421042a6a3b4a0b454b38473b043804390414031a2304310a3b4a0b493748473b0434031
private theorem box13231_2_gram26_checked : box13231_2_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box13231_2_gram26_run (by decide +kernel)

def box13231_2_gram22 : Tree 12 := .split 5 0xb041a9b754b7b1a7ba74 3 4 (86682027774670) box13231_2_gram23 box13231_2_gram26
private theorem box13231_2_gram22_checked : box13231_2_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box13231_2_gram22_run box13231_2_gram22_left_eq box13231_2_gram22_right_eq box13231_2_gram23_checked box13231_2_gram26_checked

def box13231_2_gram20 : Tree 12 := .split 1 0x7483 4 7 (-128830990257416) box13231_2_gram21 box13231_2_gram22
private theorem box13231_2_gram20_checked : box13231_2_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box13231_2_gram20_run box13231_2_gram20_left_eq box13231_2_gram20_right_eq box13231_2_gram21_checked box13231_2_gram22_checked

def box13231_2_gram2 : Tree 12 := .split 2 0x64977584 3 4 (63039195157742) box13231_2_gram3 box13231_2_gram20
theorem box13231_2_gram2_checked : box13231_2_gram2.checkToFrom row13231Orientation.signs (fun _ => false) box13231_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box13231_2_gram2_run box13231_2_gram2_left_eq box13231_2_gram2_right_eq box13231_2_gram3_checked box13231_2_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
