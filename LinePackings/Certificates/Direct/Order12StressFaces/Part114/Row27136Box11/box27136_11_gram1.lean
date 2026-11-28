module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box11.Bounds

/-! # Gram checks for row 27136 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_11_gram1_run : box27136_11_gram0_left.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram0_left :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram0_left

private def box27136_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram0_left 0 0 4 7 (-113883836140944) false).map Grid.toRows)
private def box27136_11_gram1_left : Option (Grid 12) := box27136_11_gram1_leftRows.map Grid.ofRows
private theorem box27136_11_gram1_left_eq : splitChild? row27136Orientation.signs box27136_11_gram0_left 0 0 4 7 (-113883836140944) false = box27136_11_gram1_left := by decide +kernel

private def box27136_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram0_left 0 0 4 7 (-113883836140944) true).map Grid.toRows)
private def box27136_11_gram1_right : Option (Grid 12) := box27136_11_gram1_rightRows.map Grid.ofRows
private theorem box27136_11_gram1_right_eq : splitChild? row27136Orientation.signs box27136_11_gram0_left 0 0 4 7 (-113883836140944) true = box27136_11_gram1_right := by decide +kernel

private def box27136_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram1_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_11_gram2_run0 : Option (Grid 12) := box27136_11_gram2_run0Rows.map Grid.ofRows
private theorem box27136_11_gram2_run0_eq : (box27136_11_gram1_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_11_gram2_run0 := by decide +kernel

private theorem box27136_11_gram2_run : box27136_11_gram1_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_11_gram2_run0 :=
  box27136_11_gram2_run0_eq

def box27136_11_gram2 : Tree 12 := .close 1 0x97a4
private theorem box27136_11_gram2_checked : box27136_11_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram2_run (by decide +kernel)

private theorem box27136_11_gram3_run : box27136_11_gram1_right.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram1_right :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram1_right

private def box27136_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram1_right 0 0 3 7 (74273345197498) false).map Grid.toRows)
private def box27136_11_gram3_left : Option (Grid 12) := box27136_11_gram3_leftRows.map Grid.ofRows
private theorem box27136_11_gram3_left_eq : splitChild? row27136Orientation.signs box27136_11_gram1_right 0 0 3 7 (74273345197498) false = box27136_11_gram3_left := by decide +kernel

private def box27136_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram1_right 0 0 3 7 (74273345197498) true).map Grid.toRows)
private def box27136_11_gram3_right : Option (Grid 12) := box27136_11_gram3_rightRows.map Grid.ofRows
private theorem box27136_11_gram3_right_eq : splitChild? row27136Orientation.signs box27136_11_gram1_right 0 0 3 7 (74273345197498) true = box27136_11_gram3_right := by decide +kernel

private def box27136_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183))).map Grid.toRows)
private def box27136_11_gram4_run0 : Option (Grid 12) := box27136_11_gram4_run0Rows.map Grid.ofRows
private theorem box27136_11_gram4_run0_eq : (box27136_11_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183)) = box27136_11_gram4_run0 := by decide +kernel

private theorem box27136_11_gram4_run : box27136_11_gram3_left.bind (run row27136Orientation.signs 3 0xa97393877183) = box27136_11_gram4_run0 :=
  box27136_11_gram4_run0_eq

private def box27136_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram4_run0 0 0 4 7 (-69689903273021) false).map Grid.toRows)
private def box27136_11_gram4_left : Option (Grid 12) := box27136_11_gram4_leftRows.map Grid.ofRows
private theorem box27136_11_gram4_left_eq : splitChild? row27136Orientation.signs box27136_11_gram4_run0 0 0 4 7 (-69689903273021) false = box27136_11_gram4_left := by decide +kernel

private def box27136_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram4_run0 0 0 4 7 (-69689903273021) true).map Grid.toRows)
private def box27136_11_gram4_right : Option (Grid 12) := box27136_11_gram4_rightRows.map Grid.ofRows
private theorem box27136_11_gram4_right_eq : splitChild? row27136Orientation.signs box27136_11_gram4_run0 0 0 4 7 (-69689903273021) true = box27136_11_gram4_right := by decide +kernel

private def box27136_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram4_left.bind (run row27136Orientation.signs 9 0x4173714373a9938797a471a4a1947194a974))).map Grid.toRows)
private def box27136_11_gram5_run0 : Option (Grid 12) := box27136_11_gram5_run0Rows.map Grid.ofRows
private theorem box27136_11_gram5_run0_eq : (box27136_11_gram4_left.bind (run row27136Orientation.signs 9 0x4173714373a9938797a471a4a1947194a974)) = box27136_11_gram5_run0 := by decide +kernel

private theorem box27136_11_gram5_run : box27136_11_gram4_left.bind (run row27136Orientation.signs 9 0x4173714373a9938797a471a4a1947194a974) = box27136_11_gram5_run0 :=
  box27136_11_gram5_run0_eq

def box27136_11_gram5 : Tree 12 := .close 9 0x4173714373a9938797a471a4a1947194a974
private theorem box27136_11_gram5_checked : box27136_11_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram5_run (by decide +kernel)

private def box27136_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram4_right.bind (run row27136Orientation.signs 10 0x407575a350a3a07370417398a394a97493747143))).map Grid.toRows)
private def box27136_11_gram6_run0 : Option (Grid 12) := box27136_11_gram6_run0Rows.map Grid.ofRows
private theorem box27136_11_gram6_run0_eq : (box27136_11_gram4_right.bind (run row27136Orientation.signs 10 0x407575a350a3a07370417398a394a97493747143)) = box27136_11_gram6_run0 := by decide +kernel

private theorem box27136_11_gram6_run : box27136_11_gram4_right.bind (run row27136Orientation.signs 10 0x407575a350a3a07370417398a394a97493747143) = box27136_11_gram6_run0 :=
  box27136_11_gram6_run0_eq

def box27136_11_gram6 : Tree 12 := .close 10 0x407575a350a3a07370417398a394a97493747143
private theorem box27136_11_gram6_checked : box27136_11_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram6_run (by decide +kernel)

def box27136_11_gram4 : Tree 12 := .split 3 0xa97393877183 4 7 (-69689903273021) box27136_11_gram5 box27136_11_gram6
private theorem box27136_11_gram4_checked : box27136_11_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram4_run box27136_11_gram4_left_eq box27136_11_gram4_right_eq box27136_11_gram5_checked box27136_11_gram6_checked

private theorem box27136_11_gram7_run : box27136_11_gram3_right.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram3_right :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram3_right

private def box27136_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram3_right 0 0 4 7 (-69689903273021) false).map Grid.toRows)
private def box27136_11_gram7_left : Option (Grid 12) := box27136_11_gram7_leftRows.map Grid.ofRows
private theorem box27136_11_gram7_left_eq : splitChild? row27136Orientation.signs box27136_11_gram3_right 0 0 4 7 (-69689903273021) false = box27136_11_gram7_left := by decide +kernel

private def box27136_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram3_right 0 0 4 7 (-69689903273021) true).map Grid.toRows)
private def box27136_11_gram7_right : Option (Grid 12) := box27136_11_gram7_rightRows.map Grid.ofRows
private theorem box27136_11_gram7_right_eq : splitChild? row27136Orientation.signs box27136_11_gram3_right 0 0 4 7 (-69689903273021) true = box27136_11_gram7_right := by decide +kernel

private def box27136_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram7_left.bind (run row27136Orientation.signs 5 0x649771a4a1947194a974))).map Grid.toRows)
private def box27136_11_gram8_run0 : Option (Grid 12) := box27136_11_gram8_run0Rows.map Grid.ofRows
private theorem box27136_11_gram8_run0_eq : (box27136_11_gram7_left.bind (run row27136Orientation.signs 5 0x649771a4a1947194a974)) = box27136_11_gram8_run0 := by decide +kernel

private theorem box27136_11_gram8_run : box27136_11_gram7_left.bind (run row27136Orientation.signs 5 0x649771a4a1947194a974) = box27136_11_gram8_run0 :=
  box27136_11_gram8_run0_eq

private def box27136_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram8_run0 0 0 3 7 (96597973334866) false).map Grid.toRows)
private def box27136_11_gram8_left : Option (Grid 12) := box27136_11_gram8_leftRows.map Grid.ofRows
private theorem box27136_11_gram8_left_eq : splitChild? row27136Orientation.signs box27136_11_gram8_run0 0 0 3 7 (96597973334866) false = box27136_11_gram8_left := by decide +kernel

private def box27136_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram8_run0 0 0 3 7 (96597973334866) true).map Grid.toRows)
private def box27136_11_gram8_right : Option (Grid 12) := box27136_11_gram8_rightRows.map Grid.ofRows
private theorem box27136_11_gram8_right_eq : splitChild? row27136Orientation.signs box27136_11_gram8_run0 0 0 3 7 (96597973334866) true = box27136_11_gram8_right := by decide +kernel

private def box27136_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram8_left.bind (run row27136Orientation.signs 7 0xa97393a7a397938797a4a9739371))).map Grid.toRows)
private def box27136_11_gram9_run0 : Option (Grid 12) := box27136_11_gram9_run0Rows.map Grid.ofRows
private theorem box27136_11_gram9_run0_eq : (box27136_11_gram8_left.bind (run row27136Orientation.signs 7 0xa97393a7a397938797a4a9739371)) = box27136_11_gram9_run0 := by decide +kernel

private theorem box27136_11_gram9_run : box27136_11_gram8_left.bind (run row27136Orientation.signs 7 0xa97393a7a397938797a4a9739371) = box27136_11_gram9_run0 :=
  box27136_11_gram9_run0_eq

def box27136_11_gram9 : Tree 12 := .close 7 0xa97393a7a397938797a4a9739371
private theorem box27136_11_gram9_checked : box27136_11_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram9_run (by decide +kernel)

private def box27136_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram8_right.bind (run row27136Orientation.signs 5 0xb9738043937484738273))).map Grid.toRows)
private def box27136_11_gram10_run0 : Option (Grid 12) := box27136_11_gram10_run0Rows.map Grid.ofRows
private theorem box27136_11_gram10_run0_eq : (box27136_11_gram8_right.bind (run row27136Orientation.signs 5 0xb9738043937484738273)) = box27136_11_gram10_run0 := by decide +kernel

private theorem box27136_11_gram10_run : box27136_11_gram8_right.bind (run row27136Orientation.signs 5 0xb9738043937484738273) = box27136_11_gram10_run0 :=
  box27136_11_gram10_run0_eq

private def box27136_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram10_run0 0 0 4 7 (-91786869706983) false).map Grid.toRows)
private def box27136_11_gram10_left : Option (Grid 12) := box27136_11_gram10_leftRows.map Grid.ofRows
private theorem box27136_11_gram10_left_eq : splitChild? row27136Orientation.signs box27136_11_gram10_run0 0 0 4 7 (-91786869706983) false = box27136_11_gram10_left := by decide +kernel

private def box27136_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram10_run0 0 0 4 7 (-91786869706983) true).map Grid.toRows)
private def box27136_11_gram10_right : Option (Grid 12) := box27136_11_gram10_rightRows.map Grid.ofRows
private theorem box27136_11_gram10_right_eq : splitChild? row27136Orientation.signs box27136_11_gram10_run0 0 0 4 7 (-91786869706983) true = box27136_11_gram10_right := by decide +kernel

private def box27136_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram10_left.bind (run row27136Orientation.signs 32 0x70a4a074706276a960a9a697a974a6b3ba53904376929271ba51a0412190218063a9b198a697a197b1a597a471a46394a1947194a97493749174907480737043))).map Grid.toRows)
private def box27136_11_gram11_run0 : Option (Grid 12) := box27136_11_gram11_run0Rows.map Grid.ofRows
private theorem box27136_11_gram11_run0_eq : (box27136_11_gram10_left.bind (run row27136Orientation.signs 32 0x70a4a074706276a960a9a697a974a6b3ba53904376929271ba51a0412190218063a9b198a697a197b1a597a471a46394a1947194a97493749174907480737043)) = box27136_11_gram11_run0 := by decide +kernel

private theorem box27136_11_gram11_run : box27136_11_gram10_left.bind (run row27136Orientation.signs 32 0x70a4a074706276a960a9a697a974a6b3ba53904376929271ba51a0412190218063a9b198a697a197b1a597a471a46394a1947194a97493749174907480737043) = box27136_11_gram11_run0 :=
  box27136_11_gram11_run0_eq

def box27136_11_gram11 : Tree 12 := .close 32 0x70a4a074706276a960a9a697a974a6b3ba53904376929271ba51a0412190218063a9b198a697a197b1a597a471a46394a1947194a97493749174907480737043
private theorem box27136_11_gram11_checked : box27136_11_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram11_run (by decide +kernel)

private def box27136_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram10_right.bind (run row27136Orientation.signs 12 0xb0a3ba53ba51b051a041b198b1a5a174917471a4a194a974))).map Grid.toRows)
private def box27136_11_gram12_run0 : Option (Grid 12) := box27136_11_gram12_run0Rows.map Grid.ofRows
private theorem box27136_11_gram12_run0_eq : (box27136_11_gram10_right.bind (run row27136Orientation.signs 12 0xb0a3ba53ba51b051a041b198b1a5a174917471a4a194a974)) = box27136_11_gram12_run0 := by decide +kernel

private theorem box27136_11_gram12_run : box27136_11_gram10_right.bind (run row27136Orientation.signs 12 0xb0a3ba53ba51b051a041b198b1a5a174917471a4a194a974) = box27136_11_gram12_run0 :=
  box27136_11_gram12_run0_eq

private def box27136_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram12_run0 0 0 3 7 (107760287403550) false).map Grid.toRows)
private def box27136_11_gram12_left : Option (Grid 12) := box27136_11_gram12_leftRows.map Grid.ofRows
private theorem box27136_11_gram12_left_eq : splitChild? row27136Orientation.signs box27136_11_gram12_run0 0 0 3 7 (107760287403550) false = box27136_11_gram12_left := by decide +kernel

private def box27136_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram12_run0 0 0 3 7 (107760287403550) true).map Grid.toRows)
private def box27136_11_gram12_right : Option (Grid 12) := box27136_11_gram12_rightRows.map Grid.ofRows
private theorem box27136_11_gram12_right_eq : splitChild? row27136Orientation.signs box27136_11_gram12_run0 0 0 3 7 (107760287403550) true = box27136_11_gram12_right := by decide +kernel

private def box27136_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram12_left.bind (run row27136Orientation.signs 4 0x75b375bab7a3b783))).map Grid.toRows)
private def box27136_11_gram13_run0 : Option (Grid 12) := box27136_11_gram13_run0Rows.map Grid.ofRows
private theorem box27136_11_gram13_run0_eq : (box27136_11_gram12_left.bind (run row27136Orientation.signs 4 0x75b375bab7a3b783)) = box27136_11_gram13_run0 := by decide +kernel

private theorem box27136_11_gram13_run : box27136_11_gram12_left.bind (run row27136Orientation.signs 4 0x75b375bab7a3b783) = box27136_11_gram13_run0 :=
  box27136_11_gram13_run0_eq

private def box27136_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram13_run0 0 0 4 7 (-80738386490002) false).map Grid.toRows)
private def box27136_11_gram13_left : Option (Grid 12) := box27136_11_gram13_leftRows.map Grid.ofRows
private theorem box27136_11_gram13_left_eq : splitChild? row27136Orientation.signs box27136_11_gram13_run0 0 0 4 7 (-80738386490002) false = box27136_11_gram13_left := by decide +kernel

private def box27136_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram13_run0 0 0 4 7 (-80738386490002) true).map Grid.toRows)
private def box27136_11_gram13_right : Option (Grid 12) := box27136_11_gram13_rightRows.map Grid.ofRows
private theorem box27136_11_gram13_right_eq : splitChild? row27136Orientation.signs box27136_11_gram13_run0 0 0 4 7 (-80738386490002) true = box27136_11_gram13_right := by decide +kernel

private def box27136_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram13_left.bind (run row27136Orientation.signs 29 0xb751b740b410b7a9b0a9b198b4a5b1a575a470a4a974a174a0749074b9a397a38173b073714354719371704154a797a471a471947094a9749174))).map Grid.toRows)
private def box27136_11_gram14_run0 : Option (Grid 12) := box27136_11_gram14_run0Rows.map Grid.ofRows
private theorem box27136_11_gram14_run0_eq : (box27136_11_gram13_left.bind (run row27136Orientation.signs 29 0xb751b740b410b7a9b0a9b198b4a5b1a575a470a4a974a174a0749074b9a397a38173b073714354719371704154a797a471a471947094a9749174)) = box27136_11_gram14_run0 := by decide +kernel

private theorem box27136_11_gram14_run : box27136_11_gram13_left.bind (run row27136Orientation.signs 29 0xb751b740b410b7a9b0a9b198b4a5b1a575a470a4a974a174a0749074b9a397a38173b073714354719371704154a797a471a471947094a9749174) = box27136_11_gram14_run0 :=
  box27136_11_gram14_run0_eq

def box27136_11_gram14 : Tree 12 := .close 29 0xb751b740b410b7a9b0a9b198b4a5b1a575a470a4a974a174a0749074b9a397a38173b073714354719371704154a797a471a471947094a9749174
private theorem box27136_11_gram14_checked : box27136_11_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram14_run (by decide +kernel)

private def box27136_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram13_right.bind (run row27136Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27136_11_gram15_run0 : Option (Grid 12) := box27136_11_gram15_run0Rows.map Grid.ofRows
private theorem box27136_11_gram15_run0_eq : (box27136_11_gram13_right.bind (run row27136Orientation.signs 1 0x4173)) = box27136_11_gram15_run0 := by decide +kernel

private theorem box27136_11_gram15_run : box27136_11_gram13_right.bind (run row27136Orientation.signs 1 0x4173) = box27136_11_gram15_run0 :=
  box27136_11_gram15_run0_eq

def box27136_11_gram15 : Tree 12 := .close 1 0x4173
private theorem box27136_11_gram15_checked : box27136_11_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram15_run (by decide +kernel)

def box27136_11_gram13 : Tree 12 := .split 4 0x75b375bab7a3b783 4 7 (-80738386490002) box27136_11_gram14 box27136_11_gram15
private theorem box27136_11_gram13_checked : box27136_11_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram13_run box27136_11_gram13_left_eq box27136_11_gram13_right_eq box27136_11_gram14_checked box27136_11_gram15_checked

private def box27136_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram12_right.bind (run row27136Orientation.signs 2 0x9043b783))).map Grid.toRows)
private def box27136_11_gram16_run0 : Option (Grid 12) := box27136_11_gram16_run0Rows.map Grid.ofRows
private theorem box27136_11_gram16_run0_eq : (box27136_11_gram12_right.bind (run row27136Orientation.signs 2 0x9043b783)) = box27136_11_gram16_run0 := by decide +kernel

private theorem box27136_11_gram16_run : box27136_11_gram12_right.bind (run row27136Orientation.signs 2 0x9043b783) = box27136_11_gram16_run0 :=
  box27136_11_gram16_run0_eq

private def box27136_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram16_run0 0 0 4 7 (-80738386490002) false).map Grid.toRows)
private def box27136_11_gram16_left : Option (Grid 12) := box27136_11_gram16_leftRows.map Grid.ofRows
private theorem box27136_11_gram16_left_eq : splitChild? row27136Orientation.signs box27136_11_gram16_run0 0 0 4 7 (-80738386490002) false = box27136_11_gram16_left := by decide +kernel

private def box27136_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram16_run0 0 0 4 7 (-80738386490002) true).map Grid.toRows)
private def box27136_11_gram16_right : Option (Grid 12) := box27136_11_gram16_rightRows.map Grid.ofRows
private theorem box27136_11_gram16_right_eq : splitChild? row27136Orientation.signs box27136_11_gram16_run0 0 0 4 7 (-80738386490002) true = box27136_11_gram16_right := by decide +kernel

private def box27136_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram16_left.bind (run row27136Orientation.signs 32 0xb1a5ba74ba32b732b740324032ba42a7b296a274a2b392714231b9a0b4a021903240b0a9b49842a7b296a2b3b9a3b073ba53849197819271a341904121903270b198b296927670a4a974a1749174a074b9a381739043769292712190218097a471a471947094a97493749074847380737043))).map Grid.toRows)
private def box27136_11_gram17_run0 : Option (Grid 12) := box27136_11_gram17_run0Rows.map Grid.ofRows
private theorem box27136_11_gram17_run0_eq : (box27136_11_gram16_left.bind (run row27136Orientation.signs 32 0xb1a5ba74ba32b732b740324032ba42a7b296a274a2b392714231b9a0b4a021903240b0a9b49842a7b296a2b3b9a3b073ba53849197819271a341904121903270b198b296927670a4a974a1749174a074b9a381739043769292712190218097a471a471947094a97493749074847380737043)) = box27136_11_gram17_run0 := by decide +kernel

private def box27136_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram17_run0.bind (run row27136Orientation.signs 25 0xb1a5ba74ba32b732b740324032ba42a7b296a274a2b392714231b9a0b4a021903240b0a9b49842a7b296a2b3b9a3b073ba53))).map Grid.toRows)
private def box27136_11_gram17_run32 : Option (Grid 12) := box27136_11_gram17_run32Rows.map Grid.ofRows
private theorem box27136_11_gram17_run32_eq : (box27136_11_gram17_run0.bind (run row27136Orientation.signs 25 0xb1a5ba74ba32b732b740324032ba42a7b296a274a2b392714231b9a0b4a021903240b0a9b49842a7b296a2b3b9a3b073ba53)) = box27136_11_gram17_run32 := by decide +kernel

private theorem box27136_11_gram17_run : box27136_11_gram16_left.bind (run row27136Orientation.signs 57 0xb1a5ba74ba32b732b740324032ba42a7b296a274a2b392714231b9a0b4a021903240b0a9b49842a7b296a2b3b9a3b073ba53849197819271a341904121903270b198b296927670a4a974a1749174a074b9a381739043769292712190218097a471a471947094a97493749074847380737043) = box27136_11_gram17_run32 :=
  run_from_eq row27136Orientation.signs 32 25 0xb1a5ba74ba32b732b740324032ba42a7b296a274a2b392714231b9a0b4a021903240b0a9b49842a7b296a2b3b9a3b073ba53849197819271a341904121903270b198b296927670a4a974a1749174a074b9a381739043769292712190218097a471a471947094a97493749074847380737043 box27136_11_gram17_run0_eq (box27136_11_gram17_run32_eq)

def box27136_11_gram17 : Tree 12 := .close 57 0xb1a5ba74ba32b732b740324032ba42a7b296a274a2b392714231b9a0b4a021903240b0a9b49842a7b296a2b3b9a3b073ba53849197819271a341904121903270b198b296927670a4a974a1749174a074b9a381739043769292712190218097a471a471947094a97493749074847380737043
private theorem box27136_11_gram17_checked : box27136_11_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram17_run (by decide +kernel)

private def box27136_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram16_right.bind (run row27136Orientation.signs 32 0xb1a5ba74b7a3b732ba51b4a0b74032baa297b2969276b1a5a974b073769297819271ba51b9a0b4a0218082703270b0a9b498b19870a4a9749174a0749074b9a38173b0738073ba537043978184718271a3417041b1a571a4a17481737143))).map Grid.toRows)
private def box27136_11_gram18_run0 : Option (Grid 12) := box27136_11_gram18_run0Rows.map Grid.ofRows
private theorem box27136_11_gram18_run0_eq : (box27136_11_gram16_right.bind (run row27136Orientation.signs 32 0xb1a5ba74b7a3b732ba51b4a0b74032baa297b2969276b1a5a974b073769297819271ba51b9a0b4a0218082703270b0a9b498b19870a4a9749174a0749074b9a38173b0738073ba537043978184718271a3417041b1a571a4a17481737143)) = box27136_11_gram18_run0 := by decide +kernel

private def box27136_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram18_run0.bind (run row27136Orientation.signs 15 0xb1a5ba74b7a3b732ba51b4a0b74032baa297b2969276b1a5a974b0737692))).map Grid.toRows)
private def box27136_11_gram18_run32 : Option (Grid 12) := box27136_11_gram18_run32Rows.map Grid.ofRows
private theorem box27136_11_gram18_run32_eq : (box27136_11_gram18_run0.bind (run row27136Orientation.signs 15 0xb1a5ba74b7a3b732ba51b4a0b74032baa297b2969276b1a5a974b0737692)) = box27136_11_gram18_run32 := by decide +kernel

private theorem box27136_11_gram18_run : box27136_11_gram16_right.bind (run row27136Orientation.signs 47 0xb1a5ba74b7a3b732ba51b4a0b74032baa297b2969276b1a5a974b073769297819271ba51b9a0b4a0218082703270b0a9b498b19870a4a9749174a0749074b9a38173b0738073ba537043978184718271a3417041b1a571a4a17481737143) = box27136_11_gram18_run32 :=
  run_from_eq row27136Orientation.signs 32 15 0xb1a5ba74b7a3b732ba51b4a0b74032baa297b2969276b1a5a974b073769297819271ba51b9a0b4a0218082703270b0a9b498b19870a4a9749174a0749074b9a38173b0738073ba537043978184718271a3417041b1a571a4a17481737143 box27136_11_gram18_run0_eq (box27136_11_gram18_run32_eq)

def box27136_11_gram18 : Tree 12 := .close 47 0xb1a5ba74b7a3b732ba51b4a0b74032baa297b2969276b1a5a974b073769297819271ba51b9a0b4a0218082703270b0a9b498b19870a4a9749174a0749074b9a38173b0738073ba537043978184718271a3417041b1a571a4a17481737143
private theorem box27136_11_gram18_checked : box27136_11_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram18_run (by decide +kernel)

def box27136_11_gram16 : Tree 12 := .split 2 0x9043b783 4 7 (-80738386490002) box27136_11_gram17 box27136_11_gram18
private theorem box27136_11_gram16_checked : box27136_11_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram16_run box27136_11_gram16_left_eq box27136_11_gram16_right_eq box27136_11_gram17_checked box27136_11_gram18_checked

def box27136_11_gram12 : Tree 12 := .split 12 0xb0a3ba53ba51b051a041b198b1a5a174917471a4a194a974 3 7 (107760287403550) box27136_11_gram13 box27136_11_gram16
private theorem box27136_11_gram12_checked : box27136_11_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram12_run box27136_11_gram12_left_eq box27136_11_gram12_right_eq box27136_11_gram13_checked box27136_11_gram16_checked

def box27136_11_gram10 : Tree 12 := .split 5 0xb9738043937484738273 4 7 (-91786869706983) box27136_11_gram11 box27136_11_gram12
private theorem box27136_11_gram10_checked : box27136_11_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram10_run box27136_11_gram10_left_eq box27136_11_gram10_right_eq box27136_11_gram11_checked box27136_11_gram12_checked

def box27136_11_gram8 : Tree 12 := .split 5 0x649771a4a1947194a974 3 7 (96597973334866) box27136_11_gram9 box27136_11_gram10
private theorem box27136_11_gram8_checked : box27136_11_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram8_run box27136_11_gram8_left_eq box27136_11_gram8_right_eq box27136_11_gram9_checked box27136_11_gram10_checked

private theorem box27136_11_gram19_run : box27136_11_gram7_right.bind (run row27136Orientation.signs 0 0x0) = box27136_11_gram7_right :=
  run_from_zero row27136Orientation.signs 0 box27136_11_gram7_right

private def box27136_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram7_right 0 0 3 7 (96597973334866) false).map Grid.toRows)
private def box27136_11_gram19_left : Option (Grid 12) := box27136_11_gram19_leftRows.map Grid.ofRows
private theorem box27136_11_gram19_left_eq : splitChild? row27136Orientation.signs box27136_11_gram7_right 0 0 3 7 (96597973334866) false = box27136_11_gram19_left := by decide +kernel

private def box27136_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram7_right 0 0 3 7 (96597973334866) true).map Grid.toRows)
private def box27136_11_gram19_right : Option (Grid 12) := box27136_11_gram19_rightRows.map Grid.ofRows
private theorem box27136_11_gram19_right_eq : splitChild? row27136Orientation.signs box27136_11_gram7_right 0 0 3 7 (96597973334866) true = box27136_11_gram19_right := by decide +kernel

private def box27136_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram19_left.bind (run row27136Orientation.signs 32 0x731071b570a4b7a375a3ba53a043a372b73270327541a280a8707140753074303210b398b19832a750a3b973b273a07380735073a07270329321a280a8708230213032108143804321303210847382712180847032707130a0878273a07380737043a841704171439374b7837183))).map Grid.toRows)
private def box27136_11_gram20_run0 : Option (Grid 12) := box27136_11_gram20_run0Rows.map Grid.ofRows
private theorem box27136_11_gram20_run0_eq : (box27136_11_gram19_left.bind (run row27136Orientation.signs 32 0x731071b570a4b7a375a3ba53a043a372b73270327541a280a8707140753074303210b398b19832a750a3b973b273a07380735073a07270329321a280a8708230213032108143804321303210847382712180847032707130a0878273a07380737043a841704171439374b7837183)) = box27136_11_gram20_run0 := by decide +kernel

private def box27136_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram20_run0.bind (run row27136Orientation.signs 23 0x731071b570a4b7a375a3ba53a043a372b73270327541a280a8707140753074303210b398b19832a750a3b973b273))).map Grid.toRows)
private def box27136_11_gram20_run32 : Option (Grid 12) := box27136_11_gram20_run32Rows.map Grid.ofRows
private theorem box27136_11_gram20_run32_eq : (box27136_11_gram20_run0.bind (run row27136Orientation.signs 23 0x731071b570a4b7a375a3ba53a043a372b73270327541a280a8707140753074303210b398b19832a750a3b973b273)) = box27136_11_gram20_run32 := by decide +kernel

private theorem box27136_11_gram20_run : box27136_11_gram19_left.bind (run row27136Orientation.signs 55 0x731071b570a4b7a375a3ba53a043a372b73270327541a280a8707140753074303210b398b19832a750a3b973b273a07380735073a07270329321a280a8708230213032108143804321303210847382712180847032707130a0878273a07380737043a841704171439374b7837183) = box27136_11_gram20_run32 :=
  run_from_eq row27136Orientation.signs 32 23 0x731071b570a4b7a375a3ba53a043a372b73270327541a280a8707140753074303210b398b19832a750a3b973b273a07380735073a07270329321a280a8708230213032108143804321303210847382712180847032707130a0878273a07380737043a841704171439374b7837183 box27136_11_gram20_run0_eq (box27136_11_gram20_run32_eq)

def box27136_11_gram20 : Tree 12 := .close 55 0x731071b570a4b7a375a3ba53a043a372b73270327541a280a8707140753074303210b398b19832a750a3b973b273a07380735073a07270329321a280a8708230213032108143804321303210847382712180847032707130a0878273a07380737043a841704171439374b7837183
private theorem box27136_11_gram20_checked : box27136_11_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram20_run (by decide +kernel)

private def box27136_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram19_right.bind (run row27136Orientation.signs 1 0x8273))).map Grid.toRows)
private def box27136_11_gram21_run0 : Option (Grid 12) := box27136_11_gram21_run0Rows.map Grid.ofRows
private theorem box27136_11_gram21_run0_eq : (box27136_11_gram19_right.bind (run row27136Orientation.signs 1 0x8273)) = box27136_11_gram21_run0 := by decide +kernel

private theorem box27136_11_gram21_run : box27136_11_gram19_right.bind (run row27136Orientation.signs 1 0x8273) = box27136_11_gram21_run0 :=
  box27136_11_gram21_run0_eq

private def box27136_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram21_run0 0 0 4 7 (-47592936839060) false).map Grid.toRows)
private def box27136_11_gram21_left : Option (Grid 12) := box27136_11_gram21_leftRows.map Grid.ofRows
private theorem box27136_11_gram21_left_eq : splitChild? row27136Orientation.signs box27136_11_gram21_run0 0 0 4 7 (-47592936839060) false = box27136_11_gram21_left := by decide +kernel

private def box27136_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram21_run0 0 0 4 7 (-47592936839060) true).map Grid.toRows)
private def box27136_11_gram21_right : Option (Grid 12) := box27136_11_gram21_rightRows.map Grid.ofRows
private theorem box27136_11_gram21_right_eq : splitChild? row27136Orientation.signs box27136_11_gram21_run0 0 0 4 7 (-47592936839060) true = box27136_11_gram21_right := by decide +kernel

private def box27136_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram21_left.bind (run row27136Orientation.signs 13 0x70438471b0517041b198b9737143b1a571a4a1947194a9749374))).map Grid.toRows)
private def box27136_11_gram22_run0 : Option (Grid 12) := box27136_11_gram22_run0Rows.map Grid.ofRows
private theorem box27136_11_gram22_run0_eq : (box27136_11_gram21_left.bind (run row27136Orientation.signs 13 0x70438471b0517041b198b9737143b1a571a4a1947194a9749374)) = box27136_11_gram22_run0 := by decide +kernel

private theorem box27136_11_gram22_run : box27136_11_gram21_left.bind (run row27136Orientation.signs 13 0x70438471b0517041b198b9737143b1a571a4a1947194a9749374) = box27136_11_gram22_run0 :=
  box27136_11_gram22_run0_eq

private def box27136_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram22_run0 0 0 3 7 (107760287403550) false).map Grid.toRows)
private def box27136_11_gram22_left : Option (Grid 12) := box27136_11_gram22_leftRows.map Grid.ofRows
private theorem box27136_11_gram22_left_eq : splitChild? row27136Orientation.signs box27136_11_gram22_run0 0 0 3 7 (107760287403550) false = box27136_11_gram22_left := by decide +kernel

private def box27136_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_11_gram22_run0 0 0 3 7 (107760287403550) true).map Grid.toRows)
private def box27136_11_gram22_right : Option (Grid 12) := box27136_11_gram22_rightRows.map Grid.ofRows
private theorem box27136_11_gram22_right_eq : splitChild? row27136Orientation.signs box27136_11_gram22_run0 0 0 3 7 (107760287403550) true = box27136_11_gram22_right := by decide +kernel

private def box27136_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram22_left.bind (run row27136Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27136_11_gram23_run0 : Option (Grid 12) := box27136_11_gram23_run0Rows.map Grid.ofRows
private theorem box27136_11_gram23_run0_eq : (box27136_11_gram22_left.bind (run row27136Orientation.signs 1 0x4173)) = box27136_11_gram23_run0 := by decide +kernel

private theorem box27136_11_gram23_run : box27136_11_gram22_left.bind (run row27136Orientation.signs 1 0x4173) = box27136_11_gram23_run0 :=
  box27136_11_gram23_run0_eq

def box27136_11_gram23 : Tree 12 := .close 1 0x4173
private theorem box27136_11_gram23_checked : box27136_11_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box27136_11_gram23_run (by decide +kernel)

private def box27136_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram22_right.bind (run row27136Orientation.signs 32 0x70b4b7a4b0a4b7a370a3a073ba51a041b4a0ba40a340a140b198a1b5b1a5b0a470a4a1749174a074a072a041b198a197a2b3ba53b043b7819781b498b398b29693a4a9749374b9a3ba538143978192818271ba512180b198a197b973847382738173807371433270))).map Grid.toRows)
private def box27136_11_gram24_run0 : Option (Grid 12) := box27136_11_gram24_run0Rows.map Grid.ofRows
private theorem box27136_11_gram24_run0_eq : (box27136_11_gram22_right.bind (run row27136Orientation.signs 32 0x70b4b7a4b0a4b7a370a3a073ba51a041b4a0ba40a340a140b198a1b5b1a5b0a470a4a1749174a074a072a041b198a197a2b3ba53b043b7819781b498b398b29693a4a9749374b9a3ba538143978192818271ba512180b198a197b973847382738173807371433270)) = box27136_11_gram24_run0 := by decide +kernel

private def box27136_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram24_run0.bind (run row27136Orientation.signs 20 0x70b4b7a4b0a4b7a370a3a073ba51a041b4a0ba40a340a140b198a1b5b1a5b0a470a4a1749174a074))).map Grid.toRows)
private def box27136_11_gram24_run32 : Option (Grid 12) := box27136_11_gram24_run32Rows.map Grid.ofRows
private theorem box27136_11_gram24_run32_eq : (box27136_11_gram24_run0.bind (run row27136Orientation.signs 20 0x70b4b7a4b0a4b7a370a3a073ba51a041b4a0ba40a340a140b198a1b5b1a5b0a470a4a1749174a074)) = box27136_11_gram24_run32 := by decide +kernel

private theorem box27136_11_gram24_run : box27136_11_gram22_right.bind (run row27136Orientation.signs 52 0x70b4b7a4b0a4b7a370a3a073ba51a041b4a0ba40a340a140b198a1b5b1a5b0a470a4a1749174a074a072a041b198a197a2b3ba53b043b7819781b498b398b29693a4a9749374b9a3ba538143978192818271ba512180b198a197b973847382738173807371433270) = box27136_11_gram24_run32 :=
  run_from_eq row27136Orientation.signs 32 20 0x70b4b7a4b0a4b7a370a3a073ba51a041b4a0ba40a340a140b198a1b5b1a5b0a470a4a1749174a074a072a041b198a197a2b3ba53b043b7819781b498b398b29693a4a9749374b9a3ba538143978192818271ba512180b198a197b973847382738173807371433270 box27136_11_gram24_run0_eq (box27136_11_gram24_run32_eq)

def box27136_11_gram24 : Tree 12 := .close 52 0x70b4b7a4b0a4b7a370a3a073ba51a041b4a0ba40a340a140b198a1b5b1a5b0a470a4a1749174a074a072a041b198a197a2b3ba53b043b7819781b498b398b29693a4a9749374b9a3ba538143978192818271ba512180b198a197b973847382738173807371433270
private theorem box27136_11_gram24_checked : box27136_11_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram24_run (by decide +kernel)

def box27136_11_gram22 : Tree 12 := .split 13 0x70438471b0517041b198b9737143b1a571a4a1947194a9749374 3 7 (107760287403550) box27136_11_gram23 box27136_11_gram24
private theorem box27136_11_gram22_checked : box27136_11_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram22_run box27136_11_gram22_left_eq box27136_11_gram22_right_eq box27136_11_gram23_checked box27136_11_gram24_checked

private def box27136_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram21_right.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a76497b296927691746074a2b3b9a3ba53b482a0727642703292814271754142319321647032707140823021303210b3986497b296927690746074b9a37692703292819321a280a8706470823021303210ba5381438043ba5121303210b498b1989174b9738473827121808470327071a4a094a974a8749374a174807371437043))).map Grid.toRows)
private def box27136_11_gram25_run0 : Option (Grid 12) := box27136_11_gram25_run0Rows.map Grid.ofRows
private theorem box27136_11_gram25_run0_eq : (box27136_11_gram21_right.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a76497b296927691746074a2b3b9a3ba53b482a0727642703292814271754142319321647032707140823021303210b3986497b296927690746074b9a37692703292819321a280a8706470823021303210ba5381438043ba5121303210b498b1989174b9738473827121808470327071a4a094a974a8749374a174807371437043)) = box27136_11_gram25_run0 := by decide +kernel

private def box27136_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram25_run0.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a76497b296927691746074a2b3b9a3ba53b482a0727642703292814271754142319321647032707140823021303210b3986497b296927690746074b9a376927032))).map Grid.toRows)
private def box27136_11_gram25_run32 : Option (Grid 12) := box27136_11_gram25_run32Rows.map Grid.ofRows
private theorem box27136_11_gram25_run32_eq : (box27136_11_gram25_run0.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a76497b296927691746074a2b3b9a3ba53b482a0727642703292814271754142319321647032707140823021303210b3986497b296927690746074b9a376927032)) = box27136_11_gram25_run32 := by decide +kernel

private def box27136_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram25_run32.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a7))).map Grid.toRows)
private def box27136_11_gram25_run64 : Option (Grid 12) := box27136_11_gram25_run64Rows.map Grid.ofRows
private theorem box27136_11_gram25_run64_eq : (box27136_11_gram25_run32.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a7)) = box27136_11_gram25_run64 := by decide +kernel

private def box27136_11_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram25_run64.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497))).map Grid.toRows)
private def box27136_11_gram25_run96 : Option (Grid 12) := box27136_11_gram25_run96Rows.map Grid.ofRows
private theorem box27136_11_gram25_run96_eq : (box27136_11_gram25_run64.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497)) = box27136_11_gram25_run96 := by decide +kernel

private def box27136_11_gram25_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram25_run96.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5))).map Grid.toRows)
private def box27136_11_gram25_run128 : Option (Grid 12) := box27136_11_gram25_run128Rows.map Grid.ofRows
private theorem box27136_11_gram25_run128_eq : (box27136_11_gram25_run96.bind (run row27136Orientation.signs 32 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5)) = box27136_11_gram25_run128 := by decide +kernel

private def box27136_11_gram25_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_11_gram25_run128.bind (run row27136Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27136_11_gram25_run160 : Option (Grid 12) := box27136_11_gram25_run160Rows.map Grid.ofRows
private theorem box27136_11_gram25_run160_eq : (box27136_11_gram25_run128.bind (run row27136Orientation.signs 1 0x7120)) = box27136_11_gram25_run160 := by decide +kernel

private theorem box27136_11_gram25_run : box27136_11_gram21_right.bind (run row27136Orientation.signs 161 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a76497b296927691746074a2b3b9a3ba53b482a0727642703292814271754142319321647032707140823021303210b3986497b296927690746074b9a37692703292819321a280a8706470823021303210ba5381438043ba5121303210b498b1989174b9738473827121808470327071a4a094a974a8749374a174807371437043) = box27136_11_gram25_run160 :=
  run_from_eq row27136Orientation.signs 32 129 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a76497b296927691746074a2b3b9a3ba53b482a0727642703292814271754142319321647032707140823021303210b3986497b296927690746074b9a37692703292819321a280a8706470823021303210ba5381438043ba5121303210b498b1989174b9738473827121808470327071a4a094a974a8749374a174807371437043 box27136_11_gram25_run0_eq (run_from_eq row27136Orientation.signs 32 97 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a76497b296927691746074a2b3b9a3ba53b482a0727642703292814271754142319321647032707140823021303210b3986497b296927690746074b9a376927032 box27136_11_gram25_run32_eq (run_from_eq row27136Orientation.signs 32 65 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a7 box27136_11_gram25_run64_eq (run_from_eq row27136Orientation.signs 32 33 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497 box27136_11_gram25_run96_eq (run_from_eq row27136Orientation.signs 32 1 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5 box27136_11_gram25_run128_eq (box27136_11_gram25_run160_eq)))))

def box27136_11_gram25 : Tree 12 := .close 161 0x71207096907671959174907495b3b9a37563ba53764295714271423153216470327097409340914071302130321097b895b8b7a8b39852a764976397609793b671b5639465b352b3b9a395a375a3ba5390627642b73270329281427175414231852154219321a870647032707140823042307130213063203210b7a8b398b1986497609795b6b29692766394917454b352b3b9a3b4738073ba53a072906276427032b78192818271427142319321a8706470327071408230713021303210b39852a76497b296927691746074a2b3b9a3ba53b482a0727642703292814271754142319321647032707140823021303210b3986497b296927690746074b9a37692703292819321a280a8706470823021303210ba5381438043ba5121303210b498b1989174b9738473827121808470327071a4a094a974a8749374a174807371437043
private theorem box27136_11_gram25_checked : box27136_11_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box27136_11_gram25_run (by decide +kernel)

def box27136_11_gram21 : Tree 12 := .split 1 0x8273 4 7 (-47592936839060) box27136_11_gram22 box27136_11_gram25
private theorem box27136_11_gram21_checked : box27136_11_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram21_run box27136_11_gram21_left_eq box27136_11_gram21_right_eq box27136_11_gram22_checked box27136_11_gram25_checked

def box27136_11_gram19 : Tree 12 := .split 0 0x0 3 7 (96597973334866) box27136_11_gram20 box27136_11_gram21
private theorem box27136_11_gram19_checked : box27136_11_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram19_run box27136_11_gram19_left_eq box27136_11_gram19_right_eq box27136_11_gram20_checked box27136_11_gram21_checked

def box27136_11_gram7 : Tree 12 := .split 0 0x0 4 7 (-69689903273021) box27136_11_gram8 box27136_11_gram19
private theorem box27136_11_gram7_checked : box27136_11_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram7_run box27136_11_gram7_left_eq box27136_11_gram7_right_eq box27136_11_gram8_checked box27136_11_gram19_checked

def box27136_11_gram3 : Tree 12 := .split 0 0x0 3 7 (74273345197498) box27136_11_gram4 box27136_11_gram7
private theorem box27136_11_gram3_checked : box27136_11_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27136_11_gram3_run box27136_11_gram3_left_eq box27136_11_gram3_right_eq box27136_11_gram4_checked box27136_11_gram7_checked

def box27136_11_gram1 : Tree 12 := .split 0 0x0 4 7 (-113883836140944) box27136_11_gram2 box27136_11_gram3
theorem box27136_11_gram1_checked : box27136_11_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27136_11_gram1_run box27136_11_gram1_left_eq box27136_11_gram1_right_eq box27136_11_gram2_checked box27136_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
