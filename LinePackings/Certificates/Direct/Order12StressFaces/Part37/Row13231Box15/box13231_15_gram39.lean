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
private def box13231_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram23_right.bind (run row13231Orientation.signs 3 0xa5b7ba747543))).map Grid.toRows)
private def box13231_15_gram39_run0 : Option (Grid 12) := box13231_15_gram39_run0Rows.map Grid.ofRows
private theorem box13231_15_gram39_run0_eq : (box13231_15_gram23_right.bind (run row13231Orientation.signs 3 0xa5b7ba747543)) = box13231_15_gram39_run0 := by decide +kernel

private theorem box13231_15_gram39_run : box13231_15_gram23_right.bind (run row13231Orientation.signs 3 0xa5b7ba747543) = box13231_15_gram39_run0 :=
  box13231_15_gram39_run0_eq

private def box13231_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram39_run0 0 0 3 4 (50899150641365) false).map Grid.toRows)
private def box13231_15_gram39_left : Option (Grid 12) := box13231_15_gram39_leftRows.map Grid.ofRows
private theorem box13231_15_gram39_left_eq : splitChild? row13231Orientation.signs box13231_15_gram39_run0 0 0 3 4 (50899150641365) false = box13231_15_gram39_left := by decide +kernel

private def box13231_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram39_run0 0 0 3 4 (50899150641365) true).map Grid.toRows)
private def box13231_15_gram39_right : Option (Grid 12) := box13231_15_gram39_rightRows.map Grid.ofRows
private theorem box13231_15_gram39_right_eq : splitChild? row13231Orientation.signs box13231_15_gram39_run0 0 0 3 4 (50899150641365) true = box13231_15_gram39_right := by decide +kernel

private def box13231_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram39_left.bind (run row13231Orientation.signs 18 0x512050435384705454b37183a0737543814350439041b3a7a374a35454b3847384534031))).map Grid.toRows)
private def box13231_15_gram40_run0 : Option (Grid 12) := box13231_15_gram40_run0Rows.map Grid.ofRows
private theorem box13231_15_gram40_run0_eq : (box13231_15_gram39_left.bind (run row13231Orientation.signs 18 0x512050435384705454b37183a0737543814350439041b3a7a374a35454b3847384534031)) = box13231_15_gram40_run0 := by decide +kernel

private theorem box13231_15_gram40_run : box13231_15_gram39_left.bind (run row13231Orientation.signs 18 0x512050435384705454b37183a0737543814350439041b3a7a374a35454b3847384534031) = box13231_15_gram40_run0 :=
  box13231_15_gram40_run0_eq

private def box13231_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram40_run0 0 0 4 7 (-82698042254575) false).map Grid.toRows)
private def box13231_15_gram40_left : Option (Grid 12) := box13231_15_gram40_leftRows.map Grid.ofRows
private theorem box13231_15_gram40_left_eq : splitChild? row13231Orientation.signs box13231_15_gram40_run0 0 0 4 7 (-82698042254575) false = box13231_15_gram40_left := by decide +kernel

private def box13231_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram40_run0 0 0 4 7 (-82698042254575) true).map Grid.toRows)
private def box13231_15_gram40_right : Option (Grid 12) := box13231_15_gram40_rightRows.map Grid.ofRows
private theorem box13231_15_gram40_right_eq : splitChild? row13231Orientation.signs box13231_15_gram40_run0 0 0 4 7 (-82698042254575) true = box13231_15_gram40_right := by decide +kernel

private def box13231_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram40_left.bind (run row13231Orientation.signs 11 0x517451b4a974b174a9b7b3a7b1a7ba74b974a374a174))).map Grid.toRows)
private def box13231_15_gram41_run0 : Option (Grid 12) := box13231_15_gram41_run0Rows.map Grid.ofRows
private theorem box13231_15_gram41_run0_eq : (box13231_15_gram40_left.bind (run row13231Orientation.signs 11 0x517451b4a974b174a9b7b3a7b1a7ba74b974a374a174)) = box13231_15_gram41_run0 := by decide +kernel

private theorem box13231_15_gram41_run : box13231_15_gram40_left.bind (run row13231Orientation.signs 11 0x517451b4a974b174a9b7b3a7b1a7ba74b974a374a174) = box13231_15_gram41_run0 :=
  box13231_15_gram41_run0_eq

private def box13231_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram41_run0 0 0 3 4 (40387761297483) false).map Grid.toRows)
private def box13231_15_gram41_left : Option (Grid 12) := box13231_15_gram41_leftRows.map Grid.ofRows
private theorem box13231_15_gram41_left_eq : splitChild? row13231Orientation.signs box13231_15_gram41_run0 0 0 3 4 (40387761297483) false = box13231_15_gram41_left := by decide +kernel

private def box13231_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram41_run0 0 0 3 4 (40387761297483) true).map Grid.toRows)
private def box13231_15_gram41_right : Option (Grid 12) := box13231_15_gram41_rightRows.map Grid.ofRows
private theorem box13231_15_gram41_right_eq : splitChild? row13231Orientation.signs box13231_15_gram41_run0 0 0 3 4 (40387761297483) true = box13231_15_gram41_right := by decide +kernel

private def box13231_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram41_left.bind (run row13231Orientation.signs 32 0xa096607490437043605276a165a14071617060b9a5b7b0a790a6619493849184a15454b351838453b94375439043605276a1a07165a461949384538470435043407161a8a5b7a1b4b6a476a454b37183a87384537543b1439143814364a8b3a793845384a37454b38473845370434031))).map Grid.toRows)
private def box13231_15_gram42_run0 : Option (Grid 12) := box13231_15_gram42_run0Rows.map Grid.ofRows
private theorem box13231_15_gram42_run0_eq : (box13231_15_gram41_left.bind (run row13231Orientation.signs 32 0xa096607490437043605276a165a14071617060b9a5b7b0a790a6619493849184a15454b351838453b94375439043605276a1a07165a461949384538470435043407161a8a5b7a1b4b6a476a454b37183a87384537543b1439143814364a8b3a793845384a37454b38473845370434031)) = box13231_15_gram42_run0 := by decide +kernel

private def box13231_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram42_run0.bind (run row13231Orientation.signs 24 0xa096607490437043605276a165a14071617060b9a5b7b0a790a6619493849184a15454b351838453b943754390436052))).map Grid.toRows)
private def box13231_15_gram42_run32 : Option (Grid 12) := box13231_15_gram42_run32Rows.map Grid.ofRows
private theorem box13231_15_gram42_run32_eq : (box13231_15_gram42_run0.bind (run row13231Orientation.signs 24 0xa096607490437043605276a165a14071617060b9a5b7b0a790a6619493849184a15454b351838453b943754390436052)) = box13231_15_gram42_run32 := by decide +kernel

private theorem box13231_15_gram42_run : box13231_15_gram41_left.bind (run row13231Orientation.signs 56 0xa096607490437043605276a165a14071617060b9a5b7b0a790a6619493849184a15454b351838453b94375439043605276a1a07165a461949384538470435043407161a8a5b7a1b4b6a476a454b37183a87384537543b1439143814364a8b3a793845384a37454b38473845370434031) = box13231_15_gram42_run32 :=
  run_from_eq row13231Orientation.signs 32 24 0xa096607490437043605276a165a14071617060b9a5b7b0a790a6619493849184a15454b351838453b94375439043605276a1a07165a461949384538470435043407161a8a5b7a1b4b6a476a454b37183a87384537543b1439143814364a8b3a793845384a37454b38473845370434031 box13231_15_gram42_run0_eq (box13231_15_gram42_run32_eq)

def box13231_15_gram42 : Tree 12 := .close 56 0xa096607490437043605276a165a14071617060b9a5b7b0a790a6619493849184a15454b351838453b94375439043605276a1a07165a461949384538470435043407161a8a5b7a1b4b6a476a454b37183a87384537543b1439143814364a8b3a793845384a37454b38473845370434031
private theorem box13231_15_gram42_checked : box13231_15_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram42_run (by decide +kernel)

private def box13231_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram41_right.bind (run row13231Orientation.signs 32 0x4085809450a2a0529052a5b792a6a296a28592858254954375435043a0714250a5b7538454b37183a873754381439043504342b0b250b3a793845384a37454b38473b04370435043b0414031))).map Grid.toRows)
private def box13231_15_gram43_run0 : Option (Grid 12) := box13231_15_gram43_run0Rows.map Grid.ofRows
private theorem box13231_15_gram43_run0_eq : (box13231_15_gram41_right.bind (run row13231Orientation.signs 32 0x4085809450a2a0529052a5b792a6a296a28592858254954375435043a0714250a5b7538454b37183a873754381439043504342b0b250b3a793845384a37454b38473b04370435043b0414031)) = box13231_15_gram43_run0 := by decide +kernel

private def box13231_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram43_run0.bind (run row13231Orientation.signs 6 0x4085809450a2a0529052a5b7))).map Grid.toRows)
private def box13231_15_gram43_run32 : Option (Grid 12) := box13231_15_gram43_run32Rows.map Grid.ofRows
private theorem box13231_15_gram43_run32_eq : (box13231_15_gram43_run0.bind (run row13231Orientation.signs 6 0x4085809450a2a0529052a5b7)) = box13231_15_gram43_run32 := by decide +kernel

private theorem box13231_15_gram43_run : box13231_15_gram41_right.bind (run row13231Orientation.signs 38 0x4085809450a2a0529052a5b792a6a296a28592858254954375435043a0714250a5b7538454b37183a873754381439043504342b0b250b3a793845384a37454b38473b04370435043b0414031) = box13231_15_gram43_run32 :=
  run_from_eq row13231Orientation.signs 32 6 0x4085809450a2a0529052a5b792a6a296a28592858254954375435043a0714250a5b7538454b37183a873754381439043504342b0b250b3a793845384a37454b38473b04370435043b0414031 box13231_15_gram43_run0_eq (box13231_15_gram43_run32_eq)

def box13231_15_gram43 : Tree 12 := .close 38 0x4085809450a2a0529052a5b792a6a296a28592858254954375435043a0714250a5b7538454b37183a873754381439043504342b0b250b3a793845384a37454b38473b04370435043b0414031
private theorem box13231_15_gram43_checked : box13231_15_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram43_run (by decide +kernel)

def box13231_15_gram41 : Tree 12 := .split 11 0x517451b4a974b174a9b7b3a7b1a7ba74b974a374a174 3 4 (40387761297483) box13231_15_gram42 box13231_15_gram43
private theorem box13231_15_gram41_checked : box13231_15_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram41_run box13231_15_gram41_left_eq box13231_15_gram41_right_eq box13231_15_gram42_checked box13231_15_gram43_checked

private def box13231_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram40_right.bind (run row13231Orientation.signs 21 0x42512150538454b35183845350435384a97454b38143a9b7b3a75384ba74b974a3745174548384737543))).map Grid.toRows)
private def box13231_15_gram44_run0 : Option (Grid 12) := box13231_15_gram44_run0Rows.map Grid.ofRows
private theorem box13231_15_gram44_run0_eq : (box13231_15_gram40_right.bind (run row13231Orientation.signs 21 0x42512150538454b35183845350435384a97454b38143a9b7b3a75384ba74b974a3745174548384737543)) = box13231_15_gram44_run0 := by decide +kernel

private theorem box13231_15_gram44_run : box13231_15_gram40_right.bind (run row13231Orientation.signs 21 0x42512150538454b35183845350435384a97454b38143a9b7b3a75384ba74b974a3745174548384737543) = box13231_15_gram44_run0 :=
  box13231_15_gram44_run0_eq

private def box13231_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram44_run0 0 0 3 4 (40387761297483) false).map Grid.toRows)
private def box13231_15_gram44_left : Option (Grid 12) := box13231_15_gram44_leftRows.map Grid.ofRows
private theorem box13231_15_gram44_left_eq : splitChild? row13231Orientation.signs box13231_15_gram44_run0 0 0 3 4 (40387761297483) false = box13231_15_gram44_left := by decide +kernel

private def box13231_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram44_run0 0 0 3 4 (40387761297483) true).map Grid.toRows)
private def box13231_15_gram44_right : Option (Grid 12) := box13231_15_gram44_rightRows.map Grid.ofRows
private theorem box13231_15_gram44_right_eq : splitChild? row13231Orientation.signs box13231_15_gram44_run0 0 0 3 4 (40387761297483) true = box13231_15_gram44_right := by decide +kernel

private def box13231_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram44_left.bind (run row13231Orientation.signs 3 0x538453748473))).map Grid.toRows)
private def box13231_15_gram45_run0 : Option (Grid 12) := box13231_15_gram45_run0Rows.map Grid.ofRows
private theorem box13231_15_gram45_run0_eq : (box13231_15_gram44_left.bind (run row13231Orientation.signs 3 0x538453748473)) = box13231_15_gram45_run0 := by decide +kernel

private theorem box13231_15_gram45_run : box13231_15_gram44_left.bind (run row13231Orientation.signs 3 0x538453748473) = box13231_15_gram45_run0 :=
  box13231_15_gram45_run0_eq

def box13231_15_gram45 : Tree 12 := .close 3 0x538453748473
private theorem box13231_15_gram45_checked : box13231_15_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram45_run (by decide +kernel)

private def box13231_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram44_right.bind (run row13231Orientation.signs 15 0x92a6a28592858254825395434250a5b79384538454838473754350434031))).map Grid.toRows)
private def box13231_15_gram46_run0 : Option (Grid 12) := box13231_15_gram46_run0Rows.map Grid.ofRows
private theorem box13231_15_gram46_run0_eq : (box13231_15_gram44_right.bind (run row13231Orientation.signs 15 0x92a6a28592858254825395434250a5b79384538454838473754350434031)) = box13231_15_gram46_run0 := by decide +kernel

private theorem box13231_15_gram46_run : box13231_15_gram44_right.bind (run row13231Orientation.signs 15 0x92a6a28592858254825395434250a5b79384538454838473754350434031) = box13231_15_gram46_run0 :=
  box13231_15_gram46_run0_eq

def box13231_15_gram46 : Tree 12 := .close 15 0x92a6a28592858254825395434250a5b79384538454838473754350434031
private theorem box13231_15_gram46_checked : box13231_15_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram46_run (by decide +kernel)

def box13231_15_gram44 : Tree 12 := .split 21 0x42512150538454b35183845350435384a97454b38143a9b7b3a75384ba74b974a3745174548384737543 3 4 (40387761297483) box13231_15_gram45 box13231_15_gram46
private theorem box13231_15_gram44_checked : box13231_15_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram44_run box13231_15_gram44_left_eq box13231_15_gram44_right_eq box13231_15_gram45_checked box13231_15_gram46_checked

def box13231_15_gram40 : Tree 12 := .split 18 0x512050435384705454b37183a0737543814350439041b3a7a374a35454b3847384534031 4 7 (-82698042254575) box13231_15_gram41 box13231_15_gram44
private theorem box13231_15_gram40_checked : box13231_15_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram40_run box13231_15_gram40_left_eq box13231_15_gram40_right_eq box13231_15_gram41_checked box13231_15_gram44_checked

private def box13231_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram39_right.bind (run row13231Orientation.signs 6 0xb1a7a3b4b05454b390414031))).map Grid.toRows)
private def box13231_15_gram47_run0 : Option (Grid 12) := box13231_15_gram47_run0Rows.map Grid.ofRows
private theorem box13231_15_gram47_run0_eq : (box13231_15_gram39_right.bind (run row13231Orientation.signs 6 0xb1a7a3b4b05454b390414031)) = box13231_15_gram47_run0 := by decide +kernel

private theorem box13231_15_gram47_run : box13231_15_gram39_right.bind (run row13231Orientation.signs 6 0xb1a7a3b4b05454b390414031) = box13231_15_gram47_run0 :=
  box13231_15_gram47_run0_eq

private def box13231_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram47_run0 0 0 4 7 (-82698042254575) false).map Grid.toRows)
private def box13231_15_gram47_left : Option (Grid 12) := box13231_15_gram47_leftRows.map Grid.ofRows
private theorem box13231_15_gram47_left_eq : splitChild? row13231Orientation.signs box13231_15_gram47_run0 0 0 4 7 (-82698042254575) false = box13231_15_gram47_left := by decide +kernel

private def box13231_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram47_run0 0 0 4 7 (-82698042254575) true).map Grid.toRows)
private def box13231_15_gram47_right : Option (Grid 12) := box13231_15_gram47_rightRows.map Grid.ofRows
private theorem box13231_15_gram47_right_eq : splitChild? row13231Orientation.signs box13231_15_gram47_run0 0 0 4 7 (-82698042254575) true = box13231_15_gram47_right := by decide +kernel

private def box13231_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram47_left.bind (run row13231Orientation.signs 13 0xb9a4b6a4a97454b3a9b7b3a76497a0b4ba74b974a374b0748473))).map Grid.toRows)
private def box13231_15_gram48_run0 : Option (Grid 12) := box13231_15_gram48_run0Rows.map Grid.ofRows
private theorem box13231_15_gram48_run0_eq : (box13231_15_gram47_left.bind (run row13231Orientation.signs 13 0xb9a4b6a4a97454b3a9b7b3a76497a0b4ba74b974a374b0748473)) = box13231_15_gram48_run0 := by decide +kernel

private theorem box13231_15_gram48_run : box13231_15_gram47_left.bind (run row13231Orientation.signs 13 0xb9a4b6a4a97454b3a9b7b3a76497a0b4ba74b974a374b0748473) = box13231_15_gram48_run0 :=
  box13231_15_gram48_run0_eq

private def box13231_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram48_run0 0 0 3 4 (61410539985247) false).map Grid.toRows)
private def box13231_15_gram48_left : Option (Grid 12) := box13231_15_gram48_leftRows.map Grid.ofRows
private theorem box13231_15_gram48_left_eq : splitChild? row13231Orientation.signs box13231_15_gram48_run0 0 0 3 4 (61410539985247) false = box13231_15_gram48_left := by decide +kernel

private def box13231_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram48_run0 0 0 3 4 (61410539985247) true).map Grid.toRows)
private def box13231_15_gram48_right : Option (Grid 12) := box13231_15_gram48_rightRows.map Grid.ofRows
private theorem box13231_15_gram48_right_eq : splitChild? row13231Orientation.signs box13231_15_gram48_run0 0 0 3 4 (61410539985247) true = box13231_15_gram48_right := by decide +kernel

private def box13231_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram48_left.bind (run row13231Orientation.signs 32 0x42a7a29672b572a492b3b2a3b2534253324092a642a6a296a28554b392b3b253a52182a072a032a042502150a5b7a296538454b375435143504392b0b25051a8a5b790a6538454b3a873b0439043804350436052a07142b0b25060b964a8b3a7a1b4938453849084a374b174a074907454b384737543814371435143b04390438043704350434031))).map Grid.toRows)
private def box13231_15_gram49_run0 : Option (Grid 12) := box13231_15_gram49_run0Rows.map Grid.ofRows
private theorem box13231_15_gram49_run0_eq : (box13231_15_gram48_left.bind (run row13231Orientation.signs 32 0x42a7a29672b572a492b3b2a3b2534253324092a642a6a296a28554b392b3b253a52182a072a032a042502150a5b7a296538454b375435143504392b0b25051a8a5b790a6538454b3a873b0439043804350436052a07142b0b25060b964a8b3a7a1b4938453849084a374b174a074907454b384737543814371435143b04390438043704350434031)) = box13231_15_gram49_run0 := by decide +kernel

private def box13231_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram49_run0.bind (run row13231Orientation.signs 32 0x42a7a29672b572a492b3b2a3b2534253324092a642a6a296a28554b392b3b253a52182a072a032a042502150a5b7a296538454b375435143504392b0b25051a8a5b790a6538454b3))).map Grid.toRows)
private def box13231_15_gram49_run32 : Option (Grid 12) := box13231_15_gram49_run32Rows.map Grid.ofRows
private theorem box13231_15_gram49_run32_eq : (box13231_15_gram49_run0.bind (run row13231Orientation.signs 32 0x42a7a29672b572a492b3b2a3b2534253324092a642a6a296a28554b392b3b253a52182a072a032a042502150a5b7a296538454b375435143504392b0b25051a8a5b790a6538454b3)) = box13231_15_gram49_run32 := by decide +kernel

private def box13231_15_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram49_run32.bind (run row13231Orientation.signs 4 0x42a7a29672b572a4))).map Grid.toRows)
private def box13231_15_gram49_run64 : Option (Grid 12) := box13231_15_gram49_run64Rows.map Grid.ofRows
private theorem box13231_15_gram49_run64_eq : (box13231_15_gram49_run32.bind (run row13231Orientation.signs 4 0x42a7a29672b572a4)) = box13231_15_gram49_run64 := by decide +kernel

private theorem box13231_15_gram49_run : box13231_15_gram48_left.bind (run row13231Orientation.signs 68 0x42a7a29672b572a492b3b2a3b2534253324092a642a6a296a28554b392b3b253a52182a072a032a042502150a5b7a296538454b375435143504392b0b25051a8a5b790a6538454b3a873b0439043804350436052a07142b0b25060b964a8b3a7a1b4938453849084a374b174a074907454b384737543814371435143b04390438043704350434031) = box13231_15_gram49_run64 :=
  run_from_eq row13231Orientation.signs 32 36 0x42a7a29672b572a492b3b2a3b2534253324092a642a6a296a28554b392b3b253a52182a072a032a042502150a5b7a296538454b375435143504392b0b25051a8a5b790a6538454b3a873b0439043804350436052a07142b0b25060b964a8b3a7a1b4938453849084a374b174a074907454b384737543814371435143b04390438043704350434031 box13231_15_gram49_run0_eq (run_from_eq row13231Orientation.signs 32 4 0x42a7a29672b572a492b3b2a3b2534253324092a642a6a296a28554b392b3b253a52182a072a032a042502150a5b7a296538454b375435143504392b0b25051a8a5b790a6538454b3 box13231_15_gram49_run32_eq (box13231_15_gram49_run64_eq))

def box13231_15_gram49 : Tree 12 := .close 68 0x42a7a29672b572a492b3b2a3b2534253324092a642a6a296a28554b392b3b253a52182a072a032a042502150a5b7a296538454b375435143504392b0b25051a8a5b790a6538454b3a873b0439043804350436052a07142b0b25060b964a8b3a7a1b4938453849084a374b174a074907454b384737543814371435143b04390438043704350434031
private theorem box13231_15_gram49_checked : box13231_15_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram49_run (by decide +kernel)

private def box13231_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram48_right.bind (run row13231Orientation.signs 32 0xa352a532324042a7a29672b592b342b3b2a3b25372a172a032a0a29692b3b25332a0a29692b0b2504210a5b7b3a7a1b4a0b493849084a374b174b074a074907484737143b0438043704350434031))).map Grid.toRows)
private def box13231_15_gram50_run0 : Option (Grid 12) := box13231_15_gram50_run0Rows.map Grid.ofRows
private theorem box13231_15_gram50_run0_eq : (box13231_15_gram48_right.bind (run row13231Orientation.signs 32 0xa352a532324042a7a29672b592b342b3b2a3b25372a172a032a0a29692b3b25332a0a29692b0b2504210a5b7b3a7a1b4a0b493849084a374b174b074a074907484737143b0438043704350434031)) = box13231_15_gram50_run0 := by decide +kernel

private def box13231_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram50_run0.bind (run row13231Orientation.signs 7 0xa352a532324042a7a29672b592b3))).map Grid.toRows)
private def box13231_15_gram50_run32 : Option (Grid 12) := box13231_15_gram50_run32Rows.map Grid.ofRows
private theorem box13231_15_gram50_run32_eq : (box13231_15_gram50_run0.bind (run row13231Orientation.signs 7 0xa352a532324042a7a29672b592b3)) = box13231_15_gram50_run32 := by decide +kernel

private theorem box13231_15_gram50_run : box13231_15_gram48_right.bind (run row13231Orientation.signs 39 0xa352a532324042a7a29672b592b342b3b2a3b25372a172a032a0a29692b3b25332a0a29692b0b2504210a5b7b3a7a1b4a0b493849084a374b174b074a074907484737143b0438043704350434031) = box13231_15_gram50_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0xa352a532324042a7a29672b592b342b3b2a3b25372a172a032a0a29692b3b25332a0a29692b0b2504210a5b7b3a7a1b4a0b493849084a374b174b074a074907484737143b0438043704350434031 box13231_15_gram50_run0_eq (box13231_15_gram50_run32_eq)

def box13231_15_gram50 : Tree 12 := .close 39 0xa352a532324042a7a29672b592b342b3b2a3b25372a172a032a0a29692b3b25332a0a29692b0b2504210a5b7b3a7a1b4a0b493849084a374b174b074a074907484737143b0438043704350434031
private theorem box13231_15_gram50_checked : box13231_15_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram50_run (by decide +kernel)

def box13231_15_gram48 : Tree 12 := .split 13 0xb9a4b6a4a97454b3a9b7b3a76497a0b4ba74b974a374b0748473 3 4 (61410539985247) box13231_15_gram49 box13231_15_gram50
private theorem box13231_15_gram48_checked : box13231_15_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box13231_15_gram48_run box13231_15_gram48_left_eq box13231_15_gram48_right_eq box13231_15_gram49_checked box13231_15_gram50_checked

private def box13231_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram47_right.bind (run row13231Orientation.signs 9 0xb9a4a97454b3a9b7b3a7ba74b974a3748473))).map Grid.toRows)
private def box13231_15_gram51_run0 : Option (Grid 12) := box13231_15_gram51_run0Rows.map Grid.ofRows
private theorem box13231_15_gram51_run0_eq : (box13231_15_gram47_right.bind (run row13231Orientation.signs 9 0xb9a4a97454b3a9b7b3a7ba74b974a3748473)) = box13231_15_gram51_run0 := by decide +kernel

private theorem box13231_15_gram51_run : box13231_15_gram47_right.bind (run row13231Orientation.signs 9 0xb9a4a97454b3a9b7b3a7ba74b974a3748473) = box13231_15_gram51_run0 :=
  box13231_15_gram51_run0_eq

private def box13231_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram51_run0 0 0 3 4 (61410539985247) false).map Grid.toRows)
private def box13231_15_gram51_left : Option (Grid 12) := box13231_15_gram51_leftRows.map Grid.ofRows
private theorem box13231_15_gram51_left_eq : splitChild? row13231Orientation.signs box13231_15_gram51_run0 0 0 3 4 (61410539985247) false = box13231_15_gram51_left := by decide +kernel

private def box13231_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_15_gram51_run0 0 0 3 4 (61410539985247) true).map Grid.toRows)
private def box13231_15_gram51_right : Option (Grid 12) := box13231_15_gram51_rightRows.map Grid.ofRows
private theorem box13231_15_gram51_right_eq : splitChild? row13231Orientation.signs box13231_15_gram51_run0 0 0 3 4 (61410539985247) true = box13231_15_gram51_right := by decide +kernel

private def box13231_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram51_left.bind (run row13231Orientation.signs 30 0x312032b9219792a6a2857285938491748254718375438143b2504250a5b754b3a87384537543504342b0b250a5845384a37454b38473b04350434031))).map Grid.toRows)
private def box13231_15_gram52_run0 : Option (Grid 12) := box13231_15_gram52_run0Rows.map Grid.ofRows
private theorem box13231_15_gram52_run0_eq : (box13231_15_gram51_left.bind (run row13231Orientation.signs 30 0x312032b9219792a6a2857285938491748254718375438143b2504250a5b754b3a87384537543504342b0b250a5845384a37454b38473b04350434031)) = box13231_15_gram52_run0 := by decide +kernel

private theorem box13231_15_gram52_run : box13231_15_gram51_left.bind (run row13231Orientation.signs 30 0x312032b9219792a6a2857285938491748254718375438143b2504250a5b754b3a87384537543504342b0b250a5845384a37454b38473b04350434031) = box13231_15_gram52_run0 :=
  box13231_15_gram52_run0_eq

def box13231_15_gram52 : Tree 12 := .close 30 0x312032b9219792a6a2857285938491748254718375438143b2504250a5b754b3a87384537543504342b0b250a5845384a37454b38473b04350434031
private theorem box13231_15_gram52_checked : box13231_15_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box13231_15_gram52_run (by decide +kernel)

private def box13231_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram51_right.bind (run row13231Orientation.signs 32 0xa352a532324042a6a296a28592b3b25382a032a04250a296a0b454b3a8738043504392b042b0b250a5b7b3a7a5847584938453849084a374b074a074907454b38473b04390438043704350434031))).map Grid.toRows)
private def box13231_15_gram53_run0 : Option (Grid 12) := box13231_15_gram53_run0Rows.map Grid.ofRows
private theorem box13231_15_gram53_run0_eq : (box13231_15_gram51_right.bind (run row13231Orientation.signs 32 0xa352a532324042a6a296a28592b3b25382a032a04250a296a0b454b3a8738043504392b042b0b250a5b7b3a7a5847584938453849084a374b074a074907454b38473b04390438043704350434031)) = box13231_15_gram53_run0 := by decide +kernel

private def box13231_15_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_15_gram53_run0.bind (run row13231Orientation.signs 7 0xa352a532324042a6a296a28592b3))).map Grid.toRows)
private def box13231_15_gram53_run32 : Option (Grid 12) := box13231_15_gram53_run32Rows.map Grid.ofRows
private theorem box13231_15_gram53_run32_eq : (box13231_15_gram53_run0.bind (run row13231Orientation.signs 7 0xa352a532324042a6a296a28592b3)) = box13231_15_gram53_run32 := by decide +kernel

private theorem box13231_15_gram53_run : box13231_15_gram51_right.bind (run row13231Orientation.signs 39 0xa352a532324042a6a296a28592b3b25382a032a04250a296a0b454b3a8738043504392b042b0b250a5b7b3a7a5847584938453849084a374b074a074907454b38473b04390438043704350434031) = box13231_15_gram53_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0xa352a532324042a6a296a28592b3b25382a032a04250a296a0b454b3a8738043504392b042b0b250a5b7b3a7a5847584938453849084a374b074a074907454b38473b04390438043704350434031 box13231_15_gram53_run0_eq (box13231_15_gram53_run32_eq)

def box13231_15_gram53 : Tree 12 := .close 39 0xa352a532324042a6a296a28592b3b25382a032a04250a296a0b454b3a8738043504392b042b0b250a5b7b3a7a5847584938453849084a374b074a074907454b38473b04390438043704350434031
private theorem box13231_15_gram53_checked : box13231_15_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box13231_15_gram53_run (by decide +kernel)

def box13231_15_gram51 : Tree 12 := .split 9 0xb9a4a97454b3a9b7b3a7ba74b974a3748473 3 4 (61410539985247) box13231_15_gram52 box13231_15_gram53
private theorem box13231_15_gram51_checked : box13231_15_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram51_run box13231_15_gram51_left_eq box13231_15_gram51_right_eq box13231_15_gram52_checked box13231_15_gram53_checked

def box13231_15_gram47 : Tree 12 := .split 6 0xb1a7a3b4b05454b390414031 4 7 (-82698042254575) box13231_15_gram48 box13231_15_gram51
private theorem box13231_15_gram47_checked : box13231_15_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram47_run box13231_15_gram47_left_eq box13231_15_gram47_right_eq box13231_15_gram48_checked box13231_15_gram51_checked

def box13231_15_gram39 : Tree 12 := .split 3 0xa5b7ba747543 3 4 (50899150641365) box13231_15_gram40 box13231_15_gram47
theorem box13231_15_gram39_checked : box13231_15_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_15_gram39_run box13231_15_gram39_left_eq box13231_15_gram39_right_eq box13231_15_gram40_checked box13231_15_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
