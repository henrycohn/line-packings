module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30314_2_start : Option (Grid 12) := box30314_2_startRows.map Grid.ofRows
private theorem box30314_2_start_eq : (some (angleStart row30314Pattern row30314Cuts (204526754952379, 204896190859312))) = box30314_2_start := by decide +kernel

private theorem box30314_2_gram0_run : box30314_2_start.bind (run row30314Orientation.signs 0 0x0) = box30314_2_start :=
  run_from_zero row30314Orientation.signs 0 box30314_2_start

private def box30314_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_start 0 0 8 9 (110324860391599) false).map Grid.toRows)
private def box30314_2_gram0_left : Option (Grid 12) := box30314_2_gram0_leftRows.map Grid.ofRows
private theorem box30314_2_gram0_left_eq : splitChild? row30314Orientation.signs box30314_2_start 0 0 8 9 (110324860391599) false = box30314_2_gram0_left := by decide +kernel

private def box30314_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_start 0 0 8 9 (110324860391599) true).map Grid.toRows)
private def box30314_2_gram0_right : Option (Grid 12) := box30314_2_gram0_rightRows.map Grid.ofRows
private theorem box30314_2_gram0_right_eq : splitChild? row30314Orientation.signs box30314_2_start 0 0 8 9 (110324860391599) true = box30314_2_gram0_right := by decide +kernel

private def box30314_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_2_gram1_run0 : Option (Grid 12) := box30314_2_gram1_run0Rows.map Grid.ofRows
private theorem box30314_2_gram1_run0_eq : (box30314_2_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_2_gram1_run0 := by decide +kernel

private theorem box30314_2_gram1_run : box30314_2_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_2_gram1_run0 :=
  box30314_2_gram1_run0_eq

private def box30314_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram1_run0 0 0 9 10 (112690954108126) false).map Grid.toRows)
private def box30314_2_gram1_left : Option (Grid 12) := box30314_2_gram1_leftRows.map Grid.ofRows
private theorem box30314_2_gram1_left_eq : splitChild? row30314Orientation.signs box30314_2_gram1_run0 0 0 9 10 (112690954108126) false = box30314_2_gram1_left := by decide +kernel

private def box30314_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram1_run0 0 0 9 10 (112690954108126) true).map Grid.toRows)
private def box30314_2_gram1_right : Option (Grid 12) := box30314_2_gram1_rightRows.map Grid.ofRows
private theorem box30314_2_gram1_right_eq : splitChild? row30314Orientation.signs box30314_2_gram1_run0 0 0 9 10 (112690954108126) true = box30314_2_gram1_right := by decide +kernel

private def box30314_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram1_left.bind (run row30314Orientation.signs 5 0x75a921a991a5a29591a4))).map Grid.toRows)
private def box30314_2_gram2_run0 : Option (Grid 12) := box30314_2_gram2_run0Rows.map Grid.ofRows
private theorem box30314_2_gram2_run0_eq : (box30314_2_gram1_left.bind (run row30314Orientation.signs 5 0x75a921a991a5a29591a4)) = box30314_2_gram2_run0 := by decide +kernel

private theorem box30314_2_gram2_run : box30314_2_gram1_left.bind (run row30314Orientation.signs 5 0x75a921a991a5a29591a4) = box30314_2_gram2_run0 :=
  box30314_2_gram2_run0_eq

private def box30314_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram2_run0 0 0 8 9 (63039195157742) false).map Grid.toRows)
private def box30314_2_gram2_left : Option (Grid 12) := box30314_2_gram2_leftRows.map Grid.ofRows
private theorem box30314_2_gram2_left_eq : splitChild? row30314Orientation.signs box30314_2_gram2_run0 0 0 8 9 (63039195157742) false = box30314_2_gram2_left := by decide +kernel

private def box30314_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram2_run0 0 0 8 9 (63039195157742) true).map Grid.toRows)
private def box30314_2_gram2_right : Option (Grid 12) := box30314_2_gram2_rightRows.map Grid.ofRows
private theorem box30314_2_gram2_right_eq : splitChild? row30314Orientation.signs box30314_2_gram2_run0 0 0 8 9 (63039195157742) true = box30314_2_gram2_right := by decide +kernel

private def box30314_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram2_left.bind (run row30314Orientation.signs 32 0x82b6b2a686a4b294829464a264724251a29842982198a2b682b672a5928598b4ba948294b251425186a964b842b8b4985498219882b6b29698b4b194819496b28291b25142b986a9b498219882b6b296829598b4b1948194b25186a9b49898b4b19454b8b498))).map Grid.toRows)
private def box30314_2_gram3_run0 : Option (Grid 12) := box30314_2_gram3_run0Rows.map Grid.ofRows
private theorem box30314_2_gram3_run0_eq : (box30314_2_gram2_left.bind (run row30314Orientation.signs 32 0x82b6b2a686a4b294829464a264724251a29842982198a2b682b672a5928598b4ba948294b251425186a964b842b8b4985498219882b6b29698b4b194819496b28291b25142b986a9b498219882b6b296829598b4b1948194b25186a9b49898b4b19454b8b498)) = box30314_2_gram3_run0 := by decide +kernel

private def box30314_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram3_run0.bind (run row30314Orientation.signs 19 0x82b6b2a686a4b294829464a264724251a29842982198a2b682b672a5928598b4ba948294b251))).map Grid.toRows)
private def box30314_2_gram3_run32 : Option (Grid 12) := box30314_2_gram3_run32Rows.map Grid.ofRows
private theorem box30314_2_gram3_run32_eq : (box30314_2_gram3_run0.bind (run row30314Orientation.signs 19 0x82b6b2a686a4b294829464a264724251a29842982198a2b682b672a5928598b4ba948294b251)) = box30314_2_gram3_run32 := by decide +kernel

private theorem box30314_2_gram3_run : box30314_2_gram2_left.bind (run row30314Orientation.signs 51 0x82b6b2a686a4b294829464a264724251a29842982198a2b682b672a5928598b4ba948294b251425186a964b842b8b4985498219882b6b29698b4b194819496b28291b25142b986a9b498219882b6b296829598b4b1948194b25186a9b49898b4b19454b8b498) = box30314_2_gram3_run32 :=
  run_from_eq row30314Orientation.signs 32 19 0x82b6b2a686a4b294829464a264724251a29842982198a2b682b672a5928598b4ba948294b251425186a964b842b8b4985498219882b6b29698b4b194819496b28291b25142b986a9b498219882b6b296829598b4b1948194b25186a9b49898b4b19454b8b498 box30314_2_gram3_run0_eq (box30314_2_gram3_run32_eq)

def box30314_2_gram3 : Tree 12 := .close 51 0x82b6b2a686a4b294829464a264724251a29842982198a2b682b672a5928598b4ba948294b251425186a964b842b8b4985498219882b6b29698b4b194819496b28291b25142b986a9b498219882b6b296829598b4b1948194b25186a9b49898b4b19454b8b498
private theorem box30314_2_gram3_checked : box30314_2_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_2_gram3_run (by decide +kernel)

private def box30314_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram2_right.bind (run row30314Orientation.signs 1 0x8295))).map Grid.toRows)
private def box30314_2_gram4_run0 : Option (Grid 12) := box30314_2_gram4_run0Rows.map Grid.ofRows
private theorem box30314_2_gram4_run0_eq : (box30314_2_gram2_right.bind (run row30314Orientation.signs 1 0x8295)) = box30314_2_gram4_run0 := by decide +kernel

private theorem box30314_2_gram4_run : box30314_2_gram2_right.bind (run row30314Orientation.signs 1 0x8295) = box30314_2_gram4_run0 :=
  box30314_2_gram4_run0_eq

private def box30314_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram4_run0 0 0 9 10 (66588335732533) false).map Grid.toRows)
private def box30314_2_gram4_left : Option (Grid 12) := box30314_2_gram4_leftRows.map Grid.ofRows
private theorem box30314_2_gram4_left_eq : splitChild? row30314Orientation.signs box30314_2_gram4_run0 0 0 9 10 (66588335732533) false = box30314_2_gram4_left := by decide +kernel

private def box30314_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram4_run0 0 0 9 10 (66588335732533) true).map Grid.toRows)
private def box30314_2_gram4_right : Option (Grid 12) := box30314_2_gram4_rightRows.map Grid.ofRows
private theorem box30314_2_gram4_right_eq : splitChild? row30314Orientation.signs box30314_2_gram4_run0 0 0 9 10 (66588335732533) true = box30314_2_gram4_right := by decide +kernel

private def box30314_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4))).map Grid.toRows)
private def box30314_2_gram5_run0 : Option (Grid 12) := box30314_2_gram5_run0Rows.map Grid.ofRows
private theorem box30314_2_gram5_run0_eq : (box30314_2_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4)) = box30314_2_gram5_run0 := by decide +kernel

private theorem box30314_2_gram5_run : box30314_2_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4) = box30314_2_gram5_run0 :=
  box30314_2_gram5_run0_eq

def box30314_2_gram5 : Tree 12 := .close 2 0xa19591a4
private theorem box30314_2_gram5_checked : box30314_2_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_2_gram5_run (by decide +kernel)

private def box30314_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696a464b882a686a9))).map Grid.toRows)
private def box30314_2_gram6_run0 : Option (Grid 12) := box30314_2_gram6_run0Rows.map Grid.ofRows
private theorem box30314_2_gram6_run0_eq : (box30314_2_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696a464b882a686a9)) = box30314_2_gram6_run0 := by decide +kernel

private theorem box30314_2_gram6_run : box30314_2_gram4_right.bind (run row30314Orientation.signs 6 0x42b9b29696a464b882a686a9) = box30314_2_gram6_run0 :=
  box30314_2_gram6_run0_eq

private def box30314_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram6_run0 0 0 8 9 (86682027774670) false).map Grid.toRows)
private def box30314_2_gram6_left : Option (Grid 12) := box30314_2_gram6_leftRows.map Grid.ofRows
private theorem box30314_2_gram6_left_eq : splitChild? row30314Orientation.signs box30314_2_gram6_run0 0 0 8 9 (86682027774670) false = box30314_2_gram6_left := by decide +kernel

private def box30314_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram6_run0 0 0 8 9 (86682027774670) true).map Grid.toRows)
private def box30314_2_gram6_right : Option (Grid 12) := box30314_2_gram6_rightRows.map Grid.ofRows
private theorem box30314_2_gram6_right_eq : splitChild? row30314Orientation.signs box30314_2_gram6_run0 0 0 8 9 (86682027774670) true = box30314_2_gram6_right := by decide +kernel

private def box30314_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram6_left.bind (run row30314Orientation.signs 7 0xb194312054b8b498a39821988194))).map Grid.toRows)
private def box30314_2_gram7_run0 : Option (Grid 12) := box30314_2_gram7_run0Rows.map Grid.ofRows
private theorem box30314_2_gram7_run0_eq : (box30314_2_gram6_left.bind (run row30314Orientation.signs 7 0xb194312054b8b498a39821988194)) = box30314_2_gram7_run0 := by decide +kernel

private theorem box30314_2_gram7_run : box30314_2_gram6_left.bind (run row30314Orientation.signs 7 0xb194312054b8b498a39821988194) = box30314_2_gram7_run0 :=
  box30314_2_gram7_run0_eq

private def box30314_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram7_run0 0 0 9 10 (89639644920329) false).map Grid.toRows)
private def box30314_2_gram7_left : Option (Grid 12) := box30314_2_gram7_leftRows.map Grid.ofRows
private theorem box30314_2_gram7_left_eq : splitChild? row30314Orientation.signs box30314_2_gram7_run0 0 0 9 10 (89639644920329) false = box30314_2_gram7_left := by decide +kernel

private def box30314_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram7_run0 0 0 9 10 (89639644920329) true).map Grid.toRows)
private def box30314_2_gram7_right : Option (Grid 12) := box30314_2_gram7_rightRows.map Grid.ofRows
private theorem box30314_2_gram7_right_eq : splitChild? row30314Orientation.signs box30314_2_gram7_run0 0 0 9 10 (89639644920329) true = box30314_2_gram7_right := by decide +kernel

private def box30314_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram7_left.bind (run row30314Orientation.signs 12 0x82b6b2a6ba94b2948294a291425142a921a9a498a19591a4))).map Grid.toRows)
private def box30314_2_gram8_run0 : Option (Grid 12) := box30314_2_gram8_run0Rows.map Grid.ofRows
private theorem box30314_2_gram8_run0_eq : (box30314_2_gram7_left.bind (run row30314Orientation.signs 12 0x82b6b2a6ba94b2948294a291425142a921a9a498a19591a4)) = box30314_2_gram8_run0 := by decide +kernel

private theorem box30314_2_gram8_run : box30314_2_gram7_left.bind (run row30314Orientation.signs 12 0x82b6b2a6ba94b2948294a291425142a921a9a498a19591a4) = box30314_2_gram8_run0 :=
  box30314_2_gram8_run0_eq

def box30314_2_gram8 : Tree 12 := .close 12 0x82b6b2a6ba94b2948294a291425142a921a9a498a19591a4
private theorem box30314_2_gram8_checked : box30314_2_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_2_gram8_run (by decide +kernel)

private def box30314_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram7_right.bind (run row30314Orientation.signs 32 0x3120321031a93298219893a782b6b294b2636372a3b142513120321031a963a8219893a782b642a672a5b29482934251321042b986a975a964a954a931a9ba98a39893a7b29696a4))).map Grid.toRows)
private def box30314_2_gram9_run0 : Option (Grid 12) := box30314_2_gram9_run0Rows.map Grid.ofRows
private theorem box30314_2_gram9_run0_eq : (box30314_2_gram7_right.bind (run row30314Orientation.signs 32 0x3120321031a93298219893a782b6b294b2636372a3b142513120321031a963a8219893a782b642a672a5b29482934251321042b986a975a964a954a931a9ba98a39893a7b29696a4)) = box30314_2_gram9_run0 := by decide +kernel

private def box30314_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram9_run0.bind (run row30314Orientation.signs 4 0x3120321031a93298))).map Grid.toRows)
private def box30314_2_gram9_run32 : Option (Grid 12) := box30314_2_gram9_run32Rows.map Grid.ofRows
private theorem box30314_2_gram9_run32_eq : (box30314_2_gram9_run0.bind (run row30314Orientation.signs 4 0x3120321031a93298)) = box30314_2_gram9_run32 := by decide +kernel

private theorem box30314_2_gram9_run : box30314_2_gram7_right.bind (run row30314Orientation.signs 36 0x3120321031a93298219893a782b6b294b2636372a3b142513120321031a963a8219893a782b642a672a5b29482934251321042b986a975a964a954a931a9ba98a39893a7b29696a4) = box30314_2_gram9_run32 :=
  run_from_eq row30314Orientation.signs 32 4 0x3120321031a93298219893a782b6b294b2636372a3b142513120321031a963a8219893a782b642a672a5b29482934251321042b986a975a964a954a931a9ba98a39893a7b29696a4 box30314_2_gram9_run0_eq (box30314_2_gram9_run32_eq)

def box30314_2_gram9 : Tree 12 := .close 36 0x3120321031a93298219893a782b6b294b2636372a3b142513120321031a963a8219893a782b642a672a5b29482934251321042b986a975a964a954a931a9ba98a39893a7b29696a4
private theorem box30314_2_gram9_checked : box30314_2_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box30314_2_gram9_run (by decide +kernel)

def box30314_2_gram7 : Tree 12 := .split 7 0xb194312054b8b498a39821988194 9 10 (89639644920329) box30314_2_gram8 box30314_2_gram9
private theorem box30314_2_gram7_checked : box30314_2_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_2_gram7_run box30314_2_gram7_left_eq box30314_2_gram7_right_eq box30314_2_gram8_checked box30314_2_gram9_checked

private def box30314_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram6_right.bind (run row30314Orientation.signs 14 0x9281924142b8219882b6b2858294425142b986a954b8b49821988194))).map Grid.toRows)
private def box30314_2_gram10_run0 : Option (Grid 12) := box30314_2_gram10_run0Rows.map Grid.ofRows
private theorem box30314_2_gram10_run0_eq : (box30314_2_gram6_right.bind (run row30314Orientation.signs 14 0x9281924142b8219882b6b2858294425142b986a954b8b49821988194)) = box30314_2_gram10_run0 := by decide +kernel

private theorem box30314_2_gram10_run : box30314_2_gram6_right.bind (run row30314Orientation.signs 14 0x9281924142b8219882b6b2858294425142b986a954b8b49821988194) = box30314_2_gram10_run0 :=
  box30314_2_gram10_run0_eq

def box30314_2_gram10 : Tree 12 := .close 14 0x9281924142b8219882b6b2858294425142b986a954b8b49821988194
private theorem box30314_2_gram10_checked : box30314_2_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_2_gram10_run (by decide +kernel)

def box30314_2_gram6 : Tree 12 := .split 6 0x42b9b29696a464b882a686a9 8 9 (86682027774670) box30314_2_gram7 box30314_2_gram10
private theorem box30314_2_gram6_checked : box30314_2_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_2_gram6_run box30314_2_gram6_left_eq box30314_2_gram6_right_eq box30314_2_gram7_checked box30314_2_gram10_checked

def box30314_2_gram4 : Tree 12 := .split 1 0x8295 9 10 (66588335732533) box30314_2_gram5 box30314_2_gram6
private theorem box30314_2_gram4_checked : box30314_2_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_2_gram4_run box30314_2_gram4_left_eq box30314_2_gram4_right_eq box30314_2_gram5_checked box30314_2_gram6_checked

def box30314_2_gram2 : Tree 12 := .split 5 0x75a921a991a5a29591a4 8 9 (63039195157742) box30314_2_gram3 box30314_2_gram4
private theorem box30314_2_gram2_checked : box30314_2_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_2_gram2_run box30314_2_gram2_left_eq box30314_2_gram2_right_eq box30314_2_gram3_checked box30314_2_gram4_checked

private def box30314_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram1_right.bind (run row30314Orientation.signs 11 0x82a6b296a29696a442b964b8b29686a996a7a39791a4))).map Grid.toRows)
private def box30314_2_gram11_run0 : Option (Grid 12) := box30314_2_gram11_run0Rows.map Grid.ofRows
private theorem box30314_2_gram11_run0_eq : (box30314_2_gram1_right.bind (run row30314Orientation.signs 11 0x82a6b296a29696a442b964b8b29686a996a7a39791a4)) = box30314_2_gram11_run0 := by decide +kernel

private theorem box30314_2_gram11_run : box30314_2_gram1_right.bind (run row30314Orientation.signs 11 0x82a6b296a29696a442b964b8b29686a996a7a39791a4) = box30314_2_gram11_run0 :=
  box30314_2_gram11_run0_eq

private def box30314_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram11_run0 0 0 8 9 (63039195157742) false).map Grid.toRows)
private def box30314_2_gram11_left : Option (Grid 12) := box30314_2_gram11_leftRows.map Grid.ofRows
private theorem box30314_2_gram11_left_eq : splitChild? row30314Orientation.signs box30314_2_gram11_run0 0 0 8 9 (63039195157742) false = box30314_2_gram11_left := by decide +kernel

private def box30314_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram11_run0 0 0 8 9 (63039195157742) true).map Grid.toRows)
private def box30314_2_gram11_right : Option (Grid 12) := box30314_2_gram11_rightRows.map Grid.ofRows
private theorem box30314_2_gram11_right_eq : splitChild? row30314Orientation.signs box30314_2_gram11_run0 0 0 8 9 (63039195157742) true = box30314_2_gram11_right := by decide +kernel

private def box30314_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram11_left.bind (run row30314Orientation.signs 29 0x4321423021303120321031baba984398329893a78296a98598b4b1a421b3321043ba31ba21ba86a9ba98b498a398829598b4b1a4ba94b194b498))).map Grid.toRows)
private def box30314_2_gram12_run0 : Option (Grid 12) := box30314_2_gram12_run0Rows.map Grid.ofRows
private theorem box30314_2_gram12_run0_eq : (box30314_2_gram11_left.bind (run row30314Orientation.signs 29 0x4321423021303120321031baba984398329893a78296a98598b4b1a421b3321043ba31ba21ba86a9ba98b498a398829598b4b1a4ba94b194b498)) = box30314_2_gram12_run0 := by decide +kernel

private theorem box30314_2_gram12_run : box30314_2_gram11_left.bind (run row30314Orientation.signs 29 0x4321423021303120321031baba984398329893a78296a98598b4b1a421b3321043ba31ba21ba86a9ba98b498a398829598b4b1a4ba94b194b498) = box30314_2_gram12_run0 :=
  box30314_2_gram12_run0_eq

def box30314_2_gram12 : Tree 12 := .close 29 0x4321423021303120321031baba984398329893a78296a98598b4b1a421b3321043ba31ba21ba86a9ba98b498a398829598b4b1a4ba94b194b498
private theorem box30314_2_gram12_checked : box30314_2_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_2_gram12_run (by decide +kernel)

private def box30314_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram11_right.bind (run row30314Orientation.signs 21 0x706470636052405150212130329696a431ba65b864b863a893a7b1a4b19486a954b8ba98b498a398a985))).map Grid.toRows)
private def box30314_2_gram13_run0 : Option (Grid 12) := box30314_2_gram13_run0Rows.map Grid.ofRows
private theorem box30314_2_gram13_run0_eq : (box30314_2_gram11_right.bind (run row30314Orientation.signs 21 0x706470636052405150212130329696a431ba65b864b863a893a7b1a4b19486a954b8ba98b498a398a985)) = box30314_2_gram13_run0 := by decide +kernel

private theorem box30314_2_gram13_run : box30314_2_gram11_right.bind (run row30314Orientation.signs 21 0x706470636052405150212130329696a431ba65b864b863a893a7b1a4b19486a954b8ba98b498a398a985) = box30314_2_gram13_run0 :=
  box30314_2_gram13_run0_eq

def box30314_2_gram13 : Tree 12 := .close 21 0x706470636052405150212130329696a431ba65b864b863a893a7b1a4b19486a954b8ba98b498a398a985
private theorem box30314_2_gram13_checked : box30314_2_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_2_gram13_run (by decide +kernel)

def box30314_2_gram11 : Tree 12 := .split 11 0x82a6b296a29696a442b964b8b29686a996a7a39791a4 8 9 (63039195157742) box30314_2_gram12 box30314_2_gram13
private theorem box30314_2_gram11_checked : box30314_2_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_2_gram11_run box30314_2_gram11_left_eq box30314_2_gram11_right_eq box30314_2_gram12_checked box30314_2_gram13_checked

def box30314_2_gram1 : Tree 12 := .split 1 0xb498 9 10 (112690954108126) box30314_2_gram2 box30314_2_gram11
private theorem box30314_2_gram1_checked : box30314_2_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_2_gram1_run box30314_2_gram1_left_eq box30314_2_gram1_right_eq box30314_2_gram2_checked box30314_2_gram11_checked

private def box30314_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram0_right.bind (run row30314Orientation.signs 10 0x71a47195819486a97598a2958295a98591859184))).map Grid.toRows)
private def box30314_2_gram14_run0 : Option (Grid 12) := box30314_2_gram14_run0Rows.map Grid.ofRows
private theorem box30314_2_gram14_run0_eq : (box30314_2_gram0_right.bind (run row30314Orientation.signs 10 0x71a47195819486a97598a2958295a98591859184)) = box30314_2_gram14_run0 := by decide +kernel

private theorem box30314_2_gram14_run : box30314_2_gram0_right.bind (run row30314Orientation.signs 10 0x71a47195819486a97598a2958295a98591859184) = box30314_2_gram14_run0 :=
  box30314_2_gram14_run0_eq

private def box30314_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram14_run0 0 0 9 10 (80113139343894) false).map Grid.toRows)
private def box30314_2_gram14_left : Option (Grid 12) := box30314_2_gram14_leftRows.map Grid.ofRows
private theorem box30314_2_gram14_left_eq : splitChild? row30314Orientation.signs box30314_2_gram14_run0 0 0 9 10 (80113139343894) false = box30314_2_gram14_left := by decide +kernel

private def box30314_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_2_gram14_run0 0 0 9 10 (80113139343894) true).map Grid.toRows)
private def box30314_2_gram14_right : Option (Grid 12) := box30314_2_gram14_rightRows.map Grid.ofRows
private theorem box30314_2_gram14_right_eq : splitChild? row30314Orientation.signs box30314_2_gram14_run0 0 0 9 10 (80113139343894) true = box30314_2_gram14_right := by decide +kernel

private def box30314_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram14_left.bind (run row30314Orientation.signs 19 0x61a8618761a5819465a28152615298a187a1a951a251825171a921a982a691a5a295a19591a4))).map Grid.toRows)
private def box30314_2_gram15_run0 : Option (Grid 12) := box30314_2_gram15_run0Rows.map Grid.ofRows
private theorem box30314_2_gram15_run0_eq : (box30314_2_gram14_left.bind (run row30314Orientation.signs 19 0x61a8618761a5819465a28152615298a187a1a951a251825171a921a982a691a5a295a19591a4)) = box30314_2_gram15_run0 := by decide +kernel

private theorem box30314_2_gram15_run : box30314_2_gram14_left.bind (run row30314Orientation.signs 19 0x61a8618761a5819465a28152615298a187a1a951a251825171a921a982a691a5a295a19591a4) = box30314_2_gram15_run0 :=
  box30314_2_gram15_run0_eq

def box30314_2_gram15 : Tree 12 := .close 19 0x61a8618761a5819465a28152615298a187a1a951a251825171a921a982a691a5a295a19591a4
private theorem box30314_2_gram15_checked : box30314_2_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_2_gram15_run (by decide +kernel)

private def box30314_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_2_gram14_right.bind (run row30314Orientation.signs 21 0x932121303120218782b6b2967296329696b38793b293321063a831a8219893a782a6819486a9a39898a4))).map Grid.toRows)
private def box30314_2_gram16_run0 : Option (Grid 12) := box30314_2_gram16_run0Rows.map Grid.ofRows
private theorem box30314_2_gram16_run0_eq : (box30314_2_gram14_right.bind (run row30314Orientation.signs 21 0x932121303120218782b6b2967296329696b38793b293321063a831a8219893a782a6819486a9a39898a4)) = box30314_2_gram16_run0 := by decide +kernel

private theorem box30314_2_gram16_run : box30314_2_gram14_right.bind (run row30314Orientation.signs 21 0x932121303120218782b6b2967296329696b38793b293321063a831a8219893a782a6819486a9a39898a4) = box30314_2_gram16_run0 :=
  box30314_2_gram16_run0_eq

def box30314_2_gram16 : Tree 12 := .close 21 0x932121303120218782b6b2967296329696b38793b293321063a831a8219893a782a6819486a9a39898a4
private theorem box30314_2_gram16_checked : box30314_2_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_2_gram16_run (by decide +kernel)

def box30314_2_gram14 : Tree 12 := .split 10 0x71a47195819486a97598a2958295a98591859184 9 10 (80113139343894) box30314_2_gram15 box30314_2_gram16
private theorem box30314_2_gram14_checked : box30314_2_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_2_gram14_run box30314_2_gram14_left_eq box30314_2_gram14_right_eq box30314_2_gram15_checked box30314_2_gram16_checked

def box30314_2_gram0 : Tree 12 := .split 0 0x0 8 9 (110324860391599) box30314_2_gram1 box30314_2_gram14
private theorem box30314_2_gram0_checked : box30314_2_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_2_start = true :=
  Tree.checkToFrom_split_eq box30314_2_gram0_run box30314_2_gram0_left_eq box30314_2_gram0_right_eq box30314_2_gram1_checked box30314_2_gram14_checked

def box30314_2 : CoherenceTree 12 := .box box30314_2_gram0

theorem box30314_2_checked : box30314_2.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30314_2_gram0)
    box30314_2_start_eq box30314_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
