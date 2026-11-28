module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11394_6_start : Option (Grid 12) := box11394_6_startRows.map Grid.ofRows
private theorem box11394_6_start_eq : (some (angleStart row11394Pattern row11394Cuts (206004498580110, 206373934487043))) = box11394_6_start := by decide +kernel

private def box11394_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_start.bind (run row11394Orientation.signs 23 0xb580b4a951a7b084a1722130a4b9b4a940313270a4b9b4a94381a4b9b4a9a2b6b276a384a1848143a372b0724381))).map Grid.toRows)
private def box11394_6_gram0_run0 : Option (Grid 12) := box11394_6_gram0_run0Rows.map Grid.ofRows
private theorem box11394_6_gram0_run0_eq : (box11394_6_start.bind (run row11394Orientation.signs 23 0xb580b4a951a7b084a1722130a4b9b4a940313270a4b9b4a94381a4b9b4a9a2b6b276a384a1848143a372b0724381)) = box11394_6_gram0_run0 := by decide +kernel

private theorem box11394_6_gram0_run : box11394_6_start.bind (run row11394Orientation.signs 23 0xb580b4a951a7b084a1722130a4b9b4a940313270a4b9b4a94381a4b9b4a9a2b6b276a384a1848143a372b0724381) = box11394_6_gram0_run0 :=
  box11394_6_gram0_run0_eq

private def box11394_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram0_run0 0 0 5 11 (-98220975105290) false).map Grid.toRows)
private def box11394_6_gram0_left : Option (Grid 12) := box11394_6_gram0_leftRows.map Grid.ofRows
private theorem box11394_6_gram0_left_eq : splitChild? row11394Orientation.signs box11394_6_gram0_run0 0 0 5 11 (-98220975105290) false = box11394_6_gram0_left := by decide +kernel

private def box11394_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram0_run0 0 0 5 11 (-98220975105290) true).map Grid.toRows)
private def box11394_6_gram0_right : Option (Grid 12) := box11394_6_gram0_rightRows.map Grid.ofRows
private theorem box11394_6_gram0_right_eq : splitChild? row11394Orientation.signs box11394_6_gram0_run0 0 0 5 11 (-98220975105290) true = box11394_6_gram0_right := by decide +kernel

private def box11394_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154))).map Grid.toRows)
private def box11394_6_gram1_run0 : Option (Grid 12) := box11394_6_gram1_run0Rows.map Grid.ofRows
private theorem box11394_6_gram1_run0_eq : (box11394_6_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154)) = box11394_6_gram1_run0 := by decide +kernel

private theorem box11394_6_gram1_run : box11394_6_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154) = box11394_6_gram1_run0 :=
  box11394_6_gram1_run0_eq

private def box11394_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram1_run0 0 0 5 10 (84580435012273) false).map Grid.toRows)
private def box11394_6_gram1_left : Option (Grid 12) := box11394_6_gram1_leftRows.map Grid.ofRows
private theorem box11394_6_gram1_left_eq : splitChild? row11394Orientation.signs box11394_6_gram1_run0 0 0 5 10 (84580435012273) false = box11394_6_gram1_left := by decide +kernel

private def box11394_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram1_run0 0 0 5 10 (84580435012273) true).map Grid.toRows)
private def box11394_6_gram1_right : Option (Grid 12) := box11394_6_gram1_rightRows.map Grid.ofRows
private theorem box11394_6_gram1_right_eq : splitChild? row11394Orientation.signs box11394_6_gram1_run0 0 0 5 10 (84580435012273) true = box11394_6_gram1_right := by decide +kernel

private theorem box11394_6_gram2_run : box11394_6_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram1_left

private def box11394_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram1_left 0 0 5 11 (-137299408614946) false).map Grid.toRows)
private def box11394_6_gram2_left : Option (Grid 12) := box11394_6_gram2_leftRows.map Grid.ofRows
private theorem box11394_6_gram2_left_eq : splitChild? row11394Orientation.signs box11394_6_gram1_left 0 0 5 11 (-137299408614946) false = box11394_6_gram2_left := by decide +kernel

private def box11394_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram1_left 0 0 5 11 (-137299408614946) true).map Grid.toRows)
private def box11394_6_gram2_right : Option (Grid 12) := box11394_6_gram2_rightRows.map Grid.ofRows
private theorem box11394_6_gram2_right_eq : splitChild? row11394Orientation.signs box11394_6_gram1_left 0 0 5 11 (-137299408614946) true = box11394_6_gram2_right := by decide +kernel

private def box11394_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram2_left.bind (run row11394Orientation.signs 17 0x43a2a3724372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485))).map Grid.toRows)
private def box11394_6_gram3_run0 : Option (Grid 12) := box11394_6_gram3_run0Rows.map Grid.ofRows
private theorem box11394_6_gram3_run0_eq : (box11394_6_gram2_left.bind (run row11394Orientation.signs 17 0x43a2a3724372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485)) = box11394_6_gram3_run0 := by decide +kernel

private theorem box11394_6_gram3_run : box11394_6_gram2_left.bind (run row11394Orientation.signs 17 0x43a2a3724372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485) = box11394_6_gram3_run0 :=
  box11394_6_gram3_run0_eq

def box11394_6_gram3 : Tree 12 := .close 17 0x43a2a3724372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485
private theorem box11394_6_gram3_checked : box11394_6_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram3_run (by decide +kernel)

private def box11394_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram2_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_6_gram4_run0 : Option (Grid 12) := box11394_6_gram4_run0Rows.map Grid.ofRows
private theorem box11394_6_gram4_run0_eq : (box11394_6_gram2_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_6_gram4_run0 := by decide +kernel

private theorem box11394_6_gram4_run : box11394_6_gram2_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_6_gram4_run0 :=
  box11394_6_gram4_run0_eq

private def box11394_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram4_run0 0 0 5 10 (52322271549125) false).map Grid.toRows)
private def box11394_6_gram4_left : Option (Grid 12) := box11394_6_gram4_leftRows.map Grid.ofRows
private theorem box11394_6_gram4_left_eq : splitChild? row11394Orientation.signs box11394_6_gram4_run0 0 0 5 10 (52322271549125) false = box11394_6_gram4_left := by decide +kernel

private def box11394_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram4_run0 0 0 5 10 (52322271549125) true).map Grid.toRows)
private def box11394_6_gram4_right : Option (Grid 12) := box11394_6_gram4_rightRows.map Grid.ofRows
private theorem box11394_6_gram4_right_eq : splitChild? row11394Orientation.signs box11394_6_gram4_run0 0 0 5 10 (52322271549125) true = box11394_6_gram4_right := by decide +kernel

private theorem box11394_6_gram5_run : box11394_6_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram4_left

private def box11394_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram4_left 0 0 5 11 (-117760191860118) false).map Grid.toRows)
private def box11394_6_gram5_left : Option (Grid 12) := box11394_6_gram5_leftRows.map Grid.ofRows
private theorem box11394_6_gram5_left_eq : splitChild? row11394Orientation.signs box11394_6_gram4_left 0 0 5 11 (-117760191860118) false = box11394_6_gram5_left := by decide +kernel

private def box11394_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram4_left 0 0 5 11 (-117760191860118) true).map Grid.toRows)
private def box11394_6_gram5_right : Option (Grid 12) := box11394_6_gram5_rightRows.map Grid.ofRows
private theorem box11394_6_gram5_right_eq : splitChild? row11394Orientation.signs box11394_6_gram4_left 0 0 5 11 (-117760191860118) true = box11394_6_gram5_right := by decide +kernel

private def box11394_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram5_left.bind (run row11394Orientation.signs 22 0xa742743232414310a4b9b4a9a2b6b2a642a540a5a085a084a254a4b950b842a7a2b6b2a674b5a2b5a0b5b485))).map Grid.toRows)
private def box11394_6_gram6_run0 : Option (Grid 12) := box11394_6_gram6_run0Rows.map Grid.ofRows
private theorem box11394_6_gram6_run0_eq : (box11394_6_gram5_left.bind (run row11394Orientation.signs 22 0xa742743232414310a4b9b4a9a2b6b2a642a540a5a085a084a254a4b950b842a7a2b6b2a674b5a2b5a0b5b485)) = box11394_6_gram6_run0 := by decide +kernel

private theorem box11394_6_gram6_run : box11394_6_gram5_left.bind (run row11394Orientation.signs 22 0xa742743232414310a4b9b4a9a2b6b2a642a540a5a085a084a254a4b950b842a7a2b6b2a674b5a2b5a0b5b485) = box11394_6_gram6_run0 :=
  box11394_6_gram6_run0_eq

def box11394_6_gram6 : Tree 12 := .close 22 0xa742743232414310a4b9b4a9a2b6b2a642a540a5a085a084a254a4b950b842a7a2b6b2a674b5a2b5a0b5b485
private theorem box11394_6_gram6_checked : box11394_6_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram6_run (by decide +kernel)

private theorem box11394_6_gram7_run : box11394_6_gram5_right.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram5_right :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram5_right

private def box11394_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram5_right 0 0 5 10 (36193189817551) false).map Grid.toRows)
private def box11394_6_gram7_left : Option (Grid 12) := box11394_6_gram7_leftRows.map Grid.ofRows
private theorem box11394_6_gram7_left_eq : splitChild? row11394Orientation.signs box11394_6_gram5_right 0 0 5 10 (36193189817551) false = box11394_6_gram7_left := by decide +kernel

private def box11394_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram5_right 0 0 5 10 (36193189817551) true).map Grid.toRows)
private def box11394_6_gram7_right : Option (Grid 12) := box11394_6_gram7_rightRows.map Grid.ofRows
private theorem box11394_6_gram7_right_eq : splitChild? row11394Orientation.signs box11394_6_gram5_right 0 0 5 10 (36193189817551) true = box11394_6_gram7_right := by decide +kernel

private def box11394_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram7_left.bind (run row11394Orientation.signs 11 0x9654645295ba65ba64baa4b964b9b4a942a7a7b5a485))).map Grid.toRows)
private def box11394_6_gram8_run0 : Option (Grid 12) := box11394_6_gram8_run0Rows.map Grid.ofRows
private theorem box11394_6_gram8_run0_eq : (box11394_6_gram7_left.bind (run row11394Orientation.signs 11 0x9654645295ba65ba64baa4b964b9b4a942a7a7b5a485)) = box11394_6_gram8_run0 := by decide +kernel

private theorem box11394_6_gram8_run : box11394_6_gram7_left.bind (run row11394Orientation.signs 11 0x9654645295ba65ba64baa4b964b9b4a942a7a7b5a485) = box11394_6_gram8_run0 :=
  box11394_6_gram8_run0_eq

def box11394_6_gram8 : Tree 12 := .close 11 0x9654645295ba65ba64baa4b964b9b4a942a7a7b5a485
private theorem box11394_6_gram8_checked : box11394_6_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram8_run (by decide +kernel)

private def box11394_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram7_right.bind (run row11394Orientation.signs 15 0x9654649797b664757694645242a797b574b576a5b495647595ba65baa7b5))).map Grid.toRows)
private def box11394_6_gram9_run0 : Option (Grid 12) := box11394_6_gram9_run0Rows.map Grid.ofRows
private theorem box11394_6_gram9_run0_eq : (box11394_6_gram7_right.bind (run row11394Orientation.signs 15 0x9654649797b664757694645242a797b574b576a5b495647595ba65baa7b5)) = box11394_6_gram9_run0 := by decide +kernel

private theorem box11394_6_gram9_run : box11394_6_gram7_right.bind (run row11394Orientation.signs 15 0x9654649797b664757694645242a797b574b576a5b495647595ba65baa7b5) = box11394_6_gram9_run0 :=
  box11394_6_gram9_run0_eq

def box11394_6_gram9 : Tree 12 := .close 15 0x9654649797b664757694645242a797b574b576a5b495647595ba65baa7b5
private theorem box11394_6_gram9_checked : box11394_6_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram9_run (by decide +kernel)

def box11394_6_gram7 : Tree 12 := .split 0 0x0 5 10 (36193189817551) box11394_6_gram8 box11394_6_gram9
private theorem box11394_6_gram7_checked : box11394_6_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram7_run box11394_6_gram7_left_eq box11394_6_gram7_right_eq box11394_6_gram8_checked box11394_6_gram9_checked

def box11394_6_gram5 : Tree 12 := .split 0 0x0 5 11 (-117760191860118) box11394_6_gram6 box11394_6_gram7
private theorem box11394_6_gram5_checked : box11394_6_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram5_run box11394_6_gram5_left_eq box11394_6_gram5_right_eq box11394_6_gram6_checked box11394_6_gram7_checked

private def box11394_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram4_right.bind (run row11394Orientation.signs 32 0x2041403121304320321021b8b2a682a542a5b15481434031213043203210a4b9b4a921b842a751a7a2b6b2a682a5b154b172a172a4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475))).map Grid.toRows)
private def box11394_6_gram10_run0 : Option (Grid 12) := box11394_6_gram10_run0Rows.map Grid.ofRows
private theorem box11394_6_gram10_run0_eq : (box11394_6_gram4_right.bind (run row11394Orientation.signs 32 0x2041403121304320321021b8b2a682a542a5b15481434031213043203210a4b9b4a921b842a751a7a2b6b2a682a5b154b172a172a4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475)) = box11394_6_gram10_run0 := by decide +kernel

private def box11394_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram10_run0.bind (run row11394Orientation.signs 3 0x204140312130))).map Grid.toRows)
private def box11394_6_gram10_run32 : Option (Grid 12) := box11394_6_gram10_run32Rows.map Grid.ofRows
private theorem box11394_6_gram10_run32_eq : (box11394_6_gram10_run0.bind (run row11394Orientation.signs 3 0x204140312130)) = box11394_6_gram10_run32 := by decide +kernel

private theorem box11394_6_gram10_run : box11394_6_gram4_right.bind (run row11394Orientation.signs 35 0x2041403121304320321021b8b2a682a542a5b15481434031213043203210a4b9b4a921b842a751a7a2b6b2a682a5b154b172a172a4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475) = box11394_6_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 3 0x2041403121304320321021b8b2a682a542a5b15481434031213043203210a4b9b4a921b842a751a7a2b6b2a682a5b154b172a172a4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475 box11394_6_gram10_run0_eq (box11394_6_gram10_run32_eq)

def box11394_6_gram10 : Tree 12 := .close 35 0x2041403121304320321021b8b2a682a542a5b15481434031213043203210a4b9b4a921b842a751a7a2b6b2a682a5b154b172a172a4b9b4a951a7a2b6b2a6a2b5b4a5b1a5a475
private theorem box11394_6_gram10_checked : box11394_6_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram10_run (by decide +kernel)

def box11394_6_gram4 : Tree 12 := .split 1 0x74b5 5 10 (52322271549125) box11394_6_gram5 box11394_6_gram10
private theorem box11394_6_gram4_checked : box11394_6_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram4_run box11394_6_gram4_left_eq box11394_6_gram4_right_eq box11394_6_gram5_checked box11394_6_gram10_checked

def box11394_6_gram2 : Tree 12 := .split 0 0x0 5 11 (-137299408614946) box11394_6_gram3 box11394_6_gram4
private theorem box11394_6_gram2_checked : box11394_6_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram2_run box11394_6_gram2_left_eq box11394_6_gram2_right_eq box11394_6_gram3_checked box11394_6_gram4_checked

private def box11394_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram1_right.bind (run row11394Orientation.signs 17 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475))).map Grid.toRows)
private def box11394_6_gram11_run0 : Option (Grid 12) := box11394_6_gram11_run0Rows.map Grid.ofRows
private theorem box11394_6_gram11_run0_eq : (box11394_6_gram1_right.bind (run row11394Orientation.signs 17 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475)) = box11394_6_gram11_run0 := by decide +kernel

private theorem box11394_6_gram11_run : box11394_6_gram1_right.bind (run row11394Orientation.signs 17 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475) = box11394_6_gram11_run0 :=
  box11394_6_gram11_run0_eq

def box11394_6_gram11 : Tree 12 := .close 17 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475
private theorem box11394_6_gram11_checked : box11394_6_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram11_run (by decide +kernel)

def box11394_6_gram1 : Tree 12 := .split 4 0xa5b874b582b5b154 5 10 (84580435012273) box11394_6_gram2 box11394_6_gram11
private theorem box11394_6_gram1_checked : box11394_6_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram1_run box11394_6_gram1_left_eq box11394_6_gram1_right_eq box11394_6_gram2_checked box11394_6_gram11_checked

private theorem box11394_6_gram12_run : box11394_6_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram0_right

private def box11394_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram0_right 0 0 5 10 (98098493910228) false).map Grid.toRows)
private def box11394_6_gram12_left : Option (Grid 12) := box11394_6_gram12_leftRows.map Grid.ofRows
private theorem box11394_6_gram12_left_eq : splitChild? row11394Orientation.signs box11394_6_gram0_right 0 0 5 10 (98098493910228) false = box11394_6_gram12_left := by decide +kernel

private def box11394_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram0_right 0 0 5 10 (98098493910228) true).map Grid.toRows)
private def box11394_6_gram12_right : Option (Grid 12) := box11394_6_gram12_rightRows.map Grid.ofRows
private theorem box11394_6_gram12_right_eq : splitChild? row11394Orientation.signs box11394_6_gram0_right 0 0 5 10 (98098493910228) true = box11394_6_gram12_right := by decide +kernel

private theorem box11394_6_gram13_run : box11394_6_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram12_left

private def box11394_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram12_left 0 0 5 11 (-59142541595634) false).map Grid.toRows)
private def box11394_6_gram13_left : Option (Grid 12) := box11394_6_gram13_leftRows.map Grid.ofRows
private theorem box11394_6_gram13_left_eq : splitChild? row11394Orientation.signs box11394_6_gram12_left 0 0 5 11 (-59142541595634) false = box11394_6_gram13_left := by decide +kernel

private def box11394_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram12_left 0 0 5 11 (-59142541595634) true).map Grid.toRows)
private def box11394_6_gram13_right : Option (Grid 12) := box11394_6_gram13_rightRows.map Grid.ofRows
private theorem box11394_6_gram13_right_eq : splitChild? row11394Orientation.signs box11394_6_gram12_left 0 0 5 11 (-59142541595634) true = box11394_6_gram13_right := by decide +kernel

private theorem box11394_6_gram14_run : box11394_6_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram13_left

private def box11394_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram13_left 0 0 5 10 (59081300998103) false).map Grid.toRows)
private def box11394_6_gram14_left : Option (Grid 12) := box11394_6_gram14_leftRows.map Grid.ofRows
private theorem box11394_6_gram14_left_eq : splitChild? row11394Orientation.signs box11394_6_gram13_left 0 0 5 10 (59081300998103) false = box11394_6_gram14_left := by decide +kernel

private def box11394_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram13_left 0 0 5 10 (59081300998103) true).map Grid.toRows)
private def box11394_6_gram14_right : Option (Grid 12) := box11394_6_gram14_rightRows.map Grid.ofRows
private theorem box11394_6_gram14_right_eq : splitChild? row11394Orientation.signs box11394_6_gram13_left 0 0 5 10 (59081300998103) true = box11394_6_gram14_right := by decide +kernel

private theorem box11394_6_gram15_run : box11394_6_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram14_left

private def box11394_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram14_left 0 0 5 11 (-78681758350462) false).map Grid.toRows)
private def box11394_6_gram15_left : Option (Grid 12) := box11394_6_gram15_leftRows.map Grid.ofRows
private theorem box11394_6_gram15_left_eq : splitChild? row11394Orientation.signs box11394_6_gram14_left 0 0 5 11 (-78681758350462) false = box11394_6_gram15_left := by decide +kernel

private def box11394_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram14_left 0 0 5 11 (-78681758350462) true).map Grid.toRows)
private def box11394_6_gram15_right : Option (Grid 12) := box11394_6_gram15_rightRows.map Grid.ofRows
private theorem box11394_6_gram15_right_eq : splitChild? row11394Orientation.signs box11394_6_gram14_left 0 0 5 11 (-78681758350462) true = box11394_6_gram15_right := by decide +kernel

private def box11394_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5))).map Grid.toRows)
private def box11394_6_gram16_run0 : Option (Grid 12) := box11394_6_gram16_run0Rows.map Grid.ofRows
private theorem box11394_6_gram16_run0_eq : (box11394_6_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5)) = box11394_6_gram16_run0 := by decide +kernel

private theorem box11394_6_gram16_run : box11394_6_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5) = box11394_6_gram16_run0 :=
  box11394_6_gram16_run0_eq

private def box11394_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram16_run0 0 0 5 10 (39572704542040) false).map Grid.toRows)
private def box11394_6_gram16_left : Option (Grid 12) := box11394_6_gram16_leftRows.map Grid.ofRows
private theorem box11394_6_gram16_left_eq : splitChild? row11394Orientation.signs box11394_6_gram16_run0 0 0 5 10 (39572704542040) false = box11394_6_gram16_left := by decide +kernel

private def box11394_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram16_run0 0 0 5 10 (39572704542040) true).map Grid.toRows)
private def box11394_6_gram16_right : Option (Grid 12) := box11394_6_gram16_rightRows.map Grid.ofRows
private theorem box11394_6_gram16_right_eq : splitChild? row11394Orientation.signs box11394_6_gram16_run0 0 0 5 10 (39572704542040) true = box11394_6_gram16_right := by decide +kernel

private def box11394_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram16_left.bind (run row11394Orientation.signs 23 0x6498849698a586956594958498649564645295ba65ba64baa4b964b9b4a942a7a2b6b276a7b586a576a574a5a485))).map Grid.toRows)
private def box11394_6_gram17_run0 : Option (Grid 12) := box11394_6_gram17_run0Rows.map Grid.ofRows
private theorem box11394_6_gram17_run0_eq : (box11394_6_gram16_left.bind (run row11394Orientation.signs 23 0x6498849698a586956594958498649564645295ba65ba64baa4b964b9b4a942a7a2b6b276a7b586a576a574a5a485)) = box11394_6_gram17_run0 := by decide +kernel

private theorem box11394_6_gram17_run : box11394_6_gram16_left.bind (run row11394Orientation.signs 23 0x6498849698a586956594958498649564645295ba65ba64baa4b964b9b4a942a7a2b6b276a7b586a576a574a5a485) = box11394_6_gram17_run0 :=
  box11394_6_gram17_run0_eq

def box11394_6_gram17 : Tree 12 := .close 23 0x6498849698a586956594958498649564645295ba65ba64baa4b964b9b4a942a7a2b6b276a7b586a576a574a5a485
private theorem box11394_6_gram17_checked : box11394_6_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram17_run (by decide +kernel)

private def box11394_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram16_right.bind (run row11394Orientation.signs 18 0x7065769465949764645264ba64a742a76475a4b997b574b576a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_6_gram18_run0 : Option (Grid 12) := box11394_6_gram18_run0Rows.map Grid.ofRows
private theorem box11394_6_gram18_run0_eq : (box11394_6_gram16_right.bind (run row11394Orientation.signs 18 0x7065769465949764645264ba64a742a76475a4b997b574b576a5b495a26595ba65baa7b5)) = box11394_6_gram18_run0 := by decide +kernel

private theorem box11394_6_gram18_run : box11394_6_gram16_right.bind (run row11394Orientation.signs 18 0x7065769465949764645264ba64a742a76475a4b997b574b576a5b495a26595ba65baa7b5) = box11394_6_gram18_run0 :=
  box11394_6_gram18_run0_eq

def box11394_6_gram18 : Tree 12 := .close 18 0x7065769465949764645264ba64a742a76475a4b997b574b576a5b495a26595ba65baa7b5
private theorem box11394_6_gram18_checked : box11394_6_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram18_run (by decide +kernel)

def box11394_6_gram16 : Tree 12 := .split 2 0x65ba74b5 5 10 (39572704542040) box11394_6_gram17 box11394_6_gram18
private theorem box11394_6_gram16_checked : box11394_6_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram16_run box11394_6_gram16_left_eq box11394_6_gram16_right_eq box11394_6_gram17_checked box11394_6_gram18_checked

private def box11394_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba))).map Grid.toRows)
private def box11394_6_gram19_run0 : Option (Grid 12) := box11394_6_gram19_run0Rows.map Grid.ofRows
private theorem box11394_6_gram19_run0_eq : (box11394_6_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba)) = box11394_6_gram19_run0 := by decide +kernel

private theorem box11394_6_gram19_run : box11394_6_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba) = box11394_6_gram19_run0 :=
  box11394_6_gram19_run0_eq

private def box11394_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram19_run0 0 0 5 10 (39572704542040) false).map Grid.toRows)
private def box11394_6_gram19_left : Option (Grid 12) := box11394_6_gram19_leftRows.map Grid.ofRows
private theorem box11394_6_gram19_left_eq : splitChild? row11394Orientation.signs box11394_6_gram19_run0 0 0 5 10 (39572704542040) false = box11394_6_gram19_left := by decide +kernel

private def box11394_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram19_run0 0 0 5 10 (39572704542040) true).map Grid.toRows)
private def box11394_6_gram19_right : Option (Grid 12) := box11394_6_gram19_rightRows.map Grid.ofRows
private theorem box11394_6_gram19_right_eq : splitChild? row11394Orientation.signs box11394_6_gram19_run0 0 0 5 10 (39572704542040) true = box11394_6_gram19_right := by decide +kernel

private def box11394_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram19_left.bind (run row11394Orientation.signs 16 0x96849864645298ba86ba65ba64baa4b964b942b8b49898a6b8a598a586a582a5))).map Grid.toRows)
private def box11394_6_gram20_run0 : Option (Grid 12) := box11394_6_gram20_run0Rows.map Grid.ofRows
private theorem box11394_6_gram20_run0_eq : (box11394_6_gram19_left.bind (run row11394Orientation.signs 16 0x96849864645298ba86ba65ba64baa4b964b942b8b49898a6b8a598a586a582a5)) = box11394_6_gram20_run0 := by decide +kernel

private theorem box11394_6_gram20_run : box11394_6_gram19_left.bind (run row11394Orientation.signs 16 0x96849864645298ba86ba65ba64baa4b964b942b8b49898a6b8a598a586a582a5) = box11394_6_gram20_run0 :=
  box11394_6_gram20_run0_eq

def box11394_6_gram20 : Tree 12 := .close 16 0x96849864645298ba86ba65ba64baa4b964b942b8b49898a6b8a598a586a582a5
private theorem box11394_6_gram20_checked : box11394_6_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram20_run (by decide +kernel)

private def box11394_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram19_right.bind (run row11394Orientation.signs 22 0x829698a582a58295a26586946594986495649254645264baa4b942a774b564b598a586a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_6_gram21_run0 : Option (Grid 12) := box11394_6_gram21_run0Rows.map Grid.ofRows
private theorem box11394_6_gram21_run0_eq : (box11394_6_gram19_right.bind (run row11394Orientation.signs 22 0x829698a582a58295a26586946594986495649254645264baa4b942a774b564b598a586a5b495a26595ba65ba)) = box11394_6_gram21_run0 := by decide +kernel

private theorem box11394_6_gram21_run : box11394_6_gram19_right.bind (run row11394Orientation.signs 22 0x829698a582a58295a26586946594986495649254645264baa4b942a774b564b598a586a5b495a26595ba65ba) = box11394_6_gram21_run0 :=
  box11394_6_gram21_run0_eq

def box11394_6_gram21 : Tree 12 := .close 22 0x829698a582a58295a26586946594986495649254645264baa4b942a774b564b598a586a5b495a26595ba65ba
private theorem box11394_6_gram21_checked : box11394_6_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram21_run (by decide +kernel)

def box11394_6_gram19 : Tree 12 := .split 2 0x95ba65ba 5 10 (39572704542040) box11394_6_gram20 box11394_6_gram21
private theorem box11394_6_gram19_checked : box11394_6_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram19_run box11394_6_gram19_left_eq box11394_6_gram19_right_eq box11394_6_gram20_checked box11394_6_gram21_checked

def box11394_6_gram15 : Tree 12 := .split 0 0x0 5 11 (-78681758350462) box11394_6_gram16 box11394_6_gram19
private theorem box11394_6_gram15_checked : box11394_6_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram15_run box11394_6_gram15_left_eq box11394_6_gram15_right_eq box11394_6_gram16_checked box11394_6_gram19_checked

private def box11394_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram14_right.bind (run row11394Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11394_6_gram22_run0 : Option (Grid 12) := box11394_6_gram22_run0Rows.map Grid.ofRows
private theorem box11394_6_gram22_run0_eq : (box11394_6_gram14_right.bind (run row11394Orientation.signs 1 0x74a5)) = box11394_6_gram22_run0 := by decide +kernel

private theorem box11394_6_gram22_run : box11394_6_gram14_right.bind (run row11394Orientation.signs 1 0x74a5) = box11394_6_gram22_run0 :=
  box11394_6_gram22_run0_eq

private def box11394_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram22_run0 0 0 5 11 (-78681758350462) false).map Grid.toRows)
private def box11394_6_gram22_left : Option (Grid 12) := box11394_6_gram22_leftRows.map Grid.ofRows
private theorem box11394_6_gram22_left_eq : splitChild? row11394Orientation.signs box11394_6_gram22_run0 0 0 5 11 (-78681758350462) false = box11394_6_gram22_left := by decide +kernel

private def box11394_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram22_run0 0 0 5 11 (-78681758350462) true).map Grid.toRows)
private def box11394_6_gram22_right : Option (Grid 12) := box11394_6_gram22_rightRows.map Grid.ofRows
private theorem box11394_6_gram22_right_eq : splitChild? row11394Orientation.signs box11394_6_gram22_run0 0 0 5 11 (-78681758350462) true = box11394_6_gram22_right := by decide +kernel

private def box11394_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram22_left.bind (run row11394Orientation.signs 32 0xb4a9324140312130432042a7a2b6b285324140312130432042a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a4753241403121304320a2b674b5b2853241b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b5))).map Grid.toRows)
private def box11394_6_gram23_run0 : Option (Grid 12) := box11394_6_gram23_run0Rows.map Grid.ofRows
private theorem box11394_6_gram23_run0_eq : (box11394_6_gram22_left.bind (run row11394Orientation.signs 32 0xb4a9324140312130432042a7a2b6b285324140312130432042a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a4753241403121304320a2b674b5b2853241b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b5)) = box11394_6_gram23_run0 := by decide +kernel

private def box11394_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram23_run0.bind (run row11394Orientation.signs 19 0xb4a9324140312130432042a7a2b6b285324140312130432042a782a5a4753241403121304320))).map Grid.toRows)
private def box11394_6_gram23_run32 : Option (Grid 12) := box11394_6_gram23_run32Rows.map Grid.ofRows
private theorem box11394_6_gram23_run32_eq : (box11394_6_gram23_run0.bind (run row11394Orientation.signs 19 0xb4a9324140312130432042a7a2b6b285324140312130432042a782a5a4753241403121304320)) = box11394_6_gram23_run32 := by decide +kernel

private theorem box11394_6_gram23_run : box11394_6_gram22_left.bind (run row11394Orientation.signs 51 0xb4a9324140312130432042a7a2b6b285324140312130432042a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a4753241403121304320a2b674b5b2853241b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b5) = box11394_6_gram23_run32 :=
  run_from_eq row11394Orientation.signs 32 19 0xb4a9324140312130432042a7a2b6b285324140312130432042a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a4753241403121304320a2b674b5b2853241b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b5 box11394_6_gram23_run0_eq (box11394_6_gram23_run32_eq)

private def box11394_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram23_run32 0 0 5 10 (78589897454165) false).map Grid.toRows)
private def box11394_6_gram23_left : Option (Grid 12) := box11394_6_gram23_leftRows.map Grid.ofRows
private theorem box11394_6_gram23_left_eq : splitChild? row11394Orientation.signs box11394_6_gram23_run32 0 0 5 10 (78589897454165) false = box11394_6_gram23_left := by decide +kernel

private def box11394_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram23_run32 0 0 5 10 (78589897454165) true).map Grid.toRows)
private def box11394_6_gram23_right : Option (Grid 12) := box11394_6_gram23_rightRows.map Grid.ofRows
private theorem box11394_6_gram23_right_eq : splitChild? row11394Orientation.signs box11394_6_gram23_run32 0 0 5 10 (78589897454165) true = box11394_6_gram23_right := by decide +kernel

private def box11394_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram23_left.bind (run row11394Orientation.signs 32 0xb496b47564757465769465946452421064ba97b66475769464524031213043204210324140312130432042a7a29674b592543241403121304320b4a942a7a2b692b697b576a5b285a4756475324140312130432095ba65ba42a7a7b574b5b8a574a582a53241403121304320))).map Grid.toRows)
private def box11394_6_gram24_run0 : Option (Grid 12) := box11394_6_gram24_run0Rows.map Grid.ofRows
private theorem box11394_6_gram24_run0_eq : (box11394_6_gram23_left.bind (run row11394Orientation.signs 32 0xb496b47564757465769465946452421064ba97b66475769464524031213043204210324140312130432042a7a29674b592543241403121304320b4a942a7a2b692b697b576a5b285a4756475324140312130432095ba65ba42a7a7b574b5b8a574a582a53241403121304320)) = box11394_6_gram24_run0 := by decide +kernel

private def box11394_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram24_run0.bind (run row11394Orientation.signs 22 0xb496b47564757465769465946452421064ba97b66475769464524031213043204210324140312130432042a7))).map Grid.toRows)
private def box11394_6_gram24_run32 : Option (Grid 12) := box11394_6_gram24_run32Rows.map Grid.ofRows
private theorem box11394_6_gram24_run32_eq : (box11394_6_gram24_run0.bind (run row11394Orientation.signs 22 0xb496b47564757465769465946452421064ba97b66475769464524031213043204210324140312130432042a7)) = box11394_6_gram24_run32 := by decide +kernel

private theorem box11394_6_gram24_run : box11394_6_gram23_left.bind (run row11394Orientation.signs 54 0xb496b47564757465769465946452421064ba97b66475769464524031213043204210324140312130432042a7a29674b592543241403121304320b4a942a7a2b692b697b576a5b285a4756475324140312130432095ba65ba42a7a7b574b5b8a574a582a53241403121304320) = box11394_6_gram24_run32 :=
  run_from_eq row11394Orientation.signs 32 22 0xb496b47564757465769465946452421064ba97b66475769464524031213043204210324140312130432042a7a29674b592543241403121304320b4a942a7a2b692b697b576a5b285a4756475324140312130432095ba65ba42a7a7b574b5b8a574a582a53241403121304320 box11394_6_gram24_run0_eq (box11394_6_gram24_run32_eq)

def box11394_6_gram24 : Tree 12 := .close 54 0xb496b47564757465769465946452421064ba97b66475769464524031213043204210324140312130432042a7a29674b592543241403121304320b4a942a7a2b692b697b576a5b285a4756475324140312130432095ba65ba42a7a7b574b5b8a574a582a53241403121304320
private theorem box11394_6_gram24_checked : box11394_6_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram24_run (by decide +kernel)

private def box11394_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram23_right.bind (run row11394Orientation.signs 32 0xb18686a561a5619551b486a4b19461948143b182b172a1726172b4526452915261528271872121304320321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b587a5b4a582a5b1a5a4759254b1548143))).map Grid.toRows)
private def box11394_6_gram25_run0 : Option (Grid 12) := box11394_6_gram25_run0Rows.map Grid.ofRows
private theorem box11394_6_gram25_run0_eq : (box11394_6_gram23_right.bind (run row11394Orientation.signs 32 0xb18686a561a5619551b486a4b19461948143b182b172a1726172b4526452915261528271872121304320321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b587a5b4a582a5b1a5a4759254b1548143)) = box11394_6_gram25_run0 := by decide +kernel

private def box11394_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram25_run0.bind (run row11394Orientation.signs 12 0xb18686a561a5619551b486a4b19461948143b182b172a172))).map Grid.toRows)
private def box11394_6_gram25_run32 : Option (Grid 12) := box11394_6_gram25_run32Rows.map Grid.ofRows
private theorem box11394_6_gram25_run32_eq : (box11394_6_gram25_run0.bind (run row11394Orientation.signs 12 0xb18686a561a5619551b486a4b19461948143b182b172a172)) = box11394_6_gram25_run32 := by decide +kernel

private theorem box11394_6_gram25_run : box11394_6_gram23_right.bind (run row11394Orientation.signs 44 0xb18686a561a5619551b486a4b19461948143b182b172a1726172b4526452915261528271872121304320321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b587a5b4a582a5b1a5a4759254b1548143) = box11394_6_gram25_run32 :=
  run_from_eq row11394Orientation.signs 32 12 0xb18686a561a5619551b486a4b19461948143b182b172a1726172b4526452915261528271872121304320321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b587a5b4a582a5b1a5a4759254b1548143 box11394_6_gram25_run0_eq (box11394_6_gram25_run32_eq)

def box11394_6_gram25 : Tree 12 := .close 44 0xb18686a561a5619551b486a4b19461948143b182b172a1726172b4526452915261528271872121304320321095ba65ba64ba92baa4b9b4a964a921b842a751a7a2b692b6b2a6a2b587a5b4a582a5b1a5a4759254b1548143
private theorem box11394_6_gram25_checked : box11394_6_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram25_run (by decide +kernel)

def box11394_6_gram23 : Tree 12 := .split 51 0xb4a9324140312130432042a7a2b6b285324140312130432042a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a4753241403121304320a2b674b5b2853241b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b5 5 10 (78589897454165) box11394_6_gram24 box11394_6_gram25
private theorem box11394_6_gram23_checked : box11394_6_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram23_run box11394_6_gram23_left_eq box11394_6_gram23_right_eq box11394_6_gram24_checked box11394_6_gram25_checked

private def box11394_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5))).map Grid.toRows)
private def box11394_6_gram26_run0 : Option (Grid 12) := box11394_6_gram26_run0Rows.map Grid.ofRows
private theorem box11394_6_gram26_run0_eq : (box11394_6_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5)) = box11394_6_gram26_run0 := by decide +kernel

private theorem box11394_6_gram26_run : box11394_6_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5) = box11394_6_gram26_run0 :=
  box11394_6_gram26_run0_eq

private def box11394_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram26_run0 0 0 5 10 (78589897454165) false).map Grid.toRows)
private def box11394_6_gram26_left : Option (Grid 12) := box11394_6_gram26_leftRows.map Grid.ofRows
private theorem box11394_6_gram26_left_eq : splitChild? row11394Orientation.signs box11394_6_gram26_run0 0 0 5 10 (78589897454165) false = box11394_6_gram26_left := by decide +kernel

private def box11394_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram26_run0 0 0 5 10 (78589897454165) true).map Grid.toRows)
private def box11394_6_gram26_right : Option (Grid 12) := box11394_6_gram26_rightRows.map Grid.ofRows
private theorem box11394_6_gram26_right_eq : splitChild? row11394Orientation.signs box11394_6_gram26_run0 0 0 5 10 (78589897454165) true = box11394_6_gram26_right := by decide +kernel

private def box11394_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram26_left.bind (run row11394Orientation.signs 19 0x965292baa2b9b2a992b8b296a2969285925442b8b27698b576a582a5b495a26595ba65bab8a5))).map Grid.toRows)
private def box11394_6_gram27_run0 : Option (Grid 12) := box11394_6_gram27_run0Rows.map Grid.ofRows
private theorem box11394_6_gram27_run0_eq : (box11394_6_gram26_left.bind (run row11394Orientation.signs 19 0x965292baa2b9b2a992b8b296a2969285925442b8b27698b576a582a5b495a26595ba65bab8a5)) = box11394_6_gram27_run0 := by decide +kernel

private theorem box11394_6_gram27_run : box11394_6_gram26_left.bind (run row11394Orientation.signs 19 0x965292baa2b9b2a992b8b296a2969285925442b8b27698b576a582a5b495a26595ba65bab8a5) = box11394_6_gram27_run0 :=
  box11394_6_gram27_run0_eq

def box11394_6_gram27 : Tree 12 := .close 19 0x965292baa2b9b2a992b8b296a2969285925442b8b27698b576a582a5b495a26595ba65bab8a5
private theorem box11394_6_gram27_checked : box11394_6_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram27_run (by decide +kernel)

private def box11394_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram26_right.bind (run row11394Orientation.signs 26 0x72a9a29692869285986282a5925442b892b6a296b28682a5925442b8a2b692b6b28698b597b586a595ba65bab4a9b8a582a5a475))).map Grid.toRows)
private def box11394_6_gram28_run0 : Option (Grid 12) := box11394_6_gram28_run0Rows.map Grid.ofRows
private theorem box11394_6_gram28_run0_eq : (box11394_6_gram26_right.bind (run row11394Orientation.signs 26 0x72a9a29692869285986282a5925442b892b6a296b28682a5925442b8a2b692b6b28698b597b586a595ba65bab4a9b8a582a5a475)) = box11394_6_gram28_run0 := by decide +kernel

private theorem box11394_6_gram28_run : box11394_6_gram26_right.bind (run row11394Orientation.signs 26 0x72a9a29692869285986282a5925442b892b6a296b28682a5925442b8a2b692b6b28698b597b586a595ba65bab4a9b8a582a5a475) = box11394_6_gram28_run0 :=
  box11394_6_gram28_run0_eq

def box11394_6_gram28 : Tree 12 := .close 26 0x72a9a29692869285986282a5925442b892b6a296b28682a5925442b8a2b692b6b28698b597b586a595ba65bab4a9b8a582a5a475
private theorem box11394_6_gram28_checked : box11394_6_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram28_run (by decide +kernel)

def box11394_6_gram26 : Tree 12 := .split 2 0x74b582b5 5 10 (78589897454165) box11394_6_gram27 box11394_6_gram28
private theorem box11394_6_gram26_checked : box11394_6_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram26_run box11394_6_gram26_left_eq box11394_6_gram26_right_eq box11394_6_gram27_checked box11394_6_gram28_checked

def box11394_6_gram22 : Tree 12 := .split 1 0x74a5 5 11 (-78681758350462) box11394_6_gram23 box11394_6_gram26
private theorem box11394_6_gram22_checked : box11394_6_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram22_run box11394_6_gram22_left_eq box11394_6_gram22_right_eq box11394_6_gram23_checked box11394_6_gram26_checked

def box11394_6_gram14 : Tree 12 := .split 0 0x0 5 10 (59081300998103) box11394_6_gram15 box11394_6_gram22
private theorem box11394_6_gram14_checked : box11394_6_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram14_run box11394_6_gram14_left_eq box11394_6_gram14_right_eq box11394_6_gram15_checked box11394_6_gram22_checked

private theorem box11394_6_gram29_run : box11394_6_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram13_right

private def box11394_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram13_right 0 0 5 10 (59081300998103) false).map Grid.toRows)
private def box11394_6_gram29_left : Option (Grid 12) := box11394_6_gram29_leftRows.map Grid.ofRows
private theorem box11394_6_gram29_left_eq : splitChild? row11394Orientation.signs box11394_6_gram13_right 0 0 5 10 (59081300998103) false = box11394_6_gram29_left := by decide +kernel

private def box11394_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram13_right 0 0 5 10 (59081300998103) true).map Grid.toRows)
private def box11394_6_gram29_right : Option (Grid 12) := box11394_6_gram29_rightRows.map Grid.ofRows
private theorem box11394_6_gram29_right_eq : splitChild? row11394Orientation.signs box11394_6_gram13_right 0 0 5 10 (59081300998103) true = box11394_6_gram29_right := by decide +kernel

private def box11394_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram29_left.bind (run row11394Orientation.signs 32 0x92baa4b9b4986098a2b698a686a5b2a5905465a250626098a2b6b2a590545062a2b6b2a5a2b6b2a5a2b692a6b2a5a2b6b2a5a2b6b276b2a5a27676b997b595b4b49898a698b586a576a5908595ba65ba))).map Grid.toRows)
private def box11394_6_gram30_run0 : Option (Grid 12) := box11394_6_gram30_run0Rows.map Grid.ofRows
private theorem box11394_6_gram30_run0_eq : (box11394_6_gram29_left.bind (run row11394Orientation.signs 32 0x92baa4b9b4986098a2b698a686a5b2a5905465a250626098a2b6b2a590545062a2b6b2a5a2b6b2a5a2b692a6b2a5a2b6b2a5a2b6b276b2a5a27676b997b595b4b49898a698b586a576a5908595ba65ba)) = box11394_6_gram30_run0 := by decide +kernel

private def box11394_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram30_run0.bind (run row11394Orientation.signs 8 0x92baa4b9b4986098a2b698a686a5b2a5))).map Grid.toRows)
private def box11394_6_gram30_run32 : Option (Grid 12) := box11394_6_gram30_run32Rows.map Grid.ofRows
private theorem box11394_6_gram30_run32_eq : (box11394_6_gram30_run0.bind (run row11394Orientation.signs 8 0x92baa4b9b4986098a2b698a686a5b2a5)) = box11394_6_gram30_run32 := by decide +kernel

private theorem box11394_6_gram30_run : box11394_6_gram29_left.bind (run row11394Orientation.signs 40 0x92baa4b9b4986098a2b698a686a5b2a5905465a250626098a2b6b2a590545062a2b6b2a5a2b6b2a5a2b692a6b2a5a2b6b2a5a2b6b276b2a5a27676b997b595b4b49898a698b586a576a5908595ba65ba) = box11394_6_gram30_run32 :=
  run_from_eq row11394Orientation.signs 32 8 0x92baa4b9b4986098a2b698a686a5b2a5905465a250626098a2b6b2a590545062a2b6b2a5a2b6b2a5a2b692a6b2a5a2b6b2a5a2b6b276b2a5a27676b997b595b4b49898a698b586a576a5908595ba65ba box11394_6_gram30_run0_eq (box11394_6_gram30_run32_eq)

private def box11394_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram30_run32 0 0 5 11 (-39603324840806) false).map Grid.toRows)
private def box11394_6_gram30_left : Option (Grid 12) := box11394_6_gram30_leftRows.map Grid.ofRows
private theorem box11394_6_gram30_left_eq : splitChild? row11394Orientation.signs box11394_6_gram30_run32 0 0 5 11 (-39603324840806) false = box11394_6_gram30_left := by decide +kernel

private def box11394_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram30_run32 0 0 5 11 (-39603324840806) true).map Grid.toRows)
private def box11394_6_gram30_right : Option (Grid 12) := box11394_6_gram30_rightRows.map Grid.ofRows
private theorem box11394_6_gram30_right_eq : splitChild? row11394Orientation.signs box11394_6_gram30_run32 0 0 5 11 (-39603324840806) true = box11394_6_gram30_right := by decide +kernel

private def box11394_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram30_left.bind (run row11394Orientation.signs 32 0x9254958092ba42a7b2a6a2967296927697b574b5986492549054506264524031432095ba64ba76b9a4b964b9b4a9609842a7a2b697b5a4b574b5b2a595b4905465a25062))).map Grid.toRows)
private def box11394_6_gram31_run0 : Option (Grid 12) := box11394_6_gram31_run0Rows.map Grid.ofRows
private theorem box11394_6_gram31_run0_eq : (box11394_6_gram30_left.bind (run row11394Orientation.signs 32 0x9254958092ba42a7b2a6a2967296927697b574b5986492549054506264524031432095ba64ba76b9a4b964b9b4a9609842a7a2b697b5a4b574b5b2a595b4905465a25062)) = box11394_6_gram31_run0 := by decide +kernel

private def box11394_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram31_run0.bind (run row11394Orientation.signs 2 0x92549580))).map Grid.toRows)
private def box11394_6_gram31_run32 : Option (Grid 12) := box11394_6_gram31_run32Rows.map Grid.ofRows
private theorem box11394_6_gram31_run32_eq : (box11394_6_gram31_run0.bind (run row11394Orientation.signs 2 0x92549580)) = box11394_6_gram31_run32 := by decide +kernel

private theorem box11394_6_gram31_run : box11394_6_gram30_left.bind (run row11394Orientation.signs 34 0x9254958092ba42a7b2a6a2967296927697b574b5986492549054506264524031432095ba64ba76b9a4b964b9b4a9609842a7a2b697b5a4b574b5b2a595b4905465a25062) = box11394_6_gram31_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x9254958092ba42a7b2a6a2967296927697b574b5986492549054506264524031432095ba64ba76b9a4b964b9b4a9609842a7a2b697b5a4b574b5b2a595b4905465a25062 box11394_6_gram31_run0_eq (box11394_6_gram31_run32_eq)

def box11394_6_gram31 : Tree 12 := .close 34 0x9254958092ba42a7b2a6a2967296927697b574b5986492549054506264524031432095ba64ba76b9a4b964b9b4a9609842a7a2b697b5a4b574b5b2a595b4905465a25062
private theorem box11394_6_gram31_checked : box11394_6_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram31_run (by decide +kernel)

private def box11394_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram30_right.bind (run row11394Orientation.signs 26 0x968498648652645282712130321098ba65ba64ba42baa4b964b9b4a9a5b721a7a2b6b2a6a7b587b5a4b584b5b8a5b2a5b49595b4))).map Grid.toRows)
private def box11394_6_gram32_run0 : Option (Grid 12) := box11394_6_gram32_run0Rows.map Grid.ofRows
private theorem box11394_6_gram32_run0_eq : (box11394_6_gram30_right.bind (run row11394Orientation.signs 26 0x968498648652645282712130321098ba65ba64ba42baa4b964b9b4a9a5b721a7a2b6b2a6a7b587b5a4b584b5b8a5b2a5b49595b4)) = box11394_6_gram32_run0 := by decide +kernel

private theorem box11394_6_gram32_run : box11394_6_gram30_right.bind (run row11394Orientation.signs 26 0x968498648652645282712130321098ba65ba64ba42baa4b964b9b4a9a5b721a7a2b6b2a6a7b587b5a4b584b5b8a5b2a5b49595b4) = box11394_6_gram32_run0 :=
  box11394_6_gram32_run0_eq

def box11394_6_gram32 : Tree 12 := .close 26 0x968498648652645282712130321098ba65ba64ba42baa4b964b9b4a9a5b721a7a2b6b2a6a7b587b5a4b584b5b8a5b2a5b49595b4
private theorem box11394_6_gram32_checked : box11394_6_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram32_run (by decide +kernel)

def box11394_6_gram30 : Tree 12 := .split 40 0x92baa4b9b4986098a2b698a686a5b2a5905465a250626098a2b6b2a590545062a2b6b2a5a2b6b2a5a2b692a6b2a5a2b6b2a5a2b6b276b2a5a27676b997b595b4b49898a698b586a576a5908595ba65ba 5 11 (-39603324840806) box11394_6_gram31 box11394_6_gram32
private theorem box11394_6_gram30_checked : box11394_6_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram30_run box11394_6_gram30_left_eq box11394_6_gram30_right_eq box11394_6_gram31_checked box11394_6_gram32_checked

private def box11394_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram29_right.bind (run row11394Orientation.signs 3 0xb27676b565ba))).map Grid.toRows)
private def box11394_6_gram33_run0 : Option (Grid 12) := box11394_6_gram33_run0Rows.map Grid.ofRows
private theorem box11394_6_gram33_run0_eq : (box11394_6_gram29_right.bind (run row11394Orientation.signs 3 0xb27676b565ba)) = box11394_6_gram33_run0 := by decide +kernel

private theorem box11394_6_gram33_run : box11394_6_gram29_right.bind (run row11394Orientation.signs 3 0xb27676b565ba) = box11394_6_gram33_run0 :=
  box11394_6_gram33_run0_eq

private def box11394_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram33_run0 0 0 5 11 (-39603324840806) false).map Grid.toRows)
private def box11394_6_gram33_left : Option (Grid 12) := box11394_6_gram33_leftRows.map Grid.ofRows
private theorem box11394_6_gram33_left_eq : splitChild? row11394Orientation.signs box11394_6_gram33_run0 0 0 5 11 (-39603324840806) false = box11394_6_gram33_left := by decide +kernel

private def box11394_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram33_run0 0 0 5 11 (-39603324840806) true).map Grid.toRows)
private def box11394_6_gram33_right : Option (Grid 12) := box11394_6_gram33_rightRows.map Grid.ofRows
private theorem box11394_6_gram33_right_eq : splitChild? row11394Orientation.signs box11394_6_gram33_run0 0 0 5 11 (-39603324840806) true = box11394_6_gram33_right := by decide +kernel

private def box11394_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram33_left.bind (run row11394Orientation.signs 6 0x82718750a2b6b27687b576b5))).map Grid.toRows)
private def box11394_6_gram34_run0 : Option (Grid 12) := box11394_6_gram34_run0Rows.map Grid.ofRows
private theorem box11394_6_gram34_run0_eq : (box11394_6_gram33_left.bind (run row11394Orientation.signs 6 0x82718750a2b6b27687b576b5)) = box11394_6_gram34_run0 := by decide +kernel

private theorem box11394_6_gram34_run : box11394_6_gram33_left.bind (run row11394Orientation.signs 6 0x82718750a2b6b27687b576b5) = box11394_6_gram34_run0 :=
  box11394_6_gram34_run0_eq

private def box11394_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram34_run0 0 0 5 10 (78589897454165) false).map Grid.toRows)
private def box11394_6_gram34_left : Option (Grid 12) := box11394_6_gram34_leftRows.map Grid.ofRows
private theorem box11394_6_gram34_left_eq : splitChild? row11394Orientation.signs box11394_6_gram34_run0 0 0 5 10 (78589897454165) false = box11394_6_gram34_left := by decide +kernel

private def box11394_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram34_run0 0 0 5 10 (78589897454165) true).map Grid.toRows)
private def box11394_6_gram34_right : Option (Grid 12) := box11394_6_gram34_rightRows.map Grid.ofRows
private theorem box11394_6_gram34_right_eq : splitChild? row11394Orientation.signs box11394_6_gram34_run0 0 0 5 10 (78589897454165) true = box11394_6_gram34_right := by decide +kernel

private def box11394_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram34_left.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba76b9a4b942b897b574b564b592a582a5b495a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_6_gram35_run0 : Option (Grid 12) := box11394_6_gram35_run0Rows.map Grid.ofRows
private theorem box11394_6_gram35_run0_eq : (box11394_6_gram34_left.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba76b9a4b942b897b574b564b592a582a5b495a265925495ba65ba42b8b8a582a5)) = box11394_6_gram35_run0 := by decide +kernel

private theorem box11394_6_gram35_run : box11394_6_gram34_left.bind (run row11394Orientation.signs 23 0x7065769497647692645264ba92ba76b9a4b942b897b574b564b592a582a5b495a265925495ba65ba42b8b8a582a5) = box11394_6_gram35_run0 :=
  box11394_6_gram35_run0_eq

def box11394_6_gram35 : Tree 12 := .close 23 0x7065769497647692645264ba92ba76b9a4b942b897b574b564b592a582a5b495a265925495ba65ba42b8b8a582a5
private theorem box11394_6_gram35_checked : box11394_6_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram35_run (by decide +kernel)

private def box11394_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram34_right.bind (run row11394Orientation.signs 21 0x92859265925465929862956292ba92b842b8b29698b586a582a59285a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_6_gram36_run0 : Option (Grid 12) := box11394_6_gram36_run0Rows.map Grid.ofRows
private theorem box11394_6_gram36_run0_eq : (box11394_6_gram34_right.bind (run row11394Orientation.signs 21 0x92859265925465929862956292ba92b842b8b29698b586a582a59285a265925495ba65ba42b8b8a582a5)) = box11394_6_gram36_run0 := by decide +kernel

private theorem box11394_6_gram36_run : box11394_6_gram34_right.bind (run row11394Orientation.signs 21 0x92859265925465929862956292ba92b842b8b29698b586a582a59285a265925495ba65ba42b8b8a582a5) = box11394_6_gram36_run0 :=
  box11394_6_gram36_run0_eq

def box11394_6_gram36 : Tree 12 := .close 21 0x92859265925465929862956292ba92b842b8b29698b586a582a59285a265925495ba65ba42b8b8a582a5
private theorem box11394_6_gram36_checked : box11394_6_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram36_run (by decide +kernel)

def box11394_6_gram34 : Tree 12 := .split 6 0x82718750a2b6b27687b576b5 5 10 (78589897454165) box11394_6_gram35 box11394_6_gram36
private theorem box11394_6_gram34_checked : box11394_6_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram34_run box11394_6_gram34_left_eq box11394_6_gram34_right_eq box11394_6_gram35_checked box11394_6_gram36_checked

private def box11394_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram33_right.bind (run row11394Orientation.signs 28 0xa29797b692b6b296a2967296b27692769254769292ba76b942b8a2b6b2a697b592a582a59254827195ba42b8a2b6b27687b576b582b5b275))).map Grid.toRows)
private def box11394_6_gram37_run0 : Option (Grid 12) := box11394_6_gram37_run0Rows.map Grid.ofRows
private theorem box11394_6_gram37_run0_eq : (box11394_6_gram33_right.bind (run row11394Orientation.signs 28 0xa29797b692b6b296a2967296b27692769254769292ba76b942b8a2b6b2a697b592a582a59254827195ba42b8a2b6b27687b576b582b5b275)) = box11394_6_gram37_run0 := by decide +kernel

private theorem box11394_6_gram37_run : box11394_6_gram33_right.bind (run row11394Orientation.signs 28 0xa29797b692b6b296a2967296b27692769254769292ba76b942b8a2b6b2a697b592a582a59254827195ba42b8a2b6b27687b576b582b5b275) = box11394_6_gram37_run0 :=
  box11394_6_gram37_run0_eq

def box11394_6_gram37 : Tree 12 := .close 28 0xa29797b692b6b296a2967296b27692769254769292ba76b942b8a2b6b2a697b592a582a59254827195ba42b8a2b6b27687b576b582b5b275
private theorem box11394_6_gram37_checked : box11394_6_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram37_run (by decide +kernel)

def box11394_6_gram33 : Tree 12 := .split 3 0xb27676b565ba 5 11 (-39603324840806) box11394_6_gram34 box11394_6_gram37
private theorem box11394_6_gram33_checked : box11394_6_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram33_run box11394_6_gram33_left_eq box11394_6_gram33_right_eq box11394_6_gram34_checked box11394_6_gram37_checked

def box11394_6_gram29 : Tree 12 := .split 0 0x0 5 10 (59081300998103) box11394_6_gram30 box11394_6_gram33
private theorem box11394_6_gram29_checked : box11394_6_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram29_run box11394_6_gram29_left_eq box11394_6_gram29_right_eq box11394_6_gram30_checked box11394_6_gram33_checked

def box11394_6_gram13 : Tree 12 := .split 0 0x0 5 11 (-59142541595634) box11394_6_gram14 box11394_6_gram29
private theorem box11394_6_gram13_checked : box11394_6_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram13_run box11394_6_gram13_left_eq box11394_6_gram13_right_eq box11394_6_gram14_checked box11394_6_gram29_checked

private def box11394_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7))).map Grid.toRows)
private def box11394_6_gram38_run0 : Option (Grid 12) := box11394_6_gram38_run0Rows.map Grid.ofRows
private theorem box11394_6_gram38_run0_eq : (box11394_6_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7)) = box11394_6_gram38_run0 := by decide +kernel

private theorem box11394_6_gram38_run : box11394_6_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7) = box11394_6_gram38_run0 :=
  box11394_6_gram38_run0_eq

private def box11394_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram38_run0 0 0 5 11 (-59142541595634) false).map Grid.toRows)
private def box11394_6_gram38_left : Option (Grid 12) := box11394_6_gram38_leftRows.map Grid.ofRows
private theorem box11394_6_gram38_left_eq : splitChild? row11394Orientation.signs box11394_6_gram38_run0 0 0 5 11 (-59142541595634) false = box11394_6_gram38_left := by decide +kernel

private def box11394_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram38_run0 0 0 5 11 (-59142541595634) true).map Grid.toRows)
private def box11394_6_gram38_right : Option (Grid 12) := box11394_6_gram38_rightRows.map Grid.ofRows
private theorem box11394_6_gram38_right_eq : splitChild? row11394Orientation.signs box11394_6_gram38_run0 0 0 5 11 (-59142541595634) true = box11394_6_gram38_right := by decide +kernel

private def box11394_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram38_left.bind (run row11394Orientation.signs 24 0x312021b8b2a682a5a5b4b1948143b172b452b4a942a7a2b6b2a674b5b1a491a4a172a4b9b4a9a2b6b2a6a4b5a2b5b4a5))).map Grid.toRows)
private def box11394_6_gram39_run0 : Option (Grid 12) := box11394_6_gram39_run0Rows.map Grid.ofRows
private theorem box11394_6_gram39_run0_eq : (box11394_6_gram38_left.bind (run row11394Orientation.signs 24 0x312021b8b2a682a5a5b4b1948143b172b452b4a942a7a2b6b2a674b5b1a491a4a172a4b9b4a9a2b6b2a6a4b5a2b5b4a5)) = box11394_6_gram39_run0 := by decide +kernel

private theorem box11394_6_gram39_run : box11394_6_gram38_left.bind (run row11394Orientation.signs 24 0x312021b8b2a682a5a5b4b1948143b172b452b4a942a7a2b6b2a674b5b1a491a4a172a4b9b4a9a2b6b2a6a4b5a2b5b4a5) = box11394_6_gram39_run0 :=
  box11394_6_gram39_run0_eq

def box11394_6_gram39 : Tree 12 := .close 24 0x312021b8b2a682a5a5b4b1948143b172b452b4a942a7a2b6b2a674b5b1a491a4a172a4b9b4a9a2b6b2a6a4b5a2b5b4a5
private theorem box11394_6_gram39_checked : box11394_6_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram39_run (by decide +kernel)

private theorem box11394_6_gram40_run : box11394_6_gram38_right.bind (run row11394Orientation.signs 0 0x0) = box11394_6_gram38_right :=
  run_from_zero row11394Orientation.signs 0 box11394_6_gram38_right

private def box11394_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram38_right 0 0 5 10 (137059021815243) false).map Grid.toRows)
private def box11394_6_gram40_left : Option (Grid 12) := box11394_6_gram40_leftRows.map Grid.ofRows
private theorem box11394_6_gram40_left_eq : splitChild? row11394Orientation.signs box11394_6_gram38_right 0 0 5 10 (137059021815243) false = box11394_6_gram40_left := by decide +kernel

private def box11394_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram38_right 0 0 5 10 (137059021815243) true).map Grid.toRows)
private def box11394_6_gram40_right : Option (Grid 12) := box11394_6_gram40_rightRows.map Grid.ofRows
private theorem box11394_6_gram40_right_eq : splitChild? row11394Orientation.signs box11394_6_gram38_right 0 0 5 10 (137059021815243) true = box11394_6_gram40_right := by decide +kernel

private def box11394_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram40_left.bind (run row11394Orientation.signs 8 0x3270b175814343817081817265ba82a5))).map Grid.toRows)
private def box11394_6_gram41_run0 : Option (Grid 12) := box11394_6_gram41_run0Rows.map Grid.ofRows
private theorem box11394_6_gram41_run0_eq : (box11394_6_gram40_left.bind (run row11394Orientation.signs 8 0x3270b175814343817081817265ba82a5)) = box11394_6_gram41_run0 := by decide +kernel

private theorem box11394_6_gram41_run : box11394_6_gram40_left.bind (run row11394Orientation.signs 8 0x3270b175814343817081817265ba82a5) = box11394_6_gram41_run0 :=
  box11394_6_gram41_run0_eq

private def box11394_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram41_run0 0 0 5 11 (-39603324840806) false).map Grid.toRows)
private def box11394_6_gram41_left : Option (Grid 12) := box11394_6_gram41_leftRows.map Grid.ofRows
private theorem box11394_6_gram41_left_eq : splitChild? row11394Orientation.signs box11394_6_gram41_run0 0 0 5 11 (-39603324840806) false = box11394_6_gram41_left := by decide +kernel

private def box11394_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_6_gram41_run0 0 0 5 11 (-39603324840806) true).map Grid.toRows)
private def box11394_6_gram41_right : Option (Grid 12) := box11394_6_gram41_rightRows.map Grid.ofRows
private theorem box11394_6_gram41_right_eq : splitChild? row11394Orientation.signs box11394_6_gram41_run0 0 0 5 11 (-39603324840806) true = box11394_6_gram41_right := by decide +kernel

private def box11394_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram41_left.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a1728172827121303210b4a92187a2b6b27687b576b5a4b52130))).map Grid.toRows)
private def box11394_6_gram42_run0 : Option (Grid 12) := box11394_6_gram42_run0Rows.map Grid.ofRows
private theorem box11394_6_gram42_run0_eq : (box11394_6_gram41_left.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a1728172827121303210b4a92187a2b6b27687b576b5a4b52130)) = box11394_6_gram42_run0 := by decide +kernel

private def box11394_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram42_run0.bind (run row11394Orientation.signs 2 0x312021b8))).map Grid.toRows)
private def box11394_6_gram42_run32 : Option (Grid 12) := box11394_6_gram42_run32Rows.map Grid.ofRows
private theorem box11394_6_gram42_run32_eq : (box11394_6_gram42_run0.bind (run row11394Orientation.signs 2 0x312021b8)) = box11394_6_gram42_run32 := by decide +kernel

private theorem box11394_6_gram42_run : box11394_6_gram41_left.bind (run row11394Orientation.signs 34 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a1728172827121303210b4a92187a2b6b27687b576b5a4b52130) = box11394_6_gram42_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a1728172827121303210b4a92187a2b6b27687b576b5a4b52130 box11394_6_gram42_run0_eq (box11394_6_gram42_run32_eq)

def box11394_6_gram42 : Tree 12 := .close 34 0x312021b8b2a682a5b1a5a2858143a17281728271872121304320321042b821b8a2b6b2a682a5b1a5a285a1728172827121303210b4a92187a2b6b27687b576b5a4b52130
private theorem box11394_6_gram42_checked : box11394_6_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box11394_6_gram42_run (by decide +kernel)

private def box11394_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram41_right.bind (run row11394Orientation.signs 11 0xb2a6b285a28582718721213032102187a2b687b5b275))).map Grid.toRows)
private def box11394_6_gram43_run0 : Option (Grid 12) := box11394_6_gram43_run0Rows.map Grid.ofRows
private theorem box11394_6_gram43_run0_eq : (box11394_6_gram41_right.bind (run row11394Orientation.signs 11 0xb2a6b285a28582718721213032102187a2b687b5b275)) = box11394_6_gram43_run0 := by decide +kernel

private theorem box11394_6_gram43_run : box11394_6_gram41_right.bind (run row11394Orientation.signs 11 0xb2a6b285a28582718721213032102187a2b687b5b275) = box11394_6_gram43_run0 :=
  box11394_6_gram43_run0_eq

def box11394_6_gram43 : Tree 12 := .close 11 0xb2a6b285a28582718721213032102187a2b687b5b275
private theorem box11394_6_gram43_checked : box11394_6_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram43_run (by decide +kernel)

def box11394_6_gram41 : Tree 12 := .split 8 0x3270b175814343817081817265ba82a5 5 11 (-39603324840806) box11394_6_gram42 box11394_6_gram43
private theorem box11394_6_gram41_checked : box11394_6_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box11394_6_gram41_run box11394_6_gram41_left_eq box11394_6_gram41_right_eq box11394_6_gram42_checked box11394_6_gram43_checked

private def box11394_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_6_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_6_gram44_run0 : Option (Grid 12) := box11394_6_gram44_run0Rows.map Grid.ofRows
private theorem box11394_6_gram44_run0_eq : (box11394_6_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_6_gram44_run0 := by decide +kernel

private theorem box11394_6_gram44_run : box11394_6_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_6_gram44_run0 :=
  box11394_6_gram44_run0_eq

def box11394_6_gram44 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_6_gram44_checked : box11394_6_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box11394_6_gram44_run (by decide +kernel)

def box11394_6_gram40 : Tree 12 := .split 0 0x0 5 10 (137059021815243) box11394_6_gram41 box11394_6_gram44
private theorem box11394_6_gram40_checked : box11394_6_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram40_run box11394_6_gram40_left_eq box11394_6_gram40_right_eq box11394_6_gram41_checked box11394_6_gram44_checked

def box11394_6_gram38 : Tree 12 := .split 3 0x875353a853a7 5 11 (-59142541595634) box11394_6_gram39 box11394_6_gram40
private theorem box11394_6_gram38_checked : box11394_6_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram38_run box11394_6_gram38_left_eq box11394_6_gram38_right_eq box11394_6_gram39_checked box11394_6_gram40_checked

def box11394_6_gram12 : Tree 12 := .split 0 0x0 5 10 (98098493910228) box11394_6_gram13 box11394_6_gram38
private theorem box11394_6_gram12_checked : box11394_6_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_6_gram12_run box11394_6_gram12_left_eq box11394_6_gram12_right_eq box11394_6_gram13_checked box11394_6_gram38_checked

def box11394_6_gram0 : Tree 12 := .split 23 0xb580b4a951a7b084a1722130a4b9b4a940313270a4b9b4a94381a4b9b4a9a2b6b276a384a1848143a372b0724381 5 11 (-98220975105290) box11394_6_gram1 box11394_6_gram12
private theorem box11394_6_gram0_checked : box11394_6_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_6_start = true :=
  Tree.checkToFrom_split_eq box11394_6_gram0_run box11394_6_gram0_left_eq box11394_6_gram0_right_eq box11394_6_gram1_checked box11394_6_gram12_checked

def box11394_6 : CoherenceTree 12 := .box box11394_6_gram0

theorem box11394_6_checked : box11394_6.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11394_6_gram0)
    box11394_6_start_eq box11394_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
