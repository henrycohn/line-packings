module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11394_0_start : Option (Grid 12) := box11394_0_startRows.map Grid.ofRows
private theorem box11394_0_start_eq : (some (angleStart row11394Pattern row11394Cuts (203787883138514, 204157319045446))) = box11394_0_start := by decide +kernel

private def box11394_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_start.bind (run row11394Orientation.signs 21 0x51a78143a172b5802130b4a9b084a57140313270a4b9b4a9a17243812130a4b9b4a9a2b6b276a184b072))).map Grid.toRows)
private def box11394_0_gram0_run0 : Option (Grid 12) := box11394_0_gram0_run0Rows.map Grid.ofRows
private theorem box11394_0_gram0_run0_eq : (box11394_0_start.bind (run row11394Orientation.signs 21 0x51a78143a172b5802130b4a9b084a57140313270a4b9b4a9a17243812130a4b9b4a9a2b6b276a184b072)) = box11394_0_gram0_run0 := by decide +kernel

private theorem box11394_0_gram0_run : box11394_0_start.bind (run row11394Orientation.signs 21 0x51a78143a172b5802130b4a9b084a57140313270a4b9b4a9a17243812130a4b9b4a9a2b6b276a184b072) = box11394_0_gram0_run0 :=
  box11394_0_gram0_run0_eq

private def box11394_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram0_run0 0 0 5 11 (-97935677297533) false).map Grid.toRows)
private def box11394_0_gram0_left : Option (Grid 12) := box11394_0_gram0_leftRows.map Grid.ofRows
private theorem box11394_0_gram0_left_eq : splitChild? row11394Orientation.signs box11394_0_gram0_run0 0 0 5 11 (-97935677297533) false = box11394_0_gram0_left := by decide +kernel

private def box11394_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram0_run0 0 0 5 11 (-97935677297533) true).map Grid.toRows)
private def box11394_0_gram0_right : Option (Grid 12) := box11394_0_gram0_rightRows.map Grid.ofRows
private theorem box11394_0_gram0_right_eq : splitChild? row11394Orientation.signs box11394_0_gram0_run0 0 0 5 11 (-97935677297533) true = box11394_0_gram0_right := by decide +kernel

private def box11394_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram0_left.bind (run row11394Orientation.signs 2 0xa5b8b154))).map Grid.toRows)
private def box11394_0_gram1_run0 : Option (Grid 12) := box11394_0_gram1_run0Rows.map Grid.ofRows
private theorem box11394_0_gram1_run0_eq : (box11394_0_gram0_left.bind (run row11394Orientation.signs 2 0xa5b8b154)) = box11394_0_gram1_run0 := by decide +kernel

private theorem box11394_0_gram1_run : box11394_0_gram0_left.bind (run row11394Orientation.signs 2 0xa5b8b154) = box11394_0_gram1_run0 :=
  box11394_0_gram1_run0_eq

private def box11394_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram1_run0 0 0 5 10 (82305826541268) false).map Grid.toRows)
private def box11394_0_gram1_left : Option (Grid 12) := box11394_0_gram1_leftRows.map Grid.ofRows
private theorem box11394_0_gram1_left_eq : splitChild? row11394Orientation.signs box11394_0_gram1_run0 0 0 5 10 (82305826541268) false = box11394_0_gram1_left := by decide +kernel

private def box11394_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram1_run0 0 0 5 10 (82305826541268) true).map Grid.toRows)
private def box11394_0_gram1_right : Option (Grid 12) := box11394_0_gram1_rightRows.map Grid.ofRows
private theorem box11394_0_gram1_right_eq : splitChild? row11394Orientation.signs box11394_0_gram1_run0 0 0 5 10 (82305826541268) true = box11394_0_gram1_right := by decide +kernel

private theorem box11394_0_gram2_run : box11394_0_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_0_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_0_gram1_left

private def box11394_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram1_left 0 0 5 11 (-140098576909344) false).map Grid.toRows)
private def box11394_0_gram2_left : Option (Grid 12) := box11394_0_gram2_leftRows.map Grid.ofRows
private theorem box11394_0_gram2_left_eq : splitChild? row11394Orientation.signs box11394_0_gram1_left 0 0 5 11 (-140098576909344) false = box11394_0_gram2_left := by decide +kernel

private def box11394_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram1_left 0 0 5 11 (-140098576909344) true).map Grid.toRows)
private def box11394_0_gram2_right : Option (Grid 12) := box11394_0_gram2_rightRows.map Grid.ofRows
private theorem box11394_0_gram2_right_eq : splitChild? row11394Orientation.signs box11394_0_gram1_left 0 0 5 11 (-140098576909344) true = box11394_0_gram2_right := by decide +kernel

private def box11394_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram2_left.bind (run row11394Orientation.signs 8 0xa472a4b942a7a2b6b2a674b5a2b5b485))).map Grid.toRows)
private def box11394_0_gram3_run0 : Option (Grid 12) := box11394_0_gram3_run0Rows.map Grid.ofRows
private theorem box11394_0_gram3_run0_eq : (box11394_0_gram2_left.bind (run row11394Orientation.signs 8 0xa472a4b942a7a2b6b2a674b5a2b5b485)) = box11394_0_gram3_run0 := by decide +kernel

private theorem box11394_0_gram3_run : box11394_0_gram2_left.bind (run row11394Orientation.signs 8 0xa472a4b942a7a2b6b2a674b5a2b5b485) = box11394_0_gram3_run0 :=
  box11394_0_gram3_run0_eq

def box11394_0_gram3 : Tree 12 := .close 8 0xa472a4b942a7a2b6b2a674b5a2b5b485
private theorem box11394_0_gram3_checked : box11394_0_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram3_run (by decide +kernel)

private theorem box11394_0_gram4_run : box11394_0_gram2_right.bind (run row11394Orientation.signs 0 0x0) = box11394_0_gram2_right :=
  run_from_zero row11394Orientation.signs 0 box11394_0_gram2_right

private def box11394_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram2_right 0 0 5 10 (47957852307589) false).map Grid.toRows)
private def box11394_0_gram4_left : Option (Grid 12) := box11394_0_gram4_leftRows.map Grid.ofRows
private theorem box11394_0_gram4_left_eq : splitChild? row11394Orientation.signs box11394_0_gram2_right 0 0 5 10 (47957852307589) false = box11394_0_gram4_left := by decide +kernel

private def box11394_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram2_right 0 0 5 10 (47957852307589) true).map Grid.toRows)
private def box11394_0_gram4_right : Option (Grid 12) := box11394_0_gram4_rightRows.map Grid.ofRows
private theorem box11394_0_gram4_right_eq : splitChild? row11394Orientation.signs box11394_0_gram2_right 0 0 5 10 (47957852307589) true = box11394_0_gram4_right := by decide +kernel

private theorem box11394_0_gram5_run : box11394_0_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_0_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_0_gram4_left

private def box11394_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram4_left 0 0 5 11 (-119017127103439) false).map Grid.toRows)
private def box11394_0_gram5_left : Option (Grid 12) := box11394_0_gram5_leftRows.map Grid.ofRows
private theorem box11394_0_gram5_left_eq : splitChild? row11394Orientation.signs box11394_0_gram4_left 0 0 5 11 (-119017127103439) false = box11394_0_gram5_left := by decide +kernel

private def box11394_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram4_left 0 0 5 11 (-119017127103439) true).map Grid.toRows)
private def box11394_0_gram5_right : Option (Grid 12) := box11394_0_gram5_rightRows.map Grid.ofRows
private theorem box11394_0_gram5_right_eq : splitChild? row11394Orientation.signs box11394_0_gram4_left 0 0 5 11 (-119017127103439) true = box11394_0_gram5_right := by decide +kernel

private def box11394_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram5_left.bind (run row11394Orientation.signs 12 0xb2a9a2b692b6b2a6a2549254427195baa4b942a774b5b485))).map Grid.toRows)
private def box11394_0_gram6_run0 : Option (Grid 12) := box11394_0_gram6_run0Rows.map Grid.ofRows
private theorem box11394_0_gram6_run0_eq : (box11394_0_gram5_left.bind (run row11394Orientation.signs 12 0xb2a9a2b692b6b2a6a2549254427195baa4b942a774b5b485)) = box11394_0_gram6_run0 := by decide +kernel

private theorem box11394_0_gram6_run : box11394_0_gram5_left.bind (run row11394Orientation.signs 12 0xb2a9a2b692b6b2a6a2549254427195baa4b942a774b5b485) = box11394_0_gram6_run0 :=
  box11394_0_gram6_run0_eq

def box11394_0_gram6 : Tree 12 := .close 12 0xb2a9a2b692b6b2a6a2549254427195baa4b942a774b5b485
private theorem box11394_0_gram6_checked : box11394_0_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram6_run (by decide +kernel)

private def box11394_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram5_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_0_gram7_run0 : Option (Grid 12) := box11394_0_gram7_run0Rows.map Grid.ofRows
private theorem box11394_0_gram7_run0_eq : (box11394_0_gram5_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_0_gram7_run0 := by decide +kernel

private theorem box11394_0_gram7_run : box11394_0_gram5_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_0_gram7_run0 :=
  box11394_0_gram7_run0_eq

private def box11394_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram7_run0 0 0 5 10 (30783865190749) false).map Grid.toRows)
private def box11394_0_gram7_left : Option (Grid 12) := box11394_0_gram7_leftRows.map Grid.ofRows
private theorem box11394_0_gram7_left_eq : splitChild? row11394Orientation.signs box11394_0_gram7_run0 0 0 5 10 (30783865190749) false = box11394_0_gram7_left := by decide +kernel

private def box11394_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram7_run0 0 0 5 10 (30783865190749) true).map Grid.toRows)
private def box11394_0_gram7_right : Option (Grid 12) := box11394_0_gram7_rightRows.map Grid.ofRows
private theorem box11394_0_gram7_right_eq : splitChild? row11394Orientation.signs box11394_0_gram7_run0 0 0 5 10 (30783865190749) true = box11394_0_gram7_right := by decide +kernel

private def box11394_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485))).map Grid.toRows)
private def box11394_0_gram8_run0 : Option (Grid 12) := box11394_0_gram8_run0Rows.map Grid.ofRows
private theorem box11394_0_gram8_run0_eq : (box11394_0_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485)) = box11394_0_gram8_run0 := by decide +kernel

private theorem box11394_0_gram8_run : box11394_0_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485) = box11394_0_gram8_run0 :=
  box11394_0_gram8_run0_eq

def box11394_0_gram8 : Tree 12 := .close 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485
private theorem box11394_0_gram8_checked : box11394_0_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram8_run (by decide +kernel)

private def box11394_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram7_right.bind (run row11394Orientation.signs 16 0xb496b476647574657694645242a797b574b576a5b4956475a26595ba65baa7b5))).map Grid.toRows)
private def box11394_0_gram9_run0 : Option (Grid 12) := box11394_0_gram9_run0Rows.map Grid.ofRows
private theorem box11394_0_gram9_run0_eq : (box11394_0_gram7_right.bind (run row11394Orientation.signs 16 0xb496b476647574657694645242a797b574b576a5b4956475a26595ba65baa7b5)) = box11394_0_gram9_run0 := by decide +kernel

private theorem box11394_0_gram9_run : box11394_0_gram7_right.bind (run row11394Orientation.signs 16 0xb496b476647574657694645242a797b574b576a5b4956475a26595ba65baa7b5) = box11394_0_gram9_run0 :=
  box11394_0_gram9_run0_eq

def box11394_0_gram9 : Tree 12 := .close 16 0xb496b476647574657694645242a797b574b576a5b4956475a26595ba65baa7b5
private theorem box11394_0_gram9_checked : box11394_0_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram9_run (by decide +kernel)

def box11394_0_gram7 : Tree 12 := .split 1 0x74b5 5 10 (30783865190749) box11394_0_gram8 box11394_0_gram9
private theorem box11394_0_gram7_checked : box11394_0_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram7_run box11394_0_gram7_left_eq box11394_0_gram7_right_eq box11394_0_gram8_checked box11394_0_gram9_checked

def box11394_0_gram5 : Tree 12 := .split 0 0x0 5 11 (-119017127103439) box11394_0_gram6 box11394_0_gram7
private theorem box11394_0_gram5_checked : box11394_0_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram5_run box11394_0_gram5_left_eq box11394_0_gram5_right_eq box11394_0_gram6_checked box11394_0_gram7_checked

private def box11394_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram4_right.bind (run row11394Orientation.signs 18 0x42a7a2b6b2a674b5324140314320b4a942a7a2b6b2a6a47574b5b1a5a2b6b2a6a2b574a5))).map Grid.toRows)
private def box11394_0_gram10_run0 : Option (Grid 12) := box11394_0_gram10_run0Rows.map Grid.ofRows
private theorem box11394_0_gram10_run0_eq : (box11394_0_gram4_right.bind (run row11394Orientation.signs 18 0x42a7a2b6b2a674b5324140314320b4a942a7a2b6b2a6a47574b5b1a5a2b6b2a6a2b574a5)) = box11394_0_gram10_run0 := by decide +kernel

private theorem box11394_0_gram10_run : box11394_0_gram4_right.bind (run row11394Orientation.signs 18 0x42a7a2b6b2a674b5324140314320b4a942a7a2b6b2a6a47574b5b1a5a2b6b2a6a2b574a5) = box11394_0_gram10_run0 :=
  box11394_0_gram10_run0_eq

private def box11394_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram10_run0 0 0 5 11 (-119017127103439) false).map Grid.toRows)
private def box11394_0_gram10_left : Option (Grid 12) := box11394_0_gram10_leftRows.map Grid.ofRows
private theorem box11394_0_gram10_left_eq : splitChild? row11394Orientation.signs box11394_0_gram10_run0 0 0 5 11 (-119017127103439) false = box11394_0_gram10_left := by decide +kernel

private def box11394_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram10_run0 0 0 5 11 (-119017127103439) true).map Grid.toRows)
private def box11394_0_gram10_right : Option (Grid 12) := box11394_0_gram10_rightRows.map Grid.ofRows
private theorem box11394_0_gram10_right_eq : splitChild? row11394Orientation.signs box11394_0_gram10_run0 0 0 5 11 (-119017127103439) true = box11394_0_gram10_right := by decide +kernel

private def box11394_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram10_left.bind (run row11394Orientation.signs 20 0xa7427432324121304320321042baa4b9b4a921b8a2b6b2a6a4b574b5a2b5b4a582a5b15440314320))).map Grid.toRows)
private def box11394_0_gram11_run0 : Option (Grid 12) := box11394_0_gram11_run0Rows.map Grid.ofRows
private theorem box11394_0_gram11_run0_eq : (box11394_0_gram10_left.bind (run row11394Orientation.signs 20 0xa7427432324121304320321042baa4b9b4a921b8a2b6b2a6a4b574b5a2b5b4a582a5b15440314320)) = box11394_0_gram11_run0 := by decide +kernel

private theorem box11394_0_gram11_run : box11394_0_gram10_left.bind (run row11394Orientation.signs 20 0xa7427432324121304320321042baa4b9b4a921b8a2b6b2a6a4b574b5a2b5b4a582a5b15440314320) = box11394_0_gram11_run0 :=
  box11394_0_gram11_run0_eq

def box11394_0_gram11 : Tree 12 := .close 20 0xa7427432324121304320321042baa4b9b4a921b8a2b6b2a6a4b574b5a2b5b4a582a5b15440314320
private theorem box11394_0_gram11_checked : box11394_0_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram11_run (by decide +kernel)

private def box11394_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram10_right.bind (run row11394Orientation.signs 32 0x4071704140314021743021304320321042b821b840a7b2a674b5a0b5b4a582a581b47084a2748754b1548143a472b172a05270323241403121304320a4b9b4a942a751a7a2b6b2a6b4a574a5a475a472a172324140312130432042a7a2b6b2a687b574b5a2b582b5a4753241403121304320))).map Grid.toRows)
private def box11394_0_gram12_run0 : Option (Grid 12) := box11394_0_gram12_run0Rows.map Grid.ofRows
private theorem box11394_0_gram12_run0_eq : (box11394_0_gram10_right.bind (run row11394Orientation.signs 32 0x4071704140314021743021304320321042b821b840a7b2a674b5a0b5b4a582a581b47084a2748754b1548143a472b172a05270323241403121304320a4b9b4a942a751a7a2b6b2a6b4a574a5a475a472a172324140312130432042a7a2b6b2a687b574b5a2b582b5a4753241403121304320)) = box11394_0_gram12_run0 := by decide +kernel

private def box11394_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram12_run0.bind (run row11394Orientation.signs 25 0x4071704140314021743021304320321042b821b840a7b2a674b5a0b5b4a582a581b47084a2748754b1548143a472b172a052))).map Grid.toRows)
private def box11394_0_gram12_run32 : Option (Grid 12) := box11394_0_gram12_run32Rows.map Grid.ofRows
private theorem box11394_0_gram12_run32_eq : (box11394_0_gram12_run0.bind (run row11394Orientation.signs 25 0x4071704140314021743021304320321042b821b840a7b2a674b5a0b5b4a582a581b47084a2748754b1548143a472b172a052)) = box11394_0_gram12_run32 := by decide +kernel

private theorem box11394_0_gram12_run : box11394_0_gram10_right.bind (run row11394Orientation.signs 57 0x4071704140314021743021304320321042b821b840a7b2a674b5a0b5b4a582a581b47084a2748754b1548143a472b172a05270323241403121304320a4b9b4a942a751a7a2b6b2a6b4a574a5a475a472a172324140312130432042a7a2b6b2a687b574b5a2b582b5a4753241403121304320) = box11394_0_gram12_run32 :=
  run_from_eq row11394Orientation.signs 32 25 0x4071704140314021743021304320321042b821b840a7b2a674b5a0b5b4a582a581b47084a2748754b1548143a472b172a05270323241403121304320a4b9b4a942a751a7a2b6b2a6b4a574a5a475a472a172324140312130432042a7a2b6b2a687b574b5a2b582b5a4753241403121304320 box11394_0_gram12_run0_eq (box11394_0_gram12_run32_eq)

def box11394_0_gram12 : Tree 12 := .close 57 0x4071704140314021743021304320321042b821b840a7b2a674b5a0b5b4a582a581b47084a2748754b1548143a472b172a05270323241403121304320a4b9b4a942a751a7a2b6b2a6b4a574a5a475a472a172324140312130432042a7a2b6b2a687b574b5a2b582b5a4753241403121304320
private theorem box11394_0_gram12_checked : box11394_0_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram12_run (by decide +kernel)

def box11394_0_gram10 : Tree 12 := .split 18 0x42a7a2b6b2a674b5324140314320b4a942a7a2b6b2a6a47574b5b1a5a2b6b2a6a2b574a5 5 11 (-119017127103439) box11394_0_gram11 box11394_0_gram12
private theorem box11394_0_gram10_checked : box11394_0_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram10_run box11394_0_gram10_left_eq box11394_0_gram10_right_eq box11394_0_gram11_checked box11394_0_gram12_checked

def box11394_0_gram4 : Tree 12 := .split 0 0x0 5 10 (47957852307589) box11394_0_gram5 box11394_0_gram10
private theorem box11394_0_gram4_checked : box11394_0_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram4_run box11394_0_gram4_left_eq box11394_0_gram4_right_eq box11394_0_gram5_checked box11394_0_gram10_checked

def box11394_0_gram2 : Tree 12 := .split 0 0x0 5 11 (-140098576909344) box11394_0_gram3 box11394_0_gram4
private theorem box11394_0_gram2_checked : box11394_0_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram2_run box11394_0_gram2_left_eq box11394_0_gram2_right_eq box11394_0_gram3_checked box11394_0_gram4_checked

private def box11394_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram1_right.bind (run row11394Orientation.signs 19 0xa254a483a5b243a2a372a342324121304320321042baa4b921b8a2b6b2a6a2b5b4a582a5b1a5))).map Grid.toRows)
private def box11394_0_gram13_run0 : Option (Grid 12) := box11394_0_gram13_run0Rows.map Grid.ofRows
private theorem box11394_0_gram13_run0_eq : (box11394_0_gram1_right.bind (run row11394Orientation.signs 19 0xa254a483a5b243a2a372a342324121304320321042baa4b921b8a2b6b2a6a2b5b4a582a5b1a5)) = box11394_0_gram13_run0 := by decide +kernel

private theorem box11394_0_gram13_run : box11394_0_gram1_right.bind (run row11394Orientation.signs 19 0xa254a483a5b243a2a372a342324121304320321042baa4b921b8a2b6b2a6a2b5b4a582a5b1a5) = box11394_0_gram13_run0 :=
  box11394_0_gram13_run0_eq

def box11394_0_gram13 : Tree 12 := .close 19 0xa254a483a5b243a2a372a342324121304320321042baa4b921b8a2b6b2a6a2b5b4a582a5b1a5
private theorem box11394_0_gram13_checked : box11394_0_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram13_run (by decide +kernel)

def box11394_0_gram1 : Tree 12 := .split 2 0xa5b8b154 5 10 (82305826541268) box11394_0_gram2 box11394_0_gram13
private theorem box11394_0_gram1_checked : box11394_0_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram1_run box11394_0_gram1_left_eq box11394_0_gram1_right_eq box11394_0_gram2_checked box11394_0_gram13_checked

private theorem box11394_0_gram14_run : box11394_0_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_0_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_0_gram0_right

private def box11394_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram0_right 0 0 5 10 (97847630702249) false).map Grid.toRows)
private def box11394_0_gram14_left : Option (Grid 12) := box11394_0_gram14_leftRows.map Grid.ofRows
private theorem box11394_0_gram14_left_eq : splitChild? row11394Orientation.signs box11394_0_gram0_right 0 0 5 10 (97847630702249) false = box11394_0_gram14_left := by decide +kernel

private def box11394_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram0_right 0 0 5 10 (97847630702249) true).map Grid.toRows)
private def box11394_0_gram14_right : Option (Grid 12) := box11394_0_gram14_rightRows.map Grid.ofRows
private theorem box11394_0_gram14_right_eq : splitChild? row11394Orientation.signs box11394_0_gram0_right 0 0 5 10 (97847630702249) true = box11394_0_gram14_right := by decide +kernel

private theorem box11394_0_gram15_run : box11394_0_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_0_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_0_gram14_left

private def box11394_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram14_left 0 0 5 11 (-55772777685722) false).map Grid.toRows)
private def box11394_0_gram15_left : Option (Grid 12) := box11394_0_gram15_leftRows.map Grid.ofRows
private theorem box11394_0_gram15_left_eq : splitChild? row11394Orientation.signs box11394_0_gram14_left 0 0 5 11 (-55772777685722) false = box11394_0_gram15_left := by decide +kernel

private def box11394_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram14_left 0 0 5 11 (-55772777685722) true).map Grid.toRows)
private def box11394_0_gram15_right : Option (Grid 12) := box11394_0_gram15_rightRows.map Grid.ofRows
private theorem box11394_0_gram15_right_eq : splitChild? row11394Orientation.signs box11394_0_gram14_left 0 0 5 11 (-55772777685722) true = box11394_0_gram15_right := by decide +kernel

private def box11394_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram15_left.bind (run row11394Orientation.signs 1 0x50b8))).map Grid.toRows)
private def box11394_0_gram16_run0 : Option (Grid 12) := box11394_0_gram16_run0Rows.map Grid.ofRows
private theorem box11394_0_gram16_run0_eq : (box11394_0_gram15_left.bind (run row11394Orientation.signs 1 0x50b8)) = box11394_0_gram16_run0 := by decide +kernel

private theorem box11394_0_gram16_run : box11394_0_gram15_left.bind (run row11394Orientation.signs 1 0x50b8) = box11394_0_gram16_run0 :=
  box11394_0_gram16_run0_eq

private def box11394_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram16_run0 0 0 5 10 (55728754388079) false).map Grid.toRows)
private def box11394_0_gram16_left : Option (Grid 12) := box11394_0_gram16_leftRows.map Grid.ofRows
private theorem box11394_0_gram16_left_eq : splitChild? row11394Orientation.signs box11394_0_gram16_run0 0 0 5 10 (55728754388079) false = box11394_0_gram16_left := by decide +kernel

private def box11394_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram16_run0 0 0 5 10 (55728754388079) true).map Grid.toRows)
private def box11394_0_gram16_right : Option (Grid 12) := box11394_0_gram16_rightRows.map Grid.ofRows
private theorem box11394_0_gram16_right_eq : splitChild? row11394Orientation.signs box11394_0_gram16_run0 0 0 5 10 (55728754388079) true = box11394_0_gram16_right := by decide +kernel

private theorem box11394_0_gram17_run : box11394_0_gram16_left.bind (run row11394Orientation.signs 0 0x0) = box11394_0_gram16_left :=
  run_from_zero row11394Orientation.signs 0 box11394_0_gram16_left

private def box11394_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram16_left 0 0 5 11 (-76854227491628) false).map Grid.toRows)
private def box11394_0_gram17_left : Option (Grid 12) := box11394_0_gram17_leftRows.map Grid.ofRows
private theorem box11394_0_gram17_left_eq : splitChild? row11394Orientation.signs box11394_0_gram16_left 0 0 5 11 (-76854227491628) false = box11394_0_gram17_left := by decide +kernel

private def box11394_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram16_left 0 0 5 11 (-76854227491628) true).map Grid.toRows)
private def box11394_0_gram17_right : Option (Grid 12) := box11394_0_gram17_rightRows.map Grid.ofRows
private theorem box11394_0_gram17_right_eq : splitChild? row11394Orientation.signs box11394_0_gram16_left 0 0 5 11 (-76854227491628) true = box11394_0_gram17_right := by decide +kernel

private def box11394_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram17_left.bind (run row11394Orientation.signs 3 0x95ba65ba74b5))).map Grid.toRows)
private def box11394_0_gram18_run0 : Option (Grid 12) := box11394_0_gram18_run0Rows.map Grid.ofRows
private theorem box11394_0_gram18_run0_eq : (box11394_0_gram17_left.bind (run row11394Orientation.signs 3 0x95ba65ba74b5)) = box11394_0_gram18_run0 := by decide +kernel

private theorem box11394_0_gram18_run : box11394_0_gram17_left.bind (run row11394Orientation.signs 3 0x95ba65ba74b5) = box11394_0_gram18_run0 :=
  box11394_0_gram18_run0_eq

private def box11394_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram18_run0 0 0 5 10 (34669316230994) false).map Grid.toRows)
private def box11394_0_gram18_left : Option (Grid 12) := box11394_0_gram18_leftRows.map Grid.ofRows
private theorem box11394_0_gram18_left_eq : splitChild? row11394Orientation.signs box11394_0_gram18_run0 0 0 5 10 (34669316230994) false = box11394_0_gram18_left := by decide +kernel

private def box11394_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram18_run0 0 0 5 10 (34669316230994) true).map Grid.toRows)
private def box11394_0_gram18_right : Option (Grid 12) := box11394_0_gram18_rightRows.map Grid.ofRows
private theorem box11394_0_gram18_right_eq : splitChild? row11394Orientation.signs box11394_0_gram18_run0 0 0 5 10 (34669316230994) true = box11394_0_gram18_right := by decide +kernel

private def box11394_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram18_left.bind (run row11394Orientation.signs 16 0xba64645265ba64baa4b964b9b4a942b8b49898a6b27698a586a576a582a5a485))).map Grid.toRows)
private def box11394_0_gram19_run0 : Option (Grid 12) := box11394_0_gram19_run0Rows.map Grid.ofRows
private theorem box11394_0_gram19_run0_eq : (box11394_0_gram18_left.bind (run row11394Orientation.signs 16 0xba64645265ba64baa4b964b9b4a942b8b49898a6b27698a586a576a582a5a485)) = box11394_0_gram19_run0 := by decide +kernel

private theorem box11394_0_gram19_run : box11394_0_gram18_left.bind (run row11394Orientation.signs 16 0xba64645265ba64baa4b964b9b4a942b8b49898a6b27698a586a576a582a5a485) = box11394_0_gram19_run0 :=
  box11394_0_gram19_run0_eq

def box11394_0_gram19 : Tree 12 := .close 16 0xba64645265ba64baa4b964b9b4a942b8b49898a6b27698a586a576a582a5a485
private theorem box11394_0_gram19_checked : box11394_0_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram19_run (by decide +kernel)

private def box11394_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram18_right.bind (run row11394Orientation.signs 28 0x61a5a175617576946194519476929172645261522130321092ba42a751a721a797b574b564b592a5b495a2659254915495ba65ba42a7a7b5))).map Grid.toRows)
private def box11394_0_gram20_run0 : Option (Grid 12) := box11394_0_gram20_run0Rows.map Grid.ofRows
private theorem box11394_0_gram20_run0_eq : (box11394_0_gram18_right.bind (run row11394Orientation.signs 28 0x61a5a175617576946194519476929172645261522130321092ba42a751a721a797b574b564b592a5b495a2659254915495ba65ba42a7a7b5)) = box11394_0_gram20_run0 := by decide +kernel

private theorem box11394_0_gram20_run : box11394_0_gram18_right.bind (run row11394Orientation.signs 28 0x61a5a175617576946194519476929172645261522130321092ba42a751a721a797b574b564b592a5b495a2659254915495ba65ba42a7a7b5) = box11394_0_gram20_run0 :=
  box11394_0_gram20_run0_eq

def box11394_0_gram20 : Tree 12 := .close 28 0x61a5a175617576946194519476929172645261522130321092ba42a751a721a797b574b564b592a5b495a2659254915495ba65ba42a7a7b5
private theorem box11394_0_gram20_checked : box11394_0_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram20_run (by decide +kernel)

def box11394_0_gram18 : Tree 12 := .split 3 0x95ba65ba74b5 5 10 (34669316230994) box11394_0_gram19 box11394_0_gram20
private theorem box11394_0_gram18_checked : box11394_0_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram18_run box11394_0_gram18_left_eq box11394_0_gram18_right_eq box11394_0_gram19_checked box11394_0_gram20_checked

private def box11394_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram17_right.bind (run row11394Orientation.signs 32 0x90545062406260323241403163402130431090b840b8b49864986398609842a798a674b590858694b084986490546452324140312130432064baa4b9b4a942a7a4b574b56475324140314320a4b9b4a942a7a276a4b574b576b9a4b9b49898a698b597b586a576a595ba65ba))).map Grid.toRows)
private def box11394_0_gram21_run0 : Option (Grid 12) := box11394_0_gram21_run0Rows.map Grid.ofRows
private theorem box11394_0_gram21_run0_eq : (box11394_0_gram17_right.bind (run row11394Orientation.signs 32 0x90545062406260323241403163402130431090b840b8b49864986398609842a798a674b590858694b084986490546452324140312130432064baa4b9b4a942a7a4b574b56475324140314320a4b9b4a942a7a276a4b574b576b9a4b9b49898a698b597b586a576a595ba65ba)) = box11394_0_gram21_run0 := by decide +kernel

private def box11394_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram21_run0.bind (run row11394Orientation.signs 22 0x90545062406260323241403163402130431090b840b8b49864986398609842a798a674b590858694b0849864))).map Grid.toRows)
private def box11394_0_gram21_run32 : Option (Grid 12) := box11394_0_gram21_run32Rows.map Grid.ofRows
private theorem box11394_0_gram21_run32_eq : (box11394_0_gram21_run0.bind (run row11394Orientation.signs 22 0x90545062406260323241403163402130431090b840b8b49864986398609842a798a674b590858694b0849864)) = box11394_0_gram21_run32 := by decide +kernel

private theorem box11394_0_gram21_run : box11394_0_gram17_right.bind (run row11394Orientation.signs 54 0x90545062406260323241403163402130431090b840b8b49864986398609842a798a674b590858694b084986490546452324140312130432064baa4b9b4a942a7a4b574b56475324140314320a4b9b4a942a7a276a4b574b576b9a4b9b49898a698b597b586a576a595ba65ba) = box11394_0_gram21_run32 :=
  run_from_eq row11394Orientation.signs 32 22 0x90545062406260323241403163402130431090b840b8b49864986398609842a798a674b590858694b084986490546452324140312130432064baa4b9b4a942a7a4b574b56475324140314320a4b9b4a942a7a276a4b574b576b9a4b9b49898a698b597b586a576a595ba65ba box11394_0_gram21_run0_eq (box11394_0_gram21_run32_eq)

def box11394_0_gram21 : Tree 12 := .close 54 0x90545062406260323241403163402130431090b840b8b49864986398609842a798a674b590858694b084986490546452324140312130432064baa4b9b4a942a7a4b574b56475324140314320a4b9b4a942a7a276a4b574b576b9a4b9b49898a698b597b586a576a595ba65ba
private theorem box11394_0_gram21_checked : box11394_0_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram21_run (by decide +kernel)

def box11394_0_gram17 : Tree 12 := .split 0 0x0 5 11 (-76854227491628) box11394_0_gram18 box11394_0_gram21
private theorem box11394_0_gram17_checked : box11394_0_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram17_run box11394_0_gram17_left_eq box11394_0_gram17_right_eq box11394_0_gram18_checked box11394_0_gram21_checked

private theorem box11394_0_gram22_run : box11394_0_gram16_right.bind (run row11394Orientation.signs 0 0x0) = box11394_0_gram16_right :=
  run_from_zero row11394Orientation.signs 0 box11394_0_gram16_right

private def box11394_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram16_right 0 0 5 11 (-76854227491628) false).map Grid.toRows)
private def box11394_0_gram22_left : Option (Grid 12) := box11394_0_gram22_leftRows.map Grid.ofRows
private theorem box11394_0_gram22_left_eq : splitChild? row11394Orientation.signs box11394_0_gram16_right 0 0 5 11 (-76854227491628) false = box11394_0_gram22_left := by decide +kernel

private def box11394_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram16_right 0 0 5 11 (-76854227491628) true).map Grid.toRows)
private def box11394_0_gram22_right : Option (Grid 12) := box11394_0_gram22_rightRows.map Grid.ofRows
private theorem box11394_0_gram22_right_eq : splitChild? row11394Orientation.signs box11394_0_gram16_right 0 0 5 11 (-76854227491628) true = box11394_0_gram22_right := by decide +kernel

private def box11394_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram22_left.bind (run row11394Orientation.signs 3 0xb4a9a47574b5))).map Grid.toRows)
private def box11394_0_gram23_run0 : Option (Grid 12) := box11394_0_gram23_run0Rows.map Grid.ofRows
private theorem box11394_0_gram23_run0_eq : (box11394_0_gram22_left.bind (run row11394Orientation.signs 3 0xb4a9a47574b5)) = box11394_0_gram23_run0 := by decide +kernel

private theorem box11394_0_gram23_run : box11394_0_gram22_left.bind (run row11394Orientation.signs 3 0xb4a9a47574b5) = box11394_0_gram23_run0 :=
  box11394_0_gram23_run0_eq

private def box11394_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram23_run0 0 0 5 10 (76788192545164) false).map Grid.toRows)
private def box11394_0_gram23_left : Option (Grid 12) := box11394_0_gram23_leftRows.map Grid.ofRows
private theorem box11394_0_gram23_left_eq : splitChild? row11394Orientation.signs box11394_0_gram23_run0 0 0 5 10 (76788192545164) false = box11394_0_gram23_left := by decide +kernel

private def box11394_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram23_run0 0 0 5 10 (76788192545164) true).map Grid.toRows)
private def box11394_0_gram23_right : Option (Grid 12) := box11394_0_gram23_rightRows.map Grid.ofRows
private theorem box11394_0_gram23_right_eq : splitChild? row11394Orientation.signs box11394_0_gram23_run0 0 0 5 10 (76788192545164) true = box11394_0_gram23_right := by decide +kernel

private def box11394_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram23_left.bind (run row11394Orientation.signs 26 0xba62a2b9b2a992a7a29797b6a2b692b6b27676949254645242a7a2b697b576a5b285a475647595ba65baa7b574b5b8a574a582a5))).map Grid.toRows)
private def box11394_0_gram24_run0 : Option (Grid 12) := box11394_0_gram24_run0Rows.map Grid.ofRows
private theorem box11394_0_gram24_run0_eq : (box11394_0_gram23_left.bind (run row11394Orientation.signs 26 0xba62a2b9b2a992a7a29797b6a2b692b6b27676949254645242a7a2b697b576a5b285a475647595ba65baa7b574b5b8a574a582a5)) = box11394_0_gram24_run0 := by decide +kernel

private theorem box11394_0_gram24_run : box11394_0_gram23_left.bind (run row11394Orientation.signs 26 0xba62a2b9b2a992a7a29797b6a2b692b6b27676949254645242a7a2b697b576a5b285a475647595ba65baa7b574b5b8a574a582a5) = box11394_0_gram24_run0 :=
  box11394_0_gram24_run0_eq

def box11394_0_gram24 : Tree 12 := .close 26 0xba62a2b9b2a992a7a29797b6a2b692b6b27676949254645242a7a2b697b576a5b285a475647595ba65baa7b574b5b8a574a582a5
private theorem box11394_0_gram24_checked : box11394_0_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram24_run (by decide +kernel)

private def box11394_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram23_right.bind (run row11394Orientation.signs 12 0x65949564645295ba65ba64baa4b9b4a964a942a7b4a5a475))).map Grid.toRows)
private def box11394_0_gram25_run0 : Option (Grid 12) := box11394_0_gram25_run0Rows.map Grid.ofRows
private theorem box11394_0_gram25_run0_eq : (box11394_0_gram23_right.bind (run row11394Orientation.signs 12 0x65949564645295ba65ba64baa4b9b4a964a942a7b4a5a475)) = box11394_0_gram25_run0 := by decide +kernel

private theorem box11394_0_gram25_run : box11394_0_gram23_right.bind (run row11394Orientation.signs 12 0x65949564645295ba65ba64baa4b9b4a964a942a7b4a5a475) = box11394_0_gram25_run0 :=
  box11394_0_gram25_run0_eq

def box11394_0_gram25 : Tree 12 := .close 12 0x65949564645295ba65ba64baa4b9b4a964a942a7b4a5a475
private theorem box11394_0_gram25_checked : box11394_0_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram25_run (by decide +kernel)

def box11394_0_gram23 : Tree 12 := .split 3 0xb4a9a47574b5 5 10 (76788192545164) box11394_0_gram24 box11394_0_gram25
private theorem box11394_0_gram23_checked : box11394_0_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram23_run box11394_0_gram23_left_eq box11394_0_gram23_right_eq box11394_0_gram24_checked box11394_0_gram25_checked

private def box11394_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram22_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_0_gram26_run0 : Option (Grid 12) := box11394_0_gram26_run0Rows.map Grid.ofRows
private theorem box11394_0_gram26_run0_eq : (box11394_0_gram22_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_0_gram26_run0 := by decide +kernel

private theorem box11394_0_gram26_run : box11394_0_gram22_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_0_gram26_run0 :=
  box11394_0_gram26_run0_eq

private def box11394_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram26_run0 0 0 5 10 (76788192545164) false).map Grid.toRows)
private def box11394_0_gram26_left : Option (Grid 12) := box11394_0_gram26_leftRows.map Grid.ofRows
private theorem box11394_0_gram26_left_eq : splitChild? row11394Orientation.signs box11394_0_gram26_run0 0 0 5 10 (76788192545164) false = box11394_0_gram26_left := by decide +kernel

private def box11394_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram26_run0 0 0 5 10 (76788192545164) true).map Grid.toRows)
private def box11394_0_gram26_right : Option (Grid 12) := box11394_0_gram26_rightRows.map Grid.ofRows
private theorem box11394_0_gram26_right_eq : splitChild? row11394Orientation.signs box11394_0_gram26_run0 0 0 5 10 (76788192545164) true = box11394_0_gram26_right := by decide +kernel

private def box11394_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram26_left.bind (run row11394Orientation.signs 17 0x7065769465949764645264baa4b942b897b574b564b576a582a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_0_gram27_run0 : Option (Grid 12) := box11394_0_gram27_run0Rows.map Grid.ofRows
private theorem box11394_0_gram27_run0_eq : (box11394_0_gram26_left.bind (run row11394Orientation.signs 17 0x7065769465949764645264baa4b942b897b574b564b576a582a5b495a26595ba65ba)) = box11394_0_gram27_run0 := by decide +kernel

private theorem box11394_0_gram27_run : box11394_0_gram26_left.bind (run row11394Orientation.signs 17 0x7065769465949764645264baa4b942b897b574b564b576a582a5b495a26595ba65ba) = box11394_0_gram27_run0 :=
  box11394_0_gram27_run0_eq

def box11394_0_gram27 : Tree 12 := .close 17 0x7065769465949764645264baa4b942b897b574b564b576a582a5b495a26595ba65ba
private theorem box11394_0_gram27_checked : box11394_0_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram27_run (by decide +kernel)

private def box11394_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram26_right.bind (run row11394Orientation.signs 18 0x965292baa2b692b6b2a6b296a2969285925442b8b28686a595ba65bab4a9b8a582a5a475))).map Grid.toRows)
private def box11394_0_gram28_run0 : Option (Grid 12) := box11394_0_gram28_run0Rows.map Grid.ofRows
private theorem box11394_0_gram28_run0_eq : (box11394_0_gram26_right.bind (run row11394Orientation.signs 18 0x965292baa2b692b6b2a6b296a2969285925442b8b28686a595ba65bab4a9b8a582a5a475)) = box11394_0_gram28_run0 := by decide +kernel

private theorem box11394_0_gram28_run : box11394_0_gram26_right.bind (run row11394Orientation.signs 18 0x965292baa2b692b6b2a6b296a2969285925442b8b28686a595ba65bab4a9b8a582a5a475) = box11394_0_gram28_run0 :=
  box11394_0_gram28_run0_eq

def box11394_0_gram28 : Tree 12 := .close 18 0x965292baa2b692b6b2a6b296a2969285925442b8b28686a595ba65bab4a9b8a582a5a475
private theorem box11394_0_gram28_checked : box11394_0_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram28_run (by decide +kernel)

def box11394_0_gram26 : Tree 12 := .split 1 0x74b5 5 10 (76788192545164) box11394_0_gram27 box11394_0_gram28
private theorem box11394_0_gram26_checked : box11394_0_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram26_run box11394_0_gram26_left_eq box11394_0_gram26_right_eq box11394_0_gram27_checked box11394_0_gram28_checked

def box11394_0_gram22 : Tree 12 := .split 0 0x0 5 11 (-76854227491628) box11394_0_gram23 box11394_0_gram26
private theorem box11394_0_gram22_checked : box11394_0_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram22_run box11394_0_gram22_left_eq box11394_0_gram22_right_eq box11394_0_gram23_checked box11394_0_gram26_checked

def box11394_0_gram16 : Tree 12 := .split 1 0x50b8 5 10 (55728754388079) box11394_0_gram17 box11394_0_gram22
private theorem box11394_0_gram16_checked : box11394_0_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram16_run box11394_0_gram16_left_eq box11394_0_gram16_right_eq box11394_0_gram17_checked box11394_0_gram22_checked

private def box11394_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram15_right.bind (run row11394Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box11394_0_gram29_run0 : Option (Grid 12) := box11394_0_gram29_run0Rows.map Grid.ofRows
private theorem box11394_0_gram29_run0_eq : (box11394_0_gram15_right.bind (run row11394Orientation.signs 1 0x65ba)) = box11394_0_gram29_run0 := by decide +kernel

private theorem box11394_0_gram29_run : box11394_0_gram15_right.bind (run row11394Orientation.signs 1 0x65ba) = box11394_0_gram29_run0 :=
  box11394_0_gram29_run0_eq

private def box11394_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram29_run0 0 0 5 10 (55728754388079) false).map Grid.toRows)
private def box11394_0_gram29_left : Option (Grid 12) := box11394_0_gram29_leftRows.map Grid.ofRows
private theorem box11394_0_gram29_left_eq : splitChild? row11394Orientation.signs box11394_0_gram29_run0 0 0 5 10 (55728754388079) false = box11394_0_gram29_left := by decide +kernel

private def box11394_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram29_run0 0 0 5 10 (55728754388079) true).map Grid.toRows)
private def box11394_0_gram29_right : Option (Grid 12) := box11394_0_gram29_rightRows.map Grid.ofRows
private theorem box11394_0_gram29_right_eq : splitChild? row11394Orientation.signs box11394_0_gram29_run0 0 0 5 10 (55728754388079) true = box11394_0_gram29_right := by decide +kernel

private def box11394_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram29_left.bind (run row11394Orientation.signs 32 0x98646452649842a7a2b698a674a5b2a5749595b4869465a2645264baa4b964b942b8b49898a6b276a27698b586a576a5826565a295ba65baa2b6b27676a582a5))).map Grid.toRows)
private def box11394_0_gram30_run0 : Option (Grid 12) := box11394_0_gram30_run0Rows.map Grid.ofRows
private theorem box11394_0_gram30_run0_eq : (box11394_0_gram29_left.bind (run row11394Orientation.signs 32 0x98646452649842a7a2b698a674a5b2a5749595b4869465a2645264baa4b964b942b8b49898a6b276a27698b586a576a5826565a295ba65baa2b6b27676a582a5)) = box11394_0_gram30_run0 := by decide +kernel

private theorem box11394_0_gram30_run : box11394_0_gram29_left.bind (run row11394Orientation.signs 32 0x98646452649842a7a2b698a674a5b2a5749595b4869465a2645264baa4b964b942b8b49898a6b276a27698b586a576a5826565a295ba65baa2b6b27676a582a5) = box11394_0_gram30_run0 :=
  box11394_0_gram30_run0_eq

def box11394_0_gram30 : Tree 12 := .close 32 0x98646452649842a7a2b698a674a5b2a5749595b4869465a2645264baa4b964b942b8b49898a6b276a27698b586a576a5826565a295ba65baa2b6b27676a582a5
private theorem box11394_0_gram30_checked : box11394_0_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram30_run (by decide +kernel)

private def box11394_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram29_right.bind (run row11394Orientation.signs 3 0x765295ba65ba))).map Grid.toRows)
private def box11394_0_gram31_run0 : Option (Grid 12) := box11394_0_gram31_run0Rows.map Grid.ofRows
private theorem box11394_0_gram31_run0_eq : (box11394_0_gram29_right.bind (run row11394Orientation.signs 3 0x765295ba65ba)) = box11394_0_gram31_run0 := by decide +kernel

private theorem box11394_0_gram31_run : box11394_0_gram29_right.bind (run row11394Orientation.signs 3 0x765295ba65ba) = box11394_0_gram31_run0 :=
  box11394_0_gram31_run0_eq

private def box11394_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram31_run0 0 0 5 11 (-34691327879816) false).map Grid.toRows)
private def box11394_0_gram31_left : Option (Grid 12) := box11394_0_gram31_leftRows.map Grid.ofRows
private theorem box11394_0_gram31_left_eq : splitChild? row11394Orientation.signs box11394_0_gram31_run0 0 0 5 11 (-34691327879816) false = box11394_0_gram31_left := by decide +kernel

private def box11394_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram31_run0 0 0 5 11 (-34691327879816) true).map Grid.toRows)
private def box11394_0_gram31_right : Option (Grid 12) := box11394_0_gram31_rightRows.map Grid.ofRows
private theorem box11394_0_gram31_right_eq : splitChild? row11394Orientation.signs box11394_0_gram31_run0 0 0 5 11 (-34691327879816) true = box11394_0_gram31_right := by decide +kernel

private def box11394_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram31_left.bind (run row11394Orientation.signs 8 0x8271a2b6b2768732827176b997b587b5))).map Grid.toRows)
private def box11394_0_gram32_run0 : Option (Grid 12) := box11394_0_gram32_run0Rows.map Grid.ofRows
private theorem box11394_0_gram32_run0_eq : (box11394_0_gram31_left.bind (run row11394Orientation.signs 8 0x8271a2b6b2768732827176b997b587b5)) = box11394_0_gram32_run0 := by decide +kernel

private theorem box11394_0_gram32_run : box11394_0_gram31_left.bind (run row11394Orientation.signs 8 0x8271a2b6b2768732827176b997b587b5) = box11394_0_gram32_run0 :=
  box11394_0_gram32_run0_eq

private def box11394_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram32_run0 0 0 5 10 (76788192545164) false).map Grid.toRows)
private def box11394_0_gram32_left : Option (Grid 12) := box11394_0_gram32_leftRows.map Grid.ofRows
private theorem box11394_0_gram32_left_eq : splitChild? row11394Orientation.signs box11394_0_gram32_run0 0 0 5 10 (76788192545164) false = box11394_0_gram32_left := by decide +kernel

private def box11394_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram32_run0 0 0 5 10 (76788192545164) true).map Grid.toRows)
private def box11394_0_gram32_right : Option (Grid 12) := box11394_0_gram32_rightRows.map Grid.ofRows
private theorem box11394_0_gram32_right_eq : splitChild? row11394Orientation.signs box11394_0_gram32_run0 0 0 5 10 (76788192545164) true = box11394_0_gram32_right := by decide +kernel

private def box11394_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram32_left.bind (run row11394Orientation.signs 27 0x9684986486926452827187212130321064ba92baa4b942b821a798a6b2a664b598a586a582a5b4959285a265925495ba65ba42b882a5))).map Grid.toRows)
private def box11394_0_gram33_run0 : Option (Grid 12) := box11394_0_gram33_run0Rows.map Grid.ofRows
private theorem box11394_0_gram33_run0_eq : (box11394_0_gram32_left.bind (run row11394Orientation.signs 27 0x9684986486926452827187212130321064ba92baa4b942b821a798a6b2a664b598a586a582a5b4959285a265925495ba65ba42b882a5)) = box11394_0_gram33_run0 := by decide +kernel

private theorem box11394_0_gram33_run : box11394_0_gram32_left.bind (run row11394Orientation.signs 27 0x9684986486926452827187212130321064ba92baa4b942b821a798a6b2a664b598a586a582a5b4959285a265925495ba65ba42b882a5) = box11394_0_gram33_run0 :=
  box11394_0_gram33_run0_eq

def box11394_0_gram33 : Tree 12 := .close 27 0x9684986486926452827187212130321064ba92baa4b942b821a798a6b2a664b598a586a582a5b4959285a265925495ba65ba42b882a5
private theorem box11394_0_gram33_checked : box11394_0_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram33_run (by decide +kernel)

private def box11394_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram32_right.bind (run row11394Orientation.signs 17 0xa2b9b2a992b8a2b6b2a6b296a29698b582a59285a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_0_gram34_run0 : Option (Grid 12) := box11394_0_gram34_run0Rows.map Grid.ofRows
private theorem box11394_0_gram34_run0_eq : (box11394_0_gram32_right.bind (run row11394Orientation.signs 17 0xa2b9b2a992b8a2b6b2a6b296a29698b582a59285a265925495ba65ba42b8b8a582a5)) = box11394_0_gram34_run0 := by decide +kernel

private theorem box11394_0_gram34_run : box11394_0_gram32_right.bind (run row11394Orientation.signs 17 0xa2b9b2a992b8a2b6b2a6b296a29698b582a59285a265925495ba65ba42b8b8a582a5) = box11394_0_gram34_run0 :=
  box11394_0_gram34_run0_eq

def box11394_0_gram34 : Tree 12 := .close 17 0xa2b9b2a992b8a2b6b2a6b296a29698b582a59285a265925495ba65ba42b8b8a582a5
private theorem box11394_0_gram34_checked : box11394_0_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram34_run (by decide +kernel)

def box11394_0_gram32 : Tree 12 := .split 8 0x8271a2b6b2768732827176b997b587b5 5 10 (76788192545164) box11394_0_gram33 box11394_0_gram34
private theorem box11394_0_gram32_checked : box11394_0_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram32_run box11394_0_gram32_left_eq box11394_0_gram32_right_eq box11394_0_gram33_checked box11394_0_gram34_checked

private def box11394_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram31_right.bind (run row11394Orientation.signs 21 0x829698b582a592548652827187212130321095ba65ba92ba42b892b721a7a2b6b27697b587b582b5b275))).map Grid.toRows)
private def box11394_0_gram35_run0 : Option (Grid 12) := box11394_0_gram35_run0Rows.map Grid.ofRows
private theorem box11394_0_gram35_run0_eq : (box11394_0_gram31_right.bind (run row11394Orientation.signs 21 0x829698b582a592548652827187212130321095ba65ba92ba42b892b721a7a2b6b27697b587b582b5b275)) = box11394_0_gram35_run0 := by decide +kernel

private theorem box11394_0_gram35_run : box11394_0_gram31_right.bind (run row11394Orientation.signs 21 0x829698b582a592548652827187212130321095ba65ba92ba42b892b721a7a2b6b27697b587b582b5b275) = box11394_0_gram35_run0 :=
  box11394_0_gram35_run0_eq

def box11394_0_gram35 : Tree 12 := .close 21 0x829698b582a592548652827187212130321095ba65ba92ba42b892b721a7a2b6b27697b587b582b5b275
private theorem box11394_0_gram35_checked : box11394_0_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram35_run (by decide +kernel)

def box11394_0_gram31 : Tree 12 := .split 3 0x765295ba65ba 5 11 (-34691327879816) box11394_0_gram32 box11394_0_gram35
private theorem box11394_0_gram31_checked : box11394_0_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram31_run box11394_0_gram31_left_eq box11394_0_gram31_right_eq box11394_0_gram32_checked box11394_0_gram35_checked

def box11394_0_gram29 : Tree 12 := .split 1 0x65ba 5 10 (55728754388079) box11394_0_gram30 box11394_0_gram31
private theorem box11394_0_gram29_checked : box11394_0_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram29_run box11394_0_gram29_left_eq box11394_0_gram29_right_eq box11394_0_gram30_checked box11394_0_gram31_checked

def box11394_0_gram15 : Tree 12 := .split 0 0x0 5 11 (-55772777685722) box11394_0_gram16 box11394_0_gram29
private theorem box11394_0_gram15_checked : box11394_0_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram15_run box11394_0_gram15_left_eq box11394_0_gram15_right_eq box11394_0_gram16_checked box11394_0_gram29_checked

private def box11394_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram14_right.bind (run row11394Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box11394_0_gram36_run0 : Option (Grid 12) := box11394_0_gram36_run0Rows.map Grid.ofRows
private theorem box11394_0_gram36_run0_eq : (box11394_0_gram14_right.bind (run row11394Orientation.signs 1 0x82a5)) = box11394_0_gram36_run0 := by decide +kernel

private theorem box11394_0_gram36_run : box11394_0_gram14_right.bind (run row11394Orientation.signs 1 0x82a5) = box11394_0_gram36_run0 :=
  box11394_0_gram36_run0_eq

private def box11394_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram36_run0 0 0 5 11 (-55772777685722) false).map Grid.toRows)
private def box11394_0_gram36_left : Option (Grid 12) := box11394_0_gram36_leftRows.map Grid.ofRows
private theorem box11394_0_gram36_left_eq : splitChild? row11394Orientation.signs box11394_0_gram36_run0 0 0 5 11 (-55772777685722) false = box11394_0_gram36_left := by decide +kernel

private def box11394_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram36_run0 0 0 5 11 (-55772777685722) true).map Grid.toRows)
private def box11394_0_gram36_right : Option (Grid 12) := box11394_0_gram36_rightRows.map Grid.ofRows
private theorem box11394_0_gram36_right_eq : splitChild? row11394Orientation.signs box11394_0_gram36_run0 0 0 5 11 (-55772777685722) true = box11394_0_gram36_right := by decide +kernel

private def box11394_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram36_left.bind (run row11394Orientation.signs 32 0x4320321042b821b8b2a682a5a285b154814381b2a571827140318721213043203210b4a921b842a7a2b6b2a674b574a582a587a4b1548143a172a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_0_gram37_run0 : Option (Grid 12) := box11394_0_gram37_run0Rows.map Grid.ofRows
private theorem box11394_0_gram37_run0_eq : (box11394_0_gram36_left.bind (run row11394Orientation.signs 32 0x4320321042b821b8b2a682a5a285b154814381b2a571827140318721213043203210b4a921b842a7a2b6b2a674b574a582a587a4b1548143a172a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5)) = box11394_0_gram37_run0 := by decide +kernel

private def box11394_0_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram37_run0.bind (run row11394Orientation.signs 21 0x4320321042b821b8b2a682a5a285b154814381b2a571827140318721213043203210b4a921b842a7a2b6))).map Grid.toRows)
private def box11394_0_gram37_run32 : Option (Grid 12) := box11394_0_gram37_run32Rows.map Grid.ofRows
private theorem box11394_0_gram37_run32_eq : (box11394_0_gram37_run0.bind (run row11394Orientation.signs 21 0x4320321042b821b8b2a682a5a285b154814381b2a571827140318721213043203210b4a921b842a7a2b6)) = box11394_0_gram37_run32 := by decide +kernel

private theorem box11394_0_gram37_run : box11394_0_gram36_left.bind (run row11394Orientation.signs 53 0x4320321042b821b8b2a682a5a285b154814381b2a571827140318721213043203210b4a921b842a7a2b6b2a674b574a582a587a4b1548143a172a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5) = box11394_0_gram37_run32 :=
  run_from_eq row11394Orientation.signs 32 21 0x4320321042b821b8b2a682a5a285b154814381b2a571827140318721213043203210b4a921b842a7a2b6b2a674b574a582a587a4b1548143a172a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5 box11394_0_gram37_run0_eq (box11394_0_gram37_run32_eq)

def box11394_0_gram37 : Tree 12 := .close 53 0x4320321042b821b8b2a682a5a285b154814381b2a571827140318721213043203210b4a921b842a7a2b6b2a674b574a582a587a4b1548143a172a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b582b5b4a5
private theorem box11394_0_gram37_checked : box11394_0_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram37_run (by decide +kernel)

private theorem box11394_0_gram38_run : box11394_0_gram36_right.bind (run row11394Orientation.signs 0 0x0) = box11394_0_gram36_right :=
  run_from_zero row11394Orientation.signs 0 box11394_0_gram36_right

private def box11394_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram36_right 0 0 5 10 (139966507016419) false).map Grid.toRows)
private def box11394_0_gram38_left : Option (Grid 12) := box11394_0_gram38_leftRows.map Grid.ofRows
private theorem box11394_0_gram38_left_eq : splitChild? row11394Orientation.signs box11394_0_gram36_right 0 0 5 10 (139966507016419) false = box11394_0_gram38_left := by decide +kernel

private def box11394_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram36_right 0 0 5 10 (139966507016419) true).map Grid.toRows)
private def box11394_0_gram38_right : Option (Grid 12) := box11394_0_gram38_rightRows.map Grid.ofRows
private theorem box11394_0_gram38_right_eq : splitChild? row11394Orientation.signs box11394_0_gram36_right 0 0 5 10 (139966507016419) true = box11394_0_gram38_right := by decide +kernel

private def box11394_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram38_left.bind (run row11394Orientation.signs 13 0x3241213042b88271324142b88143438182718172875265ba82a5))).map Grid.toRows)
private def box11394_0_gram39_run0 : Option (Grid 12) := box11394_0_gram39_run0Rows.map Grid.ofRows
private theorem box11394_0_gram39_run0_eq : (box11394_0_gram38_left.bind (run row11394Orientation.signs 13 0x3241213042b88271324142b88143438182718172875265ba82a5)) = box11394_0_gram39_run0 := by decide +kernel

private theorem box11394_0_gram39_run : box11394_0_gram38_left.bind (run row11394Orientation.signs 13 0x3241213042b88271324142b88143438182718172875265ba82a5) = box11394_0_gram39_run0 :=
  box11394_0_gram39_run0_eq

private def box11394_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram39_run0 0 0 5 11 (-34691327879816) false).map Grid.toRows)
private def box11394_0_gram39_left : Option (Grid 12) := box11394_0_gram39_leftRows.map Grid.ofRows
private theorem box11394_0_gram39_left_eq : splitChild? row11394Orientation.signs box11394_0_gram39_run0 0 0 5 11 (-34691327879816) false = box11394_0_gram39_left := by decide +kernel

private def box11394_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_0_gram39_run0 0 0 5 11 (-34691327879816) true).map Grid.toRows)
private def box11394_0_gram39_right : Option (Grid 12) := box11394_0_gram39_rightRows.map Grid.ofRows
private theorem box11394_0_gram39_right_eq : splitChild? row11394Orientation.signs box11394_0_gram39_run0 0 0 5 11 (-34691327879816) true = box11394_0_gram39_right := by decide +kernel

private def box11394_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram39_left.bind (run row11394Orientation.signs 31 0x92b6b2a692a6b285a2858271872121308210321092ba21b8a2b692b6b2a682a5b1a5a285b175a17281728271213051a7a2b6b27687b576b5875232412130))).map Grid.toRows)
private def box11394_0_gram40_run0 : Option (Grid 12) := box11394_0_gram40_run0Rows.map Grid.ofRows
private theorem box11394_0_gram40_run0_eq : (box11394_0_gram39_left.bind (run row11394Orientation.signs 31 0x92b6b2a692a6b285a2858271872121308210321092ba21b8a2b692b6b2a682a5b1a5a285b175a17281728271213051a7a2b6b27687b576b5875232412130)) = box11394_0_gram40_run0 := by decide +kernel

private theorem box11394_0_gram40_run : box11394_0_gram39_left.bind (run row11394Orientation.signs 31 0x92b6b2a692a6b285a2858271872121308210321092ba21b8a2b692b6b2a682a5b1a5a285b175a17281728271213051a7a2b6b27687b576b5875232412130) = box11394_0_gram40_run0 :=
  box11394_0_gram40_run0_eq

def box11394_0_gram40 : Tree 12 := .close 31 0x92b6b2a692a6b285a2858271872121308210321092ba21b8a2b692b6b2a682a5b1a5a285b175a17281728271213051a7a2b6b27687b576b5875232412130
private theorem box11394_0_gram40_checked : box11394_0_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box11394_0_gram40_run (by decide +kernel)

private def box11394_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram39_right.bind (run row11394Orientation.signs 8 0xa28582712130321021a7a2b687b5b275))).map Grid.toRows)
private def box11394_0_gram41_run0 : Option (Grid 12) := box11394_0_gram41_run0Rows.map Grid.ofRows
private theorem box11394_0_gram41_run0_eq : (box11394_0_gram39_right.bind (run row11394Orientation.signs 8 0xa28582712130321021a7a2b687b5b275)) = box11394_0_gram41_run0 := by decide +kernel

private theorem box11394_0_gram41_run : box11394_0_gram39_right.bind (run row11394Orientation.signs 8 0xa28582712130321021a7a2b687b5b275) = box11394_0_gram41_run0 :=
  box11394_0_gram41_run0_eq

def box11394_0_gram41 : Tree 12 := .close 8 0xa28582712130321021a7a2b687b5b275
private theorem box11394_0_gram41_checked : box11394_0_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram41_run (by decide +kernel)

def box11394_0_gram39 : Tree 12 := .split 13 0x3241213042b88271324142b88143438182718172875265ba82a5 5 11 (-34691327879816) box11394_0_gram40 box11394_0_gram41
private theorem box11394_0_gram39_checked : box11394_0_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box11394_0_gram39_run box11394_0_gram39_left_eq box11394_0_gram39_right_eq box11394_0_gram40_checked box11394_0_gram41_checked

private def box11394_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_0_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_0_gram42_run0 : Option (Grid 12) := box11394_0_gram42_run0Rows.map Grid.ofRows
private theorem box11394_0_gram42_run0_eq : (box11394_0_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_0_gram42_run0 := by decide +kernel

private theorem box11394_0_gram42_run : box11394_0_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_0_gram42_run0 :=
  box11394_0_gram42_run0_eq

def box11394_0_gram42 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_0_gram42_checked : box11394_0_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_0_gram42_run (by decide +kernel)

def box11394_0_gram38 : Tree 12 := .split 0 0x0 5 10 (139966507016419) box11394_0_gram39 box11394_0_gram42
private theorem box11394_0_gram38_checked : box11394_0_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram36_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram38_run box11394_0_gram38_left_eq box11394_0_gram38_right_eq box11394_0_gram39_checked box11394_0_gram42_checked

def box11394_0_gram36 : Tree 12 := .split 1 0x82a5 5 11 (-55772777685722) box11394_0_gram37 box11394_0_gram38
private theorem box11394_0_gram36_checked : box11394_0_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram36_run box11394_0_gram36_left_eq box11394_0_gram36_right_eq box11394_0_gram37_checked box11394_0_gram38_checked

def box11394_0_gram14 : Tree 12 := .split 0 0x0 5 10 (97847630702249) box11394_0_gram15 box11394_0_gram36
private theorem box11394_0_gram14_checked : box11394_0_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_0_gram14_run box11394_0_gram14_left_eq box11394_0_gram14_right_eq box11394_0_gram15_checked box11394_0_gram36_checked

def box11394_0_gram0 : Tree 12 := .split 21 0x51a78143a172b5802130b4a9b084a57140313270a4b9b4a9a17243812130a4b9b4a9a2b6b276a184b072 5 11 (-97935677297533) box11394_0_gram1 box11394_0_gram14
private theorem box11394_0_gram0_checked : box11394_0_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_0_start = true :=
  Tree.checkToFrom_split_eq box11394_0_gram0_run box11394_0_gram0_left_eq box11394_0_gram0_right_eq box11394_0_gram1_checked box11394_0_gram14_checked

def box11394_0 : CoherenceTree 12 := .box box11394_0_gram0

theorem box11394_0_checked : box11394_0.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11394_0_gram0)
    box11394_0_start_eq box11394_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
