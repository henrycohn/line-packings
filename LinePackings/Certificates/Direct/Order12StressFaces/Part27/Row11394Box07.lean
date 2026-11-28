module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11394_7_start : Option (Grid 12) := box11394_7_startRows.map Grid.ofRows
private theorem box11394_7_start_eq : (some (angleStart row11394Pattern row11394Cuts (206373934487043, 206743370393976))) = box11394_7_start := by decide +kernel

private def box11394_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_start.bind (run row11394Orientation.signs 26 0xb580a4b9b4a951a7b0848143a1722130a57140313270a4b9b4a9a172b07243812130a4b9b4a9a2b6b276a384a1848143b372a372))).map Grid.toRows)
private def box11394_7_gram0_run0 : Option (Grid 12) := box11394_7_gram0_run0Rows.map Grid.ofRows
private theorem box11394_7_gram0_run0_eq : (box11394_7_start.bind (run row11394Orientation.signs 26 0xb580a4b9b4a951a7b0848143a1722130a57140313270a4b9b4a9a172b07243812130a4b9b4a9a2b6b276a384a1848143b372a372)) = box11394_7_gram0_run0 := by decide +kernel

private theorem box11394_7_gram0_run : box11394_7_start.bind (run row11394Orientation.signs 26 0xb580a4b9b4a951a7b0848143a1722130a57140313270a4b9b4a9a172b07243812130a4b9b4a9a2b6b276a384a1848143b372a372) = box11394_7_gram0_run0 :=
  box11394_7_gram0_run0_eq

private def box11394_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram0_run0 0 0 5 11 (-98249277953372) false).map Grid.toRows)
private def box11394_7_gram0_left : Option (Grid 12) := box11394_7_gram0_leftRows.map Grid.ofRows
private theorem box11394_7_gram0_left_eq : splitChild? row11394Orientation.signs box11394_7_gram0_run0 0 0 5 11 (-98249277953372) false = box11394_7_gram0_left := by decide +kernel

private def box11394_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram0_run0 0 0 5 11 (-98249277953372) true).map Grid.toRows)
private def box11394_7_gram0_right : Option (Grid 12) := box11394_7_gram0_rightRows.map Grid.ofRows
private theorem box11394_7_gram0_right_eq : splitChild? row11394Orientation.signs box11394_7_gram0_run0 0 0 5 11 (-98249277953372) true = box11394_7_gram0_right := by decide +kernel

private def box11394_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154))).map Grid.toRows)
private def box11394_7_gram1_run0 : Option (Grid 12) := box11394_7_gram1_run0Rows.map Grid.ofRows
private theorem box11394_7_gram1_run0_eq : (box11394_7_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154)) = box11394_7_gram1_run0 := by decide +kernel

private theorem box11394_7_gram1_run : box11394_7_gram0_left.bind (run row11394Orientation.signs 3 0xa5b874b5b154) = box11394_7_gram1_run0 :=
  box11394_7_gram1_run0_eq

private def box11394_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram1_run0 0 0 5 10 (84970316698697) false).map Grid.toRows)
private def box11394_7_gram1_left : Option (Grid 12) := box11394_7_gram1_leftRows.map Grid.ofRows
private theorem box11394_7_gram1_left_eq : splitChild? row11394Orientation.signs box11394_7_gram1_run0 0 0 5 10 (84970316698697) false = box11394_7_gram1_left := by decide +kernel

private def box11394_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram1_run0 0 0 5 10 (84970316698697) true).map Grid.toRows)
private def box11394_7_gram1_right : Option (Grid 12) := box11394_7_gram1_rightRows.map Grid.ofRows
private theorem box11394_7_gram1_right_eq : splitChild? row11394Orientation.signs box11394_7_gram1_run0 0 0 5 10 (84970316698697) true = box11394_7_gram1_right := by decide +kernel

private theorem box11394_7_gram2_run : box11394_7_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_7_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_7_gram1_left

private def box11394_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram1_left 0 0 5 11 (-136800616193668) false).map Grid.toRows)
private def box11394_7_gram2_left : Option (Grid 12) := box11394_7_gram2_leftRows.map Grid.ofRows
private theorem box11394_7_gram2_left_eq : splitChild? row11394Orientation.signs box11394_7_gram1_left 0 0 5 11 (-136800616193668) false = box11394_7_gram2_left := by decide +kernel

private def box11394_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram1_left 0 0 5 11 (-136800616193668) true).map Grid.toRows)
private def box11394_7_gram2_right : Option (Grid 12) := box11394_7_gram2_rightRows.map Grid.ofRows
private theorem box11394_7_gram2_right_eq : splitChild? row11394Orientation.signs box11394_7_gram1_left 0 0 5 11 (-136800616193668) true = box11394_7_gram2_right := by decide +kernel

private def box11394_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485))).map Grid.toRows)
private def box11394_7_gram3_run0 : Option (Grid 12) := box11394_7_gram3_run0Rows.map Grid.ofRows
private theorem box11394_7_gram3_run0_eq : (box11394_7_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485)) = box11394_7_gram3_run0 := by decide +kernel

private theorem box11394_7_gram3_run : box11394_7_gram2_left.bind (run row11394Orientation.signs 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485) = box11394_7_gram3_run0 :=
  box11394_7_gram3_run0_eq

def box11394_7_gram3 : Tree 12 := .close 16 0x43a2a372a742743232412130432042baa4b932a8a2b6b2a674b5a2b582b5b485
private theorem box11394_7_gram3_checked : box11394_7_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram3_run (by decide +kernel)

private def box11394_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram2_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_7_gram4_run0 : Option (Grid 12) := box11394_7_gram4_run0Rows.map Grid.ofRows
private theorem box11394_7_gram4_run0_eq : (box11394_7_gram2_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_7_gram4_run0 := by decide +kernel

private theorem box11394_7_gram4_run : box11394_7_gram2_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_7_gram4_run0 :=
  box11394_7_gram4_run0_eq

private def box11394_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram4_run0 0 0 5 10 (53058459085738) false).map Grid.toRows)
private def box11394_7_gram4_left : Option (Grid 12) := box11394_7_gram4_leftRows.map Grid.ofRows
private theorem box11394_7_gram4_left_eq : splitChild? row11394Orientation.signs box11394_7_gram4_run0 0 0 5 10 (53058459085738) false = box11394_7_gram4_left := by decide +kernel

private def box11394_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram4_run0 0 0 5 10 (53058459085738) true).map Grid.toRows)
private def box11394_7_gram4_right : Option (Grid 12) := box11394_7_gram4_rightRows.map Grid.ofRows
private theorem box11394_7_gram4_right_eq : splitChild? row11394Orientation.signs box11394_7_gram4_run0 0 0 5 10 (53058459085738) true = box11394_7_gram4_right := by decide +kernel

private theorem box11394_7_gram5_run : box11394_7_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_7_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_7_gram4_left

private def box11394_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram4_left 0 0 5 11 (-117524947073520) false).map Grid.toRows)
private def box11394_7_gram5_left : Option (Grid 12) := box11394_7_gram5_leftRows.map Grid.ofRows
private theorem box11394_7_gram5_left_eq : splitChild? row11394Orientation.signs box11394_7_gram4_left 0 0 5 11 (-117524947073520) false = box11394_7_gram5_left := by decide +kernel

private def box11394_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram4_left 0 0 5 11 (-117524947073520) true).map Grid.toRows)
private def box11394_7_gram5_right : Option (Grid 12) := box11394_7_gram5_rightRows.map Grid.ofRows
private theorem box11394_7_gram5_right_eq : splitChild? row11394Orientation.signs box11394_7_gram4_left 0 0 5 11 (-117524947073520) true = box11394_7_gram5_right := by decide +kernel

private def box11394_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram5_left.bind (run row11394Orientation.signs 28 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a254875340314320a4b953b853b742a7a2b6b2a687b574b5a2b582b5b485))).map Grid.toRows)
private def box11394_7_gram6_run0 : Option (Grid 12) := box11394_7_gram6_run0Rows.map Grid.ofRows
private theorem box11394_7_gram6_run0_eq : (box11394_7_gram5_left.bind (run row11394Orientation.signs 28 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a254875340314320a4b953b853b742a7a2b6b2a687b574b5a2b582b5b485)) = box11394_7_gram6_run0 := by decide +kernel

private theorem box11394_7_gram6_run : box11394_7_gram5_left.bind (run row11394Orientation.signs 28 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a254875340314320a4b953b853b742a7a2b6b2a687b574b5a2b582b5b485) = box11394_7_gram6_run0 :=
  box11394_7_gram6_run0_eq

def box11394_7_gram6 : Tree 12 := .close 28 0xa7427432324121304320a4b9b4a932a8a2b6b2a642a5a3857285a254875340314320a4b953b853b742a7a2b6b2a687b574b5a2b582b5b485
private theorem box11394_7_gram6_checked : box11394_7_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram6_run (by decide +kernel)

private def box11394_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5))).map Grid.toRows)
private def box11394_7_gram7_run0 : Option (Grid 12) := box11394_7_gram7_run0Rows.map Grid.ofRows
private theorem box11394_7_gram7_run0_eq : (box11394_7_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5)) = box11394_7_gram7_run0 := by decide +kernel

private theorem box11394_7_gram7_run : box11394_7_gram5_right.bind (run row11394Orientation.signs 2 0x427574b5) = box11394_7_gram7_run0 :=
  box11394_7_gram7_run0_eq

private def box11394_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram7_run0 0 0 5 10 (37102530279259) false).map Grid.toRows)
private def box11394_7_gram7_left : Option (Grid 12) := box11394_7_gram7_leftRows.map Grid.ofRows
private theorem box11394_7_gram7_left_eq : splitChild? row11394Orientation.signs box11394_7_gram7_run0 0 0 5 10 (37102530279259) false = box11394_7_gram7_left := by decide +kernel

private def box11394_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram7_run0 0 0 5 10 (37102530279259) true).map Grid.toRows)
private def box11394_7_gram7_right : Option (Grid 12) := box11394_7_gram7_rightRows.map Grid.ofRows
private theorem box11394_7_gram7_right_eq : splitChild? row11394Orientation.signs box11394_7_gram7_run0 0 0 5 10 (37102530279259) true = box11394_7_gram7_right := by decide +kernel

private def box11394_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram7_left.bind (run row11394Orientation.signs 9 0x9654645295ba65ba64baa4b964b9b4a9a485))).map Grid.toRows)
private def box11394_7_gram8_run0 : Option (Grid 12) := box11394_7_gram8_run0Rows.map Grid.ofRows
private theorem box11394_7_gram8_run0_eq : (box11394_7_gram7_left.bind (run row11394Orientation.signs 9 0x9654645295ba65ba64baa4b964b9b4a9a485)) = box11394_7_gram8_run0 := by decide +kernel

private theorem box11394_7_gram8_run : box11394_7_gram7_left.bind (run row11394Orientation.signs 9 0x9654645295ba65ba64baa4b964b9b4a9a485) = box11394_7_gram8_run0 :=
  box11394_7_gram8_run0_eq

def box11394_7_gram8 : Tree 12 := .close 9 0x9654645295ba65ba64baa4b964b9b4a9a485
private theorem box11394_7_gram8_checked : box11394_7_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram8_run (by decide +kernel)

private def box11394_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram7_right.bind (run row11394Orientation.signs 18 0x9654649797b664757694645242a7a497a2b697b574b576a5b2a5b495647595ba65baa7b5))).map Grid.toRows)
private def box11394_7_gram9_run0 : Option (Grid 12) := box11394_7_gram9_run0Rows.map Grid.ofRows
private theorem box11394_7_gram9_run0_eq : (box11394_7_gram7_right.bind (run row11394Orientation.signs 18 0x9654649797b664757694645242a7a497a2b697b574b576a5b2a5b495647595ba65baa7b5)) = box11394_7_gram9_run0 := by decide +kernel

private theorem box11394_7_gram9_run : box11394_7_gram7_right.bind (run row11394Orientation.signs 18 0x9654649797b664757694645242a7a497a2b697b574b576a5b2a5b495647595ba65baa7b5) = box11394_7_gram9_run0 :=
  box11394_7_gram9_run0_eq

def box11394_7_gram9 : Tree 12 := .close 18 0x9654649797b664757694645242a7a497a2b697b574b576a5b2a5b495647595ba65baa7b5
private theorem box11394_7_gram9_checked : box11394_7_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram9_run (by decide +kernel)

def box11394_7_gram7 : Tree 12 := .split 2 0x427574b5 5 10 (37102530279259) box11394_7_gram8 box11394_7_gram9
private theorem box11394_7_gram7_checked : box11394_7_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram7_run box11394_7_gram7_left_eq box11394_7_gram7_right_eq box11394_7_gram8_checked box11394_7_gram9_checked

def box11394_7_gram5 : Tree 12 := .split 0 0x0 5 11 (-117524947073520) box11394_7_gram6 box11394_7_gram7
private theorem box11394_7_gram5_checked : box11394_7_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram5_run box11394_7_gram5_left_eq box11394_7_gram5_right_eq box11394_7_gram6_checked box11394_7_gram7_checked

private def box11394_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram4_right.bind (run row11394Orientation.signs 32 0x40314021214021304320321021b8b2a682a542a5a254b15440314021213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a5b1a5a475))).map Grid.toRows)
private def box11394_7_gram10_run0 : Option (Grid 12) := box11394_7_gram10_run0Rows.map Grid.ofRows
private theorem box11394_7_gram10_run0_eq : (box11394_7_gram4_right.bind (run row11394Orientation.signs 32 0x40314021214021304320321021b8b2a682a542a5a254b15440314021213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a5b1a5a475)) = box11394_7_gram10_run0 := by decide +kernel

private def box11394_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram10_run0.bind (run row11394Orientation.signs 10 0x40314021214021304320321021b8b2a682a542a5))).map Grid.toRows)
private def box11394_7_gram10_run32 : Option (Grid 12) := box11394_7_gram10_run32Rows.map Grid.ofRows
private theorem box11394_7_gram10_run32_eq : (box11394_7_gram10_run0.bind (run row11394Orientation.signs 10 0x40314021214021304320321021b8b2a682a542a5)) = box11394_7_gram10_run32 := by decide +kernel

private theorem box11394_7_gram10_run : box11394_7_gram4_right.bind (run row11394Orientation.signs 42 0x40314021214021304320321021b8b2a682a542a5a254b15440314021213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a5b1a5a475) = box11394_7_gram10_run32 :=
  run_from_eq row11394Orientation.signs 32 10 0x40314021214021304320321021b8b2a682a542a5a254b15440314021213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a5b1a5a475 box11394_7_gram10_run0_eq (box11394_7_gram10_run32_eq)

def box11394_7_gram10 : Tree 12 := .close 42 0x40314021214021304320321021b8b2a682a542a5a254b15440314021213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a17240314320a4b9b4a942a751a7a2b6b2a6a2b5b4a5b1a5a475
private theorem box11394_7_gram10_checked : box11394_7_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram10_run (by decide +kernel)

def box11394_7_gram4 : Tree 12 := .split 1 0x74b5 5 10 (53058459085738) box11394_7_gram5 box11394_7_gram10
private theorem box11394_7_gram4_checked : box11394_7_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram4_run box11394_7_gram4_left_eq box11394_7_gram4_right_eq box11394_7_gram5_checked box11394_7_gram10_checked

def box11394_7_gram2 : Tree 12 := .split 0 0x0 5 11 (-136800616193668) box11394_7_gram3 box11394_7_gram4
private theorem box11394_7_gram2_checked : box11394_7_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram2_run box11394_7_gram2_left_eq box11394_7_gram2_right_eq box11394_7_gram3_checked box11394_7_gram4_checked

private def box11394_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram1_right.bind (run row11394Orientation.signs 17 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475))).map Grid.toRows)
private def box11394_7_gram11_run0 : Option (Grid 12) := box11394_7_gram11_run0Rows.map Grid.ofRows
private theorem box11394_7_gram11_run0_eq : (box11394_7_gram1_right.bind (run row11394Orientation.signs 17 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475)) = box11394_7_gram11_run0 := by decide +kernel

private theorem box11394_7_gram11_run : box11394_7_gram1_right.bind (run row11394Orientation.signs 17 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475) = box11394_7_gram11_run0 :=
  box11394_7_gram11_run0_eq

def box11394_7_gram11 : Tree 12 := .close 17 0x43a2a372324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475
private theorem box11394_7_gram11_checked : box11394_7_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram11_run (by decide +kernel)

def box11394_7_gram1 : Tree 12 := .split 3 0xa5b874b5b154 5 10 (84970316698697) box11394_7_gram2 box11394_7_gram11
private theorem box11394_7_gram1_checked : box11394_7_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram1_run box11394_7_gram1_left_eq box11394_7_gram1_right_eq box11394_7_gram2_checked box11394_7_gram11_checked

private theorem box11394_7_gram12_run : box11394_7_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_7_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_7_gram0_right

private def box11394_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram0_right 0 0 5 10 (98115717926131) false).map Grid.toRows)
private def box11394_7_gram12_left : Option (Grid 12) := box11394_7_gram12_leftRows.map Grid.ofRows
private theorem box11394_7_gram12_left_eq : splitChild? row11394Orientation.signs box11394_7_gram0_right 0 0 5 10 (98115717926131) false = box11394_7_gram12_left := by decide +kernel

private def box11394_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram0_right 0 0 5 10 (98115717926131) true).map Grid.toRows)
private def box11394_7_gram12_right : Option (Grid 12) := box11394_7_gram12_rightRows.map Grid.ofRows
private theorem box11394_7_gram12_right_eq : splitChild? row11394Orientation.signs box11394_7_gram0_right 0 0 5 10 (98115717926131) true = box11394_7_gram12_right := by decide +kernel

private theorem box11394_7_gram13_run : box11394_7_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_7_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_7_gram12_left

private def box11394_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram12_left 0 0 5 11 (-59697939713076) false).map Grid.toRows)
private def box11394_7_gram13_left : Option (Grid 12) := box11394_7_gram13_leftRows.map Grid.ofRows
private theorem box11394_7_gram13_left_eq : splitChild? row11394Orientation.signs box11394_7_gram12_left 0 0 5 11 (-59697939713076) false = box11394_7_gram13_left := by decide +kernel

private def box11394_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram12_left 0 0 5 11 (-59697939713076) true).map Grid.toRows)
private def box11394_7_gram13_right : Option (Grid 12) := box11394_7_gram13_rightRows.map Grid.ofRows
private theorem box11394_7_gram13_right_eq : splitChild? row11394Orientation.signs box11394_7_gram12_left 0 0 5 11 (-59697939713076) true = box11394_7_gram13_right := by decide +kernel

private theorem box11394_7_gram14_run : box11394_7_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_7_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_7_gram13_left

private def box11394_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram13_left 0 0 5 10 (59631159699455) false).map Grid.toRows)
private def box11394_7_gram14_left : Option (Grid 12) := box11394_7_gram14_leftRows.map Grid.ofRows
private theorem box11394_7_gram14_left_eq : splitChild? row11394Orientation.signs box11394_7_gram13_left 0 0 5 10 (59631159699455) false = box11394_7_gram14_left := by decide +kernel

private def box11394_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram13_left 0 0 5 10 (59631159699455) true).map Grid.toRows)
private def box11394_7_gram14_right : Option (Grid 12) := box11394_7_gram14_rightRows.map Grid.ofRows
private theorem box11394_7_gram14_right_eq : splitChild? row11394Orientation.signs box11394_7_gram13_left 0 0 5 10 (59631159699455) true = box11394_7_gram14_right := by decide +kernel

private theorem box11394_7_gram15_run : box11394_7_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_7_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_7_gram14_left

private def box11394_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram14_left 0 0 5 11 (-78973608833224) false).map Grid.toRows)
private def box11394_7_gram15_left : Option (Grid 12) := box11394_7_gram15_leftRows.map Grid.ofRows
private theorem box11394_7_gram15_left_eq : splitChild? row11394Orientation.signs box11394_7_gram14_left 0 0 5 11 (-78973608833224) false = box11394_7_gram15_left := by decide +kernel

private def box11394_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram14_left 0 0 5 11 (-78973608833224) true).map Grid.toRows)
private def box11394_7_gram15_right : Option (Grid 12) := box11394_7_gram15_rightRows.map Grid.ofRows
private theorem box11394_7_gram15_right_eq : splitChild? row11394Orientation.signs box11394_7_gram14_left 0 0 5 11 (-78973608833224) true = box11394_7_gram15_right := by decide +kernel

private def box11394_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram15_left.bind (run row11394Orientation.signs 3 0x427565ba74b5))).map Grid.toRows)
private def box11394_7_gram16_run0 : Option (Grid 12) := box11394_7_gram16_run0Rows.map Grid.ofRows
private theorem box11394_7_gram16_run0_eq : (box11394_7_gram15_left.bind (run row11394Orientation.signs 3 0x427565ba74b5)) = box11394_7_gram16_run0 := by decide +kernel

private theorem box11394_7_gram16_run : box11394_7_gram15_left.bind (run row11394Orientation.signs 3 0x427565ba74b5) = box11394_7_gram16_run0 :=
  box11394_7_gram16_run0_eq

private def box11394_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram16_run0 0 0 5 10 (40388880586117) false).map Grid.toRows)
private def box11394_7_gram16_left : Option (Grid 12) := box11394_7_gram16_leftRows.map Grid.ofRows
private theorem box11394_7_gram16_left_eq : splitChild? row11394Orientation.signs box11394_7_gram16_run0 0 0 5 10 (40388880586117) false = box11394_7_gram16_left := by decide +kernel

private def box11394_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram16_run0 0 0 5 10 (40388880586117) true).map Grid.toRows)
private def box11394_7_gram16_right : Option (Grid 12) := box11394_7_gram16_rightRows.map Grid.ofRows
private theorem box11394_7_gram16_right_eq : splitChild? row11394Orientation.signs box11394_7_gram16_run0 0 0 5 10 (40388880586117) true = box11394_7_gram16_right := by decide +kernel

private def box11394_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram16_left.bind (run row11394Orientation.signs 22 0x645264a9a498649842a7a4b698a6b496849674b598a586a59864645295ba65ba64baa4b964b9b4a986a5a485))).map Grid.toRows)
private def box11394_7_gram17_run0 : Option (Grid 12) := box11394_7_gram17_run0Rows.map Grid.ofRows
private theorem box11394_7_gram17_run0_eq : (box11394_7_gram16_left.bind (run row11394Orientation.signs 22 0x645264a9a498649842a7a4b698a6b496849674b598a586a59864645295ba65ba64baa4b964b9b4a986a5a485)) = box11394_7_gram17_run0 := by decide +kernel

private theorem box11394_7_gram17_run : box11394_7_gram16_left.bind (run row11394Orientation.signs 22 0x645264a9a498649842a7a4b698a6b496849674b598a586a59864645295ba65ba64baa4b964b9b4a986a5a485) = box11394_7_gram17_run0 :=
  box11394_7_gram17_run0_eq

def box11394_7_gram17 : Tree 12 := .close 22 0x645264a9a498649842a7a4b698a6b496849674b598a586a59864645295ba65ba64baa4b964b9b4a986a5a485
private theorem box11394_7_gram17_checked : box11394_7_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram17_run (by decide +kernel)

private def box11394_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram16_right.bind (run row11394Orientation.signs 19 0x7065769465949764645264ba64a742a76475a4b997b574b576a5b495a26595ba65baa7b574a5))).map Grid.toRows)
private def box11394_7_gram18_run0 : Option (Grid 12) := box11394_7_gram18_run0Rows.map Grid.ofRows
private theorem box11394_7_gram18_run0_eq : (box11394_7_gram16_right.bind (run row11394Orientation.signs 19 0x7065769465949764645264ba64a742a76475a4b997b574b576a5b495a26595ba65baa7b574a5)) = box11394_7_gram18_run0 := by decide +kernel

private theorem box11394_7_gram18_run : box11394_7_gram16_right.bind (run row11394Orientation.signs 19 0x7065769465949764645264ba64a742a76475a4b997b574b576a5b495a26595ba65baa7b574a5) = box11394_7_gram18_run0 :=
  box11394_7_gram18_run0_eq

def box11394_7_gram18 : Tree 12 := .close 19 0x7065769465949764645264ba64a742a76475a4b997b574b576a5b495a26595ba65baa7b574a5
private theorem box11394_7_gram18_checked : box11394_7_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram18_run (by decide +kernel)

def box11394_7_gram16 : Tree 12 := .split 3 0x427565ba74b5 5 10 (40388880586117) box11394_7_gram17 box11394_7_gram18
private theorem box11394_7_gram16_checked : box11394_7_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram16_run box11394_7_gram16_left_eq box11394_7_gram16_right_eq box11394_7_gram17_checked box11394_7_gram18_checked

private def box11394_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba))).map Grid.toRows)
private def box11394_7_gram19_run0 : Option (Grid 12) := box11394_7_gram19_run0Rows.map Grid.ofRows
private theorem box11394_7_gram19_run0_eq : (box11394_7_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba)) = box11394_7_gram19_run0 := by decide +kernel

private theorem box11394_7_gram19_run : box11394_7_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba) = box11394_7_gram19_run0 :=
  box11394_7_gram19_run0_eq

private def box11394_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram19_run0 0 0 5 10 (40388880586117) false).map Grid.toRows)
private def box11394_7_gram19_left : Option (Grid 12) := box11394_7_gram19_leftRows.map Grid.ofRows
private theorem box11394_7_gram19_left_eq : splitChild? row11394Orientation.signs box11394_7_gram19_run0 0 0 5 10 (40388880586117) false = box11394_7_gram19_left := by decide +kernel

private def box11394_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram19_run0 0 0 5 10 (40388880586117) true).map Grid.toRows)
private def box11394_7_gram19_right : Option (Grid 12) := box11394_7_gram19_rightRows.map Grid.ofRows
private theorem box11394_7_gram19_right_eq : splitChild? row11394Orientation.signs box11394_7_gram19_run0 0 0 5 10 (40388880586117) true = box11394_7_gram19_right := by decide +kernel

private def box11394_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram19_left.bind (run row11394Orientation.signs 18 0x96849864645298ba86ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5))).map Grid.toRows)
private def box11394_7_gram20_run0 : Option (Grid 12) := box11394_7_gram20_run0Rows.map Grid.ofRows
private theorem box11394_7_gram20_run0_eq : (box11394_7_gram19_left.bind (run row11394Orientation.signs 18 0x96849864645298ba86ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5)) = box11394_7_gram20_run0 := by decide +kernel

private theorem box11394_7_gram20_run : box11394_7_gram19_left.bind (run row11394Orientation.signs 18 0x96849864645298ba86ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5) = box11394_7_gram20_run0 :=
  box11394_7_gram20_run0_eq

def box11394_7_gram20 : Tree 12 := .close 18 0x96849864645298ba86ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5
private theorem box11394_7_gram20_checked : box11394_7_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram20_run (by decide +kernel)

private def box11394_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram19_right.bind (run row11394Orientation.signs 23 0x829682a58295a26586946594986495649254645264baa4b942a798a6a4b574b564b598a586a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_7_gram21_run0 : Option (Grid 12) := box11394_7_gram21_run0Rows.map Grid.ofRows
private theorem box11394_7_gram21_run0_eq : (box11394_7_gram19_right.bind (run row11394Orientation.signs 23 0x829682a58295a26586946594986495649254645264baa4b942a798a6a4b574b564b598a586a5b495a26595ba65ba)) = box11394_7_gram21_run0 := by decide +kernel

private theorem box11394_7_gram21_run : box11394_7_gram19_right.bind (run row11394Orientation.signs 23 0x829682a58295a26586946594986495649254645264baa4b942a798a6a4b574b564b598a586a5b495a26595ba65ba) = box11394_7_gram21_run0 :=
  box11394_7_gram21_run0_eq

def box11394_7_gram21 : Tree 12 := .close 23 0x829682a58295a26586946594986495649254645264baa4b942a798a6a4b574b564b598a586a5b495a26595ba65ba
private theorem box11394_7_gram21_checked : box11394_7_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram21_run (by decide +kernel)

def box11394_7_gram19 : Tree 12 := .split 2 0x95ba65ba 5 10 (40388880586117) box11394_7_gram20 box11394_7_gram21
private theorem box11394_7_gram19_checked : box11394_7_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram19_run box11394_7_gram19_left_eq box11394_7_gram19_right_eq box11394_7_gram20_checked box11394_7_gram21_checked

def box11394_7_gram15 : Tree 12 := .split 0 0x0 5 11 (-78973608833224) box11394_7_gram16 box11394_7_gram19
private theorem box11394_7_gram15_checked : box11394_7_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram15_run box11394_7_gram15_left_eq box11394_7_gram15_right_eq box11394_7_gram16_checked box11394_7_gram19_checked

private def box11394_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram14_right.bind (run row11394Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11394_7_gram22_run0 : Option (Grid 12) := box11394_7_gram22_run0Rows.map Grid.ofRows
private theorem box11394_7_gram22_run0_eq : (box11394_7_gram14_right.bind (run row11394Orientation.signs 1 0x74a5)) = box11394_7_gram22_run0 := by decide +kernel

private theorem box11394_7_gram22_run : box11394_7_gram14_right.bind (run row11394Orientation.signs 1 0x74a5) = box11394_7_gram22_run0 :=
  box11394_7_gram22_run0_eq

private def box11394_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram22_run0 0 0 5 11 (-78973608833224) false).map Grid.toRows)
private def box11394_7_gram22_left : Option (Grid 12) := box11394_7_gram22_leftRows.map Grid.ofRows
private theorem box11394_7_gram22_left_eq : splitChild? row11394Orientation.signs box11394_7_gram22_run0 0 0 5 11 (-78973608833224) false = box11394_7_gram22_left := by decide +kernel

private def box11394_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram22_run0 0 0 5 11 (-78973608833224) true).map Grid.toRows)
private def box11394_7_gram22_right : Option (Grid 12) := box11394_7_gram22_rightRows.map Grid.ofRows
private theorem box11394_7_gram22_right_eq : splitChild? row11394Orientation.signs box11394_7_gram22_run0 0 0 5 11 (-78973608833224) true = box11394_7_gram22_right := by decide +kernel

private def box11394_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram22_left.bind (run row11394Orientation.signs 32 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a5a475324140312130432042a7a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47574b5))).map Grid.toRows)
private def box11394_7_gram23_run0 : Option (Grid 12) := box11394_7_gram23_run0Rows.map Grid.ofRows
private theorem box11394_7_gram23_run0_eq : (box11394_7_gram22_left.bind (run row11394Orientation.signs 32 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a5a475324140312130432042a7a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47574b5)) = box11394_7_gram23_run0 := by decide +kernel

private def box11394_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram23_run0.bind (run row11394Orientation.signs 9 0xb4a942a782a5a475324140312130432042a7))).map Grid.toRows)
private def box11394_7_gram23_run32 : Option (Grid 12) := box11394_7_gram23_run32Rows.map Grid.ofRows
private theorem box11394_7_gram23_run32_eq : (box11394_7_gram23_run0.bind (run row11394Orientation.signs 9 0xb4a942a782a5a475324140312130432042a7)) = box11394_7_gram23_run32 := by decide +kernel

private theorem box11394_7_gram23_run : box11394_7_gram22_left.bind (run row11394Orientation.signs 41 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a5a475324140312130432042a7a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47574b5) = box11394_7_gram23_run32 :=
  run_from_eq row11394Orientation.signs 32 9 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a5a475324140312130432042a7a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47574b5 box11394_7_gram23_run0_eq (box11394_7_gram23_run32_eq)

private def box11394_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram23_run32 0 0 5 10 (78873438812793) false).map Grid.toRows)
private def box11394_7_gram23_left : Option (Grid 12) := box11394_7_gram23_leftRows.map Grid.ofRows
private theorem box11394_7_gram23_left_eq : splitChild? row11394Orientation.signs box11394_7_gram23_run32 0 0 5 10 (78873438812793) false = box11394_7_gram23_left := by decide +kernel

private def box11394_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram23_run32 0 0 5 10 (78873438812793) true).map Grid.toRows)
private def box11394_7_gram23_right : Option (Grid 12) := box11394_7_gram23_rightRows.map Grid.ofRows
private theorem box11394_7_gram23_right_eq : splitChild? row11394Orientation.signs box11394_7_gram23_run32 0 0 5 10 (78873438812793) true = box11394_7_gram23_right := by decide +kernel

private def box11394_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram23_left.bind (run row11394Orientation.signs 32 0x9654659264ba92ba92b6b2856475769492546452421082a540312130432042a7a2969254324140312130432042a7a2b692b697b5b285a4756475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320))).map Grid.toRows)
private def box11394_7_gram24_run0 : Option (Grid 12) := box11394_7_gram24_run0Rows.map Grid.ofRows
private theorem box11394_7_gram24_run0_eq : (box11394_7_gram23_left.bind (run row11394Orientation.signs 32 0x9654659264ba92ba92b6b2856475769492546452421082a540312130432042a7a2969254324140312130432042a7a2b692b697b5b285a4756475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320)) = box11394_7_gram24_run0 := by decide +kernel

private def box11394_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram24_run0.bind (run row11394Orientation.signs 15 0x9654659264ba92ba92b6b2856475769492546452421082a5403121304320))).map Grid.toRows)
private def box11394_7_gram24_run32 : Option (Grid 12) := box11394_7_gram24_run32Rows.map Grid.ofRows
private theorem box11394_7_gram24_run32_eq : (box11394_7_gram24_run0.bind (run row11394Orientation.signs 15 0x9654659264ba92ba92b6b2856475769492546452421082a5403121304320)) = box11394_7_gram24_run32 := by decide +kernel

private theorem box11394_7_gram24_run : box11394_7_gram23_left.bind (run row11394Orientation.signs 47 0x9654659264ba92ba92b6b2856475769492546452421082a540312130432042a7a2969254324140312130432042a7a2b692b697b5b285a4756475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320) = box11394_7_gram24_run32 :=
  run_from_eq row11394Orientation.signs 32 15 0x9654659264ba92ba92b6b2856475769492546452421082a540312130432042a7a2969254324140312130432042a7a2b692b697b5b285a4756475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320 box11394_7_gram24_run0_eq (box11394_7_gram24_run32_eq)

def box11394_7_gram24 : Tree 12 := .close 47 0x9654659264ba92ba92b6b2856475769492546452421082a540312130432042a7a2969254324140312130432042a7a2b692b697b5b285a4756475324140312130432095ba65ba42a7a2b6a7b574b5b8a574a582a5b2853241403121304320
private theorem box11394_7_gram24_checked : box11394_7_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram24_run (by decide +kernel)

private def box11394_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram23_right.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a254925495ba92baa4b942b8a2b692b6b2a6a2b5b4a582a5))).map Grid.toRows)
private def box11394_7_gram25_run0 : Option (Grid 12) := box11394_7_gram25_run0Rows.map Grid.ofRows
private theorem box11394_7_gram25_run0_eq : (box11394_7_gram23_right.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a254925495ba92baa4b942b8a2b692b6b2a6a2b5b4a582a5)) = box11394_7_gram25_run0 := by decide +kernel

private theorem box11394_7_gram25_run : box11394_7_gram23_right.bind (run row11394Orientation.signs 15 0xa2b6b2a6a296a254925495ba92baa4b942b8a2b692b6b2a6a2b5b4a582a5) = box11394_7_gram25_run0 :=
  box11394_7_gram25_run0_eq

def box11394_7_gram25 : Tree 12 := .close 15 0xa2b6b2a6a296a254925495ba92baa4b942b8a2b692b6b2a6a2b5b4a582a5
private theorem box11394_7_gram25_checked : box11394_7_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram25_run (by decide +kernel)

def box11394_7_gram23 : Tree 12 := .split 41 0xb4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a982a5a475324140312130432042a7a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47574b5 5 10 (78873438812793) box11394_7_gram24 box11394_7_gram25
private theorem box11394_7_gram23_checked : box11394_7_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram23_run box11394_7_gram23_left_eq box11394_7_gram23_right_eq box11394_7_gram24_checked box11394_7_gram25_checked

private def box11394_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5))).map Grid.toRows)
private def box11394_7_gram26_run0 : Option (Grid 12) := box11394_7_gram26_run0Rows.map Grid.ofRows
private theorem box11394_7_gram26_run0_eq : (box11394_7_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5)) = box11394_7_gram26_run0 := by decide +kernel

private theorem box11394_7_gram26_run : box11394_7_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5) = box11394_7_gram26_run0 :=
  box11394_7_gram26_run0_eq

private def box11394_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram26_run0 0 0 5 10 (78873438812793) false).map Grid.toRows)
private def box11394_7_gram26_left : Option (Grid 12) := box11394_7_gram26_leftRows.map Grid.ofRows
private theorem box11394_7_gram26_left_eq : splitChild? row11394Orientation.signs box11394_7_gram26_run0 0 0 5 10 (78873438812793) false = box11394_7_gram26_left := by decide +kernel

private def box11394_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram26_run0 0 0 5 10 (78873438812793) true).map Grid.toRows)
private def box11394_7_gram26_right : Option (Grid 12) := box11394_7_gram26_rightRows.map Grid.ofRows
private theorem box11394_7_gram26_right_eq : splitChild? row11394Orientation.signs box11394_7_gram26_run0 0 0 5 10 (78873438812793) true = box11394_7_gram26_right := by decide +kernel

private def box11394_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram26_left.bind (run row11394Orientation.signs 25 0x76949764765476926592645264ba92ba42a7b296a2969285a4756475925442b8b27697b574b576a582a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_7_gram27_run0 : Option (Grid 12) := box11394_7_gram27_run0Rows.map Grid.ofRows
private theorem box11394_7_gram27_run0_eq : (box11394_7_gram26_left.bind (run row11394Orientation.signs 25 0x76949764765476926592645264ba92ba42a7b296a2969285a4756475925442b8b27697b574b576a582a5b495a26595ba65ba)) = box11394_7_gram27_run0 := by decide +kernel

private theorem box11394_7_gram27_run : box11394_7_gram26_left.bind (run row11394Orientation.signs 25 0x76949764765476926592645264ba92ba42a7b296a2969285a4756475925442b8b27697b574b576a582a5b495a26595ba65ba) = box11394_7_gram27_run0 :=
  box11394_7_gram27_run0_eq

def box11394_7_gram27 : Tree 12 := .close 25 0x76949764765476926592645264ba92ba42a7b296a2969285a4756475925442b8b27697b574b576a582a5b495a26595ba65ba
private theorem box11394_7_gram27_checked : box11394_7_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram27_run (by decide +kernel)

private def box11394_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram26_right.bind (run row11394Orientation.signs 24 0x72a9a29692869285986282a5a296925442b8a2b692b6b28682a5a2b6b28698b597b586a595ba65bab4a9b8a582a5a475))).map Grid.toRows)
private def box11394_7_gram28_run0 : Option (Grid 12) := box11394_7_gram28_run0Rows.map Grid.ofRows
private theorem box11394_7_gram28_run0_eq : (box11394_7_gram26_right.bind (run row11394Orientation.signs 24 0x72a9a29692869285986282a5a296925442b8a2b692b6b28682a5a2b6b28698b597b586a595ba65bab4a9b8a582a5a475)) = box11394_7_gram28_run0 := by decide +kernel

private theorem box11394_7_gram28_run : box11394_7_gram26_right.bind (run row11394Orientation.signs 24 0x72a9a29692869285986282a5a296925442b8a2b692b6b28682a5a2b6b28698b597b586a595ba65bab4a9b8a582a5a475) = box11394_7_gram28_run0 :=
  box11394_7_gram28_run0_eq

def box11394_7_gram28 : Tree 12 := .close 24 0x72a9a29692869285986282a5a296925442b8a2b692b6b28682a5a2b6b28698b597b586a595ba65bab4a9b8a582a5a475
private theorem box11394_7_gram28_checked : box11394_7_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram28_run (by decide +kernel)

def box11394_7_gram26 : Tree 12 := .split 2 0x74b582b5 5 10 (78873438812793) box11394_7_gram27 box11394_7_gram28
private theorem box11394_7_gram26_checked : box11394_7_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram26_run box11394_7_gram26_left_eq box11394_7_gram26_right_eq box11394_7_gram27_checked box11394_7_gram28_checked

def box11394_7_gram22 : Tree 12 := .split 1 0x74a5 5 11 (-78973608833224) box11394_7_gram23 box11394_7_gram26
private theorem box11394_7_gram22_checked : box11394_7_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram22_run box11394_7_gram22_left_eq box11394_7_gram22_right_eq box11394_7_gram23_checked box11394_7_gram26_checked

def box11394_7_gram14 : Tree 12 := .split 0 0x0 5 10 (59631159699455) box11394_7_gram15 box11394_7_gram22
private theorem box11394_7_gram14_checked : box11394_7_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram14_run box11394_7_gram14_left_eq box11394_7_gram14_right_eq box11394_7_gram15_checked box11394_7_gram22_checked

private theorem box11394_7_gram29_run : box11394_7_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_7_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_7_gram13_right

private def box11394_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram13_right 0 0 5 10 (59631159699455) false).map Grid.toRows)
private def box11394_7_gram29_left : Option (Grid 12) := box11394_7_gram29_leftRows.map Grid.ofRows
private theorem box11394_7_gram29_left_eq : splitChild? row11394Orientation.signs box11394_7_gram13_right 0 0 5 10 (59631159699455) false = box11394_7_gram29_left := by decide +kernel

private def box11394_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram13_right 0 0 5 10 (59631159699455) true).map Grid.toRows)
private def box11394_7_gram29_right : Option (Grid 12) := box11394_7_gram29_rightRows.map Grid.ofRows
private theorem box11394_7_gram29_right_eq : splitChild? row11394Orientation.signs box11394_7_gram13_right 0 0 5 10 (59631159699455) true = box11394_7_gram29_right := by decide +kernel

private def box11394_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram29_left.bind (run row11394Orientation.signs 24 0x5062a4b9b498609898a6b27686a5905465a25062a27695b476b9b49898a698b597b586a576a59085607295ba65ba82a5))).map Grid.toRows)
private def box11394_7_gram30_run0 : Option (Grid 12) := box11394_7_gram30_run0Rows.map Grid.ofRows
private theorem box11394_7_gram30_run0_eq : (box11394_7_gram29_left.bind (run row11394Orientation.signs 24 0x5062a4b9b498609898a6b27686a5905465a25062a27695b476b9b49898a698b597b586a576a59085607295ba65ba82a5)) = box11394_7_gram30_run0 := by decide +kernel

private theorem box11394_7_gram30_run : box11394_7_gram29_left.bind (run row11394Orientation.signs 24 0x5062a4b9b498609898a6b27686a5905465a25062a27695b476b9b49898a698b597b586a576a59085607295ba65ba82a5) = box11394_7_gram30_run0 :=
  box11394_7_gram30_run0_eq

private def box11394_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram30_run0 0 0 5 11 (-40422270592928) false).map Grid.toRows)
private def box11394_7_gram30_left : Option (Grid 12) := box11394_7_gram30_leftRows.map Grid.ofRows
private theorem box11394_7_gram30_left_eq : splitChild? row11394Orientation.signs box11394_7_gram30_run0 0 0 5 11 (-40422270592928) false = box11394_7_gram30_left := by decide +kernel

private def box11394_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram30_run0 0 0 5 11 (-40422270592928) true).map Grid.toRows)
private def box11394_7_gram30_right : Option (Grid 12) := box11394_7_gram30_rightRows.map Grid.ofRows
private theorem box11394_7_gram30_right_eq : splitChild? row11394Orientation.signs box11394_7_gram30_run0 0 0 5 11 (-40422270592928) true = box11394_7_gram30_right := by decide +kernel

private def box11394_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram30_left.bind (run row11394Orientation.signs 32 0x6452654242bab4a964a9a4986498a4b698a6b2a6b4968496a29684b58694986492546452985064ba92baa4b9b4a942a792a6a276a4b574b59054506276b9a4b9b4a9609898b597b5a4b5908595b4905495ba65baa4b9b4a9a4b564b5))).map Grid.toRows)
private def box11394_7_gram31_run0 : Option (Grid 12) := box11394_7_gram31_run0Rows.map Grid.ofRows
private theorem box11394_7_gram31_run0_eq : (box11394_7_gram30_left.bind (run row11394Orientation.signs 32 0x6452654242bab4a964a9a4986498a4b698a6b2a6b4968496a29684b58694986492546452985064ba92baa4b9b4a942a792a6a276a4b574b59054506276b9a4b9b4a9609898b597b5a4b5908595b4905495ba65baa4b9b4a9a4b564b5)) = box11394_7_gram31_run0 := by decide +kernel

private def box11394_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram31_run0.bind (run row11394Orientation.signs 14 0x6452654242bab4a964a9a4986498a4b698a6b2a6b4968496a29684b5))).map Grid.toRows)
private def box11394_7_gram31_run32 : Option (Grid 12) := box11394_7_gram31_run32Rows.map Grid.ofRows
private theorem box11394_7_gram31_run32_eq : (box11394_7_gram31_run0.bind (run row11394Orientation.signs 14 0x6452654242bab4a964a9a4986498a4b698a6b2a6b4968496a29684b5)) = box11394_7_gram31_run32 := by decide +kernel

private theorem box11394_7_gram31_run : box11394_7_gram30_left.bind (run row11394Orientation.signs 46 0x6452654242bab4a964a9a4986498a4b698a6b2a6b4968496a29684b58694986492546452985064ba92baa4b9b4a942a792a6a276a4b574b59054506276b9a4b9b4a9609898b597b5a4b5908595b4905495ba65baa4b9b4a9a4b564b5) = box11394_7_gram31_run32 :=
  run_from_eq row11394Orientation.signs 32 14 0x6452654242bab4a964a9a4986498a4b698a6b2a6b4968496a29684b58694986492546452985064ba92baa4b9b4a942a792a6a276a4b574b59054506276b9a4b9b4a9609898b597b5a4b5908595b4905495ba65baa4b9b4a9a4b564b5 box11394_7_gram31_run0_eq (box11394_7_gram31_run32_eq)

def box11394_7_gram31 : Tree 12 := .close 46 0x6452654242bab4a964a9a4986498a4b698a6b2a6b4968496a29684b58694986492546452985064ba92baa4b9b4a942a792a6a276a4b574b59054506276b9a4b9b4a9609898b597b5a4b5908595b4905495ba65baa4b9b4a9a4b564b5
private theorem box11394_7_gram31_checked : box11394_7_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram31_run (by decide +kernel)

private def box11394_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram30_right.bind (run row11394Orientation.signs 25 0x928698b5b895829595b48694986492548652645298ba95ba65ba64baa4b964b9b4a942b8a5b7a4b584b582b5b8a5b49595b4))).map Grid.toRows)
private def box11394_7_gram32_run0 : Option (Grid 12) := box11394_7_gram32_run0Rows.map Grid.ofRows
private theorem box11394_7_gram32_run0_eq : (box11394_7_gram30_right.bind (run row11394Orientation.signs 25 0x928698b5b895829595b48694986492548652645298ba95ba65ba64baa4b964b9b4a942b8a5b7a4b584b582b5b8a5b49595b4)) = box11394_7_gram32_run0 := by decide +kernel

private theorem box11394_7_gram32_run : box11394_7_gram30_right.bind (run row11394Orientation.signs 25 0x928698b5b895829595b48694986492548652645298ba95ba65ba64baa4b964b9b4a942b8a5b7a4b584b582b5b8a5b49595b4) = box11394_7_gram32_run0 :=
  box11394_7_gram32_run0_eq

def box11394_7_gram32 : Tree 12 := .close 25 0x928698b5b895829595b48694986492548652645298ba95ba65ba64baa4b964b9b4a942b8a5b7a4b584b582b5b8a5b49595b4
private theorem box11394_7_gram32_checked : box11394_7_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram32_run (by decide +kernel)

def box11394_7_gram30 : Tree 12 := .split 24 0x5062a4b9b498609898a6b27686a5905465a25062a27695b476b9b49898a698b597b586a576a59085607295ba65ba82a5 5 11 (-40422270592928) box11394_7_gram31 box11394_7_gram32
private theorem box11394_7_gram30_checked : box11394_7_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram30_run box11394_7_gram30_left_eq box11394_7_gram30_right_eq box11394_7_gram31_checked box11394_7_gram32_checked

private def box11394_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram29_right.bind (run row11394Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box11394_7_gram33_run0 : Option (Grid 12) := box11394_7_gram33_run0Rows.map Grid.ofRows
private theorem box11394_7_gram33_run0_eq : (box11394_7_gram29_right.bind (run row11394Orientation.signs 1 0x65ba)) = box11394_7_gram33_run0 := by decide +kernel

private theorem box11394_7_gram33_run : box11394_7_gram29_right.bind (run row11394Orientation.signs 1 0x65ba) = box11394_7_gram33_run0 :=
  box11394_7_gram33_run0_eq

private def box11394_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram33_run0 0 0 5 11 (-40422270592928) false).map Grid.toRows)
private def box11394_7_gram33_left : Option (Grid 12) := box11394_7_gram33_leftRows.map Grid.ofRows
private theorem box11394_7_gram33_left_eq : splitChild? row11394Orientation.signs box11394_7_gram33_run0 0 0 5 11 (-40422270592928) false = box11394_7_gram33_left := by decide +kernel

private def box11394_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram33_run0 0 0 5 11 (-40422270592928) true).map Grid.toRows)
private def box11394_7_gram33_right : Option (Grid 12) := box11394_7_gram33_rightRows.map Grid.ofRows
private theorem box11394_7_gram33_right_eq : splitChild? row11394Orientation.signs box11394_7_gram33_run0 0 0 5 11 (-40422270592928) true = box11394_7_gram33_right := by decide +kernel

private def box11394_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram33_left.bind (run row11394Orientation.signs 2 0x873287b5))).map Grid.toRows)
private def box11394_7_gram34_run0 : Option (Grid 12) := box11394_7_gram34_run0Rows.map Grid.ofRows
private theorem box11394_7_gram34_run0_eq : (box11394_7_gram33_left.bind (run row11394Orientation.signs 2 0x873287b5)) = box11394_7_gram34_run0 := by decide +kernel

private theorem box11394_7_gram34_run : box11394_7_gram33_left.bind (run row11394Orientation.signs 2 0x873287b5) = box11394_7_gram34_run0 :=
  box11394_7_gram34_run0_eq

private def box11394_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram34_run0 0 0 5 10 (78873438812793) false).map Grid.toRows)
private def box11394_7_gram34_left : Option (Grid 12) := box11394_7_gram34_leftRows.map Grid.ofRows
private theorem box11394_7_gram34_left_eq : splitChild? row11394Orientation.signs box11394_7_gram34_run0 0 0 5 10 (78873438812793) false = box11394_7_gram34_left := by decide +kernel

private def box11394_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram34_run0 0 0 5 10 (78873438812793) true).map Grid.toRows)
private def box11394_7_gram34_right : Option (Grid 12) := box11394_7_gram34_rightRows.map Grid.ofRows
private theorem box11394_7_gram34_right_eq : splitChild? row11394Orientation.signs box11394_7_gram34_run0 0 0 5 10 (78873438812793) true = box11394_7_gram34_right := by decide +kernel

private def box11394_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram34_left.bind (run row11394Orientation.signs 19 0x82968295869498649254645264baa4b942b898a664b598a586a592a582a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_7_gram35_run0 : Option (Grid 12) := box11394_7_gram35_run0Rows.map Grid.ofRows
private theorem box11394_7_gram35_run0_eq : (box11394_7_gram34_left.bind (run row11394Orientation.signs 19 0x82968295869498649254645264baa4b942b898a664b598a586a592a582a5b495a26595ba65ba)) = box11394_7_gram35_run0 := by decide +kernel

private theorem box11394_7_gram35_run : box11394_7_gram34_left.bind (run row11394Orientation.signs 19 0x82968295869498649254645264baa4b942b898a664b598a586a592a582a5b495a26595ba65ba) = box11394_7_gram35_run0 :=
  box11394_7_gram35_run0_eq

def box11394_7_gram35 : Tree 12 := .close 19 0x82968295869498649254645264baa4b942b898a664b598a586a592a582a5b495a26595ba65ba
private theorem box11394_7_gram35_checked : box11394_7_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram35_run (by decide +kernel)

private def box11394_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram34_right.bind (run row11394Orientation.signs 19 0xb2a9b296a29692869285925482712130321042b8218798b586a582a5b495a26595ba65bab8a5))).map Grid.toRows)
private def box11394_7_gram36_run0 : Option (Grid 12) := box11394_7_gram36_run0Rows.map Grid.ofRows
private theorem box11394_7_gram36_run0_eq : (box11394_7_gram34_right.bind (run row11394Orientation.signs 19 0xb2a9b296a29692869285925482712130321042b8218798b586a582a5b495a26595ba65bab8a5)) = box11394_7_gram36_run0 := by decide +kernel

private theorem box11394_7_gram36_run : box11394_7_gram34_right.bind (run row11394Orientation.signs 19 0xb2a9b296a29692869285925482712130321042b8218798b586a582a5b495a26595ba65bab8a5) = box11394_7_gram36_run0 :=
  box11394_7_gram36_run0_eq

def box11394_7_gram36 : Tree 12 := .close 19 0xb2a9b296a29692869285925482712130321042b8218798b586a582a5b495a26595ba65bab8a5
private theorem box11394_7_gram36_checked : box11394_7_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram36_run (by decide +kernel)

def box11394_7_gram34 : Tree 12 := .split 2 0x873287b5 5 10 (78873438812793) box11394_7_gram35 box11394_7_gram36
private theorem box11394_7_gram34_checked : box11394_7_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram34_run box11394_7_gram34_left_eq box11394_7_gram34_right_eq box11394_7_gram35_checked box11394_7_gram36_checked

private def box11394_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram33_right.bind (run row11394Orientation.signs 32 0x98a298628652827187212130321092ba21a7b2a6a2967296927682a5925492ba76b942b8a2b6b2a698b597b592a582a5827195ba65baa2b6b27687b576b5b275))).map Grid.toRows)
private def box11394_7_gram37_run0 : Option (Grid 12) := box11394_7_gram37_run0Rows.map Grid.ofRows
private theorem box11394_7_gram37_run0_eq : (box11394_7_gram33_right.bind (run row11394Orientation.signs 32 0x98a298628652827187212130321092ba21a7b2a6a2967296927682a5925492ba76b942b8a2b6b2a698b597b592a582a5827195ba65baa2b6b27687b576b5b275)) = box11394_7_gram37_run0 := by decide +kernel

private theorem box11394_7_gram37_run : box11394_7_gram33_right.bind (run row11394Orientation.signs 32 0x98a298628652827187212130321092ba21a7b2a6a2967296927682a5925492ba76b942b8a2b6b2a698b597b592a582a5827195ba65baa2b6b27687b576b5b275) = box11394_7_gram37_run0 :=
  box11394_7_gram37_run0_eq

def box11394_7_gram37 : Tree 12 := .close 32 0x98a298628652827187212130321092ba21a7b2a6a2967296927682a5925492ba76b942b8a2b6b2a698b597b592a582a5827195ba65baa2b6b27687b576b5b275
private theorem box11394_7_gram37_checked : box11394_7_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram37_run (by decide +kernel)

def box11394_7_gram33 : Tree 12 := .split 1 0x65ba 5 11 (-40422270592928) box11394_7_gram34 box11394_7_gram37
private theorem box11394_7_gram33_checked : box11394_7_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram33_run box11394_7_gram33_left_eq box11394_7_gram33_right_eq box11394_7_gram34_checked box11394_7_gram37_checked

def box11394_7_gram29 : Tree 12 := .split 0 0x0 5 10 (59631159699455) box11394_7_gram30 box11394_7_gram33
private theorem box11394_7_gram29_checked : box11394_7_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram29_run box11394_7_gram29_left_eq box11394_7_gram29_right_eq box11394_7_gram30_checked box11394_7_gram33_checked

def box11394_7_gram13 : Tree 12 := .split 0 0x0 5 11 (-59697939713076) box11394_7_gram14 box11394_7_gram29
private theorem box11394_7_gram13_checked : box11394_7_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram13_run box11394_7_gram13_left_eq box11394_7_gram13_right_eq box11394_7_gram14_checked box11394_7_gram29_checked

private def box11394_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7))).map Grid.toRows)
private def box11394_7_gram38_run0 : Option (Grid 12) := box11394_7_gram38_run0Rows.map Grid.ofRows
private theorem box11394_7_gram38_run0_eq : (box11394_7_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7)) = box11394_7_gram38_run0 := by decide +kernel

private theorem box11394_7_gram38_run : box11394_7_gram12_right.bind (run row11394Orientation.signs 3 0x875353a853a7) = box11394_7_gram38_run0 :=
  box11394_7_gram38_run0_eq

private def box11394_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram38_run0 0 0 5 11 (-59697939713076) false).map Grid.toRows)
private def box11394_7_gram38_left : Option (Grid 12) := box11394_7_gram38_leftRows.map Grid.ofRows
private theorem box11394_7_gram38_left_eq : splitChild? row11394Orientation.signs box11394_7_gram38_run0 0 0 5 11 (-59697939713076) false = box11394_7_gram38_left := by decide +kernel

private def box11394_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram38_run0 0 0 5 11 (-59697939713076) true).map Grid.toRows)
private def box11394_7_gram38_right : Option (Grid 12) := box11394_7_gram38_rightRows.map Grid.ofRows
private theorem box11394_7_gram38_right_eq : splitChild? row11394Orientation.signs box11394_7_gram38_run0 0 0 5 11 (-59697939713076) true = box11394_7_gram38_right := by decide +kernel

private def box11394_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram38_left.bind (run row11394Orientation.signs 24 0x312021b8b2a6a2b582b582a5a5b4b194b254b172b45242bab4a9a2b6b2a6b1a491a4a4b9b4a9a2b6b2a6a4b5a2b5b4a5))).map Grid.toRows)
private def box11394_7_gram39_run0 : Option (Grid 12) := box11394_7_gram39_run0Rows.map Grid.ofRows
private theorem box11394_7_gram39_run0_eq : (box11394_7_gram38_left.bind (run row11394Orientation.signs 24 0x312021b8b2a6a2b582b582a5a5b4b194b254b172b45242bab4a9a2b6b2a6b1a491a4a4b9b4a9a2b6b2a6a4b5a2b5b4a5)) = box11394_7_gram39_run0 := by decide +kernel

private theorem box11394_7_gram39_run : box11394_7_gram38_left.bind (run row11394Orientation.signs 24 0x312021b8b2a6a2b582b582a5a5b4b194b254b172b45242bab4a9a2b6b2a6b1a491a4a4b9b4a9a2b6b2a6a4b5a2b5b4a5) = box11394_7_gram39_run0 :=
  box11394_7_gram39_run0_eq

def box11394_7_gram39 : Tree 12 := .close 24 0x312021b8b2a6a2b582b582a5a5b4b194b254b172b45242bab4a9a2b6b2a6b1a491a4a4b9b4a9a2b6b2a6a4b5a2b5b4a5
private theorem box11394_7_gram39_checked : box11394_7_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram39_run (by decide +kernel)

private def box11394_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram38_right.bind (run row11394Orientation.signs 1 0x87b5))).map Grid.toRows)
private def box11394_7_gram40_run0 : Option (Grid 12) := box11394_7_gram40_run0Rows.map Grid.ofRows
private theorem box11394_7_gram40_run0_eq : (box11394_7_gram38_right.bind (run row11394Orientation.signs 1 0x87b5)) = box11394_7_gram40_run0 := by decide +kernel

private theorem box11394_7_gram40_run : box11394_7_gram38_right.bind (run row11394Orientation.signs 1 0x87b5) = box11394_7_gram40_run0 :=
  box11394_7_gram40_run0_eq

private def box11394_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram40_run0 0 0 5 10 (136524490335399) false).map Grid.toRows)
private def box11394_7_gram40_left : Option (Grid 12) := box11394_7_gram40_leftRows.map Grid.ofRows
private theorem box11394_7_gram40_left_eq : splitChild? row11394Orientation.signs box11394_7_gram40_run0 0 0 5 10 (136524490335399) false = box11394_7_gram40_left := by decide +kernel

private def box11394_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram40_run0 0 0 5 10 (136524490335399) true).map Grid.toRows)
private def box11394_7_gram40_right : Option (Grid 12) := box11394_7_gram40_rightRows.map Grid.ofRows
private theorem box11394_7_gram40_right_eq : splitChild? row11394Orientation.signs box11394_7_gram40_run0 0 0 5 10 (136524490335399) true = box11394_7_gram40_right := by decide +kernel

private def box11394_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram40_left.bind (run row11394Orientation.signs 9 0xb1758143327051a743817081817265ba82a5))).map Grid.toRows)
private def box11394_7_gram41_run0 : Option (Grid 12) := box11394_7_gram41_run0Rows.map Grid.ofRows
private theorem box11394_7_gram41_run0_eq : (box11394_7_gram40_left.bind (run row11394Orientation.signs 9 0xb1758143327051a743817081817265ba82a5)) = box11394_7_gram41_run0 := by decide +kernel

private theorem box11394_7_gram41_run : box11394_7_gram40_left.bind (run row11394Orientation.signs 9 0xb1758143327051a743817081817265ba82a5) = box11394_7_gram41_run0 :=
  box11394_7_gram41_run0_eq

private def box11394_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram41_run0 0 0 5 11 (-40422270592928) false).map Grid.toRows)
private def box11394_7_gram41_left : Option (Grid 12) := box11394_7_gram41_leftRows.map Grid.ofRows
private theorem box11394_7_gram41_left_eq : splitChild? row11394Orientation.signs box11394_7_gram41_run0 0 0 5 11 (-40422270592928) false = box11394_7_gram41_left := by decide +kernel

private def box11394_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_7_gram41_run0 0 0 5 11 (-40422270592928) true).map Grid.toRows)
private def box11394_7_gram41_right : Option (Grid 12) := box11394_7_gram41_rightRows.map Grid.ofRows
private theorem box11394_7_gram41_right_eq : splitChild? row11394Orientation.signs box11394_7_gram41_run0 0 0 5 11 (-40422270592928) true = box11394_7_gram41_right := by decide +kernel

private def box11394_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram41_left.bind (run row11394Orientation.signs 32 0x21b8b2a682a5b195a28551b4b1948143b182b1728172b45291528271872121304320321092bab4a942b821b8a2b692b6b2a682a5b1a5a2859254a17282712130321095ba2187a2b6b27687b576b5a4b52130))).map Grid.toRows)
private def box11394_7_gram42_run0 : Option (Grid 12) := box11394_7_gram42_run0Rows.map Grid.ofRows
private theorem box11394_7_gram42_run0_eq : (box11394_7_gram41_left.bind (run row11394Orientation.signs 32 0x21b8b2a682a5b195a28551b4b1948143b182b1728172b45291528271872121304320321092bab4a942b821b8a2b692b6b2a682a5b1a5a2859254a17282712130321095ba2187a2b6b27687b576b5a4b52130)) = box11394_7_gram42_run0 := by decide +kernel

private def box11394_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram42_run0.bind (run row11394Orientation.signs 9 0x21b8b2a682a5b195a28551b4b1948143b182))).map Grid.toRows)
private def box11394_7_gram42_run32 : Option (Grid 12) := box11394_7_gram42_run32Rows.map Grid.ofRows
private theorem box11394_7_gram42_run32_eq : (box11394_7_gram42_run0.bind (run row11394Orientation.signs 9 0x21b8b2a682a5b195a28551b4b1948143b182)) = box11394_7_gram42_run32 := by decide +kernel

private theorem box11394_7_gram42_run : box11394_7_gram41_left.bind (run row11394Orientation.signs 41 0x21b8b2a682a5b195a28551b4b1948143b182b1728172b45291528271872121304320321092bab4a942b821b8a2b692b6b2a682a5b1a5a2859254a17282712130321095ba2187a2b6b27687b576b5a4b52130) = box11394_7_gram42_run32 :=
  run_from_eq row11394Orientation.signs 32 9 0x21b8b2a682a5b195a28551b4b1948143b182b1728172b45291528271872121304320321092bab4a942b821b8a2b692b6b2a682a5b1a5a2859254a17282712130321095ba2187a2b6b27687b576b5a4b52130 box11394_7_gram42_run0_eq (box11394_7_gram42_run32_eq)

def box11394_7_gram42 : Tree 12 := .close 41 0x21b8b2a682a5b195a28551b4b1948143b182b1728172b45291528271872121304320321092bab4a942b821b8a2b692b6b2a682a5b1a5a2859254a17282712130321095ba2187a2b6b27687b576b5a4b52130
private theorem box11394_7_gram42_checked : box11394_7_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box11394_7_gram42_run (by decide +kernel)

private def box11394_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram41_right.bind (run row11394Orientation.signs 11 0xb2a6b285a28582718721213032102187a2b687b5b275))).map Grid.toRows)
private def box11394_7_gram43_run0 : Option (Grid 12) := box11394_7_gram43_run0Rows.map Grid.ofRows
private theorem box11394_7_gram43_run0_eq : (box11394_7_gram41_right.bind (run row11394Orientation.signs 11 0xb2a6b285a28582718721213032102187a2b687b5b275)) = box11394_7_gram43_run0 := by decide +kernel

private theorem box11394_7_gram43_run : box11394_7_gram41_right.bind (run row11394Orientation.signs 11 0xb2a6b285a28582718721213032102187a2b687b5b275) = box11394_7_gram43_run0 :=
  box11394_7_gram43_run0_eq

def box11394_7_gram43 : Tree 12 := .close 11 0xb2a6b285a28582718721213032102187a2b687b5b275
private theorem box11394_7_gram43_checked : box11394_7_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram43_run (by decide +kernel)

def box11394_7_gram41 : Tree 12 := .split 9 0xb1758143327051a743817081817265ba82a5 5 11 (-40422270592928) box11394_7_gram42 box11394_7_gram43
private theorem box11394_7_gram41_checked : box11394_7_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box11394_7_gram41_run box11394_7_gram41_left_eq box11394_7_gram41_right_eq box11394_7_gram42_checked box11394_7_gram43_checked

private def box11394_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_7_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_7_gram44_run0 : Option (Grid 12) := box11394_7_gram44_run0Rows.map Grid.ofRows
private theorem box11394_7_gram44_run0_eq : (box11394_7_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_7_gram44_run0 := by decide +kernel

private theorem box11394_7_gram44_run : box11394_7_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_7_gram44_run0 :=
  box11394_7_gram44_run0_eq

def box11394_7_gram44 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_7_gram44_checked : box11394_7_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box11394_7_gram44_run (by decide +kernel)

def box11394_7_gram40 : Tree 12 := .split 1 0x87b5 5 10 (136524490335399) box11394_7_gram41 box11394_7_gram44
private theorem box11394_7_gram40_checked : box11394_7_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram40_run box11394_7_gram40_left_eq box11394_7_gram40_right_eq box11394_7_gram41_checked box11394_7_gram44_checked

def box11394_7_gram38 : Tree 12 := .split 3 0x875353a853a7 5 11 (-59697939713076) box11394_7_gram39 box11394_7_gram40
private theorem box11394_7_gram38_checked : box11394_7_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram38_run box11394_7_gram38_left_eq box11394_7_gram38_right_eq box11394_7_gram39_checked box11394_7_gram40_checked

def box11394_7_gram12 : Tree 12 := .split 0 0x0 5 10 (98115717926131) box11394_7_gram13 box11394_7_gram38
private theorem box11394_7_gram12_checked : box11394_7_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_7_gram12_run box11394_7_gram12_left_eq box11394_7_gram12_right_eq box11394_7_gram13_checked box11394_7_gram38_checked

def box11394_7_gram0 : Tree 12 := .split 26 0xb580a4b9b4a951a7b0848143a1722130a57140313270a4b9b4a9a172b07243812130a4b9b4a9a2b6b276a384a1848143b372a372 5 11 (-98249277953372) box11394_7_gram1 box11394_7_gram12
private theorem box11394_7_gram0_checked : box11394_7_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_7_start = true :=
  Tree.checkToFrom_split_eq box11394_7_gram0_run box11394_7_gram0_left_eq box11394_7_gram0_right_eq box11394_7_gram1_checked box11394_7_gram12_checked

def box11394_7 : CoherenceTree 12 := .box box11394_7_gram0

theorem box11394_7_checked : box11394_7.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11394_7_gram0)
    box11394_7_start_eq box11394_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
