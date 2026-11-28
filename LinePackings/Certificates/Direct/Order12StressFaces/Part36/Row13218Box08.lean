module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13218_8_start : Option (Grid 12) := box13218_8_startRows.map Grid.ofRows
private theorem box13218_8_start_eq : (some (angleStart row13218Pattern row13218Cuts (206743370393976, 207112806300908))) = box13218_8_start := by decide +kernel

private def box13218_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_start.bind (run row13218Orientation.signs 6 0x21308496b29564a365923260))).map Grid.toRows)
private def box13218_8_gram0_run0 : Option (Grid 12) := box13218_8_gram0_run0Rows.map Grid.ofRows
private theorem box13218_8_gram0_run0_eq : (box13218_8_start.bind (run row13218Orientation.signs 6 0x21308496b29564a365923260)) = box13218_8_gram0_run0 := by decide +kernel

private theorem box13218_8_gram0_run : box13218_8_start.bind (run row13218Orientation.signs 6 0x21308496b29564a365923260) = box13218_8_gram0_run0 :=
  box13218_8_gram0_run0_eq

private def box13218_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram0_run0 0 0 1 8 (116833522949415) false).map Grid.toRows)
private def box13218_8_gram0_left : Option (Grid 12) := box13218_8_gram0_leftRows.map Grid.ofRows
private theorem box13218_8_gram0_left_eq : splitChild? row13218Orientation.signs box13218_8_gram0_run0 0 0 1 8 (116833522949415) false = box13218_8_gram0_left := by decide +kernel

private def box13218_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram0_run0 0 0 1 8 (116833522949415) true).map Grid.toRows)
private def box13218_8_gram0_right : Option (Grid 12) := box13218_8_gram0_rightRows.map Grid.ofRows
private theorem box13218_8_gram0_right_eq : splitChild? row13218Orientation.signs box13218_8_gram0_run0 0 0 1 8 (116833522949415) true = box13218_8_gram0_right := by decide +kernel

private theorem box13218_8_gram1_run : box13218_8_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_8_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_8_gram0_left

private def box13218_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram0_left 0 0 1 9 (133147085835003) false).map Grid.toRows)
private def box13218_8_gram1_left : Option (Grid 12) := box13218_8_gram1_leftRows.map Grid.ofRows
private theorem box13218_8_gram1_left_eq : splitChild? row13218Orientation.signs box13218_8_gram0_left 0 0 1 9 (133147085835003) false = box13218_8_gram1_left := by decide +kernel

private def box13218_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram0_left 0 0 1 9 (133147085835003) true).map Grid.toRows)
private def box13218_8_gram1_right : Option (Grid 12) := box13218_8_gram1_rightRows.map Grid.ofRows
private theorem box13218_8_gram1_right_eq : splitChild? row13218Orientation.signs box13218_8_gram0_left 0 0 1 9 (133147085835003) true = box13218_8_gram1_right := by decide +kernel

private def box13218_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_8_gram2_run0 : Option (Grid 12) := box13218_8_gram2_run0Rows.map Grid.ofRows
private theorem box13218_8_gram2_run0_eq : (box13218_8_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_8_gram2_run0 := by decide +kernel

private theorem box13218_8_gram2_run : box13218_8_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_8_gram2_run0 :=
  box13218_8_gram2_run0_eq

def box13218_8_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_8_gram2_checked : box13218_8_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_8_gram2_run (by decide +kernel)

private theorem box13218_8_gram3_run : box13218_8_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_8_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_8_gram1_right

private def box13218_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram1_right 0 0 1 8 (71693881273668) false).map Grid.toRows)
private def box13218_8_gram3_left : Option (Grid 12) := box13218_8_gram3_leftRows.map Grid.ofRows
private theorem box13218_8_gram3_left_eq : splitChild? row13218Orientation.signs box13218_8_gram1_right 0 0 1 8 (71693881273668) false = box13218_8_gram3_left := by decide +kernel

private def box13218_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram1_right 0 0 1 8 (71693881273668) true).map Grid.toRows)
private def box13218_8_gram3_right : Option (Grid 12) := box13218_8_gram3_rightRows.map Grid.ofRows
private theorem box13218_8_gram3_right_eq : splitChild? row13218Orientation.signs box13218_8_gram1_right 0 0 1 8 (71693881273668) true = box13218_8_gram3_right := by decide +kernel

private def box13218_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram3_left.bind (run row13218Orientation.signs 14 0x6098904191848431403143104031431040316183a381938143819081))).map Grid.toRows)
private def box13218_8_gram4_run0 : Option (Grid 12) := box13218_8_gram4_run0Rows.map Grid.ofRows
private theorem box13218_8_gram4_run0_eq : (box13218_8_gram3_left.bind (run row13218Orientation.signs 14 0x6098904191848431403143104031431040316183a381938143819081)) = box13218_8_gram4_run0 := by decide +kernel

private theorem box13218_8_gram4_run : box13218_8_gram3_left.bind (run row13218Orientation.signs 14 0x6098904191848431403143104031431040316183a381938143819081) = box13218_8_gram4_run0 :=
  box13218_8_gram4_run0_eq

private def box13218_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram4_run0 0 0 1 9 (167451282601869) false).map Grid.toRows)
private def box13218_8_gram4_left : Option (Grid 12) := box13218_8_gram4_leftRows.map Grid.ofRows
private theorem box13218_8_gram4_left_eq : splitChild? row13218Orientation.signs box13218_8_gram4_run0 0 0 1 9 (167451282601869) false = box13218_8_gram4_left := by decide +kernel

private def box13218_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram4_run0 0 0 1 9 (167451282601869) true).map Grid.toRows)
private def box13218_8_gram4_right : Option (Grid 12) := box13218_8_gram4_rightRows.map Grid.ofRows
private theorem box13218_8_gram4_right_eq : splitChild? row13218Orientation.signs box13218_8_gram4_run0 0 0 1 9 (167451282601869) true = box13218_8_gram4_right := by decide +kernel

private def box13218_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram4_left.bind (run row13218Orientation.signs 14 0x62a1a261a23121306120321021b961986098a194b1926032a9819031))).map Grid.toRows)
private def box13218_8_gram5_run0 : Option (Grid 12) := box13218_8_gram5_run0Rows.map Grid.ofRows
private theorem box13218_8_gram5_run0_eq : (box13218_8_gram4_left.bind (run row13218Orientation.signs 14 0x62a1a261a23121306120321021b961986098a194b1926032a9819031)) = box13218_8_gram5_run0 := by decide +kernel

private theorem box13218_8_gram5_run : box13218_8_gram4_left.bind (run row13218Orientation.signs 14 0x62a1a261a23121306120321021b961986098a194b1926032a9819031) = box13218_8_gram5_run0 :=
  box13218_8_gram5_run0_eq

def box13218_8_gram5 : Tree 12 := .close 14 0x62a1a261a23121306120321021b961986098a194b1926032a9819031
private theorem box13218_8_gram5_checked : box13218_8_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_8_gram5_run (by decide +kernel)

private def box13218_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram4_right.bind (run row13218Orientation.signs 32 0x60323261603121306120321021b9918460318490b14061302130b092b0526032408190318490326063986098819491845092506260328491938190819031403132604310))).map Grid.toRows)
private def box13218_8_gram6_run0 : Option (Grid 12) := box13218_8_gram6_run0Rows.map Grid.ofRows
private theorem box13218_8_gram6_run0_eq : (box13218_8_gram4_right.bind (run row13218Orientation.signs 32 0x60323261603121306120321021b9918460318490b14061302130b092b0526032408190318490326063986098819491845092506260328491938190819031403132604310)) = box13218_8_gram6_run0 := by decide +kernel

private def box13218_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram6_run0.bind (run row13218Orientation.signs 2 0x60323261))).map Grid.toRows)
private def box13218_8_gram6_run32 : Option (Grid 12) := box13218_8_gram6_run32Rows.map Grid.ofRows
private theorem box13218_8_gram6_run32_eq : (box13218_8_gram6_run0.bind (run row13218Orientation.signs 2 0x60323261)) = box13218_8_gram6_run32 := by decide +kernel

private theorem box13218_8_gram6_run : box13218_8_gram4_right.bind (run row13218Orientation.signs 34 0x60323261603121306120321021b9918460318490b14061302130b092b0526032408190318490326063986098819491845092506260328491938190819031403132604310) = box13218_8_gram6_run32 :=
  run_from_eq row13218Orientation.signs 32 2 0x60323261603121306120321021b9918460318490b14061302130b092b0526032408190318490326063986098819491845092506260328491938190819031403132604310 box13218_8_gram6_run0_eq (box13218_8_gram6_run32_eq)

def box13218_8_gram6 : Tree 12 := .close 34 0x60323261603121306120321021b9918460318490b14061302130b092b0526032408190318490326063986098819491845092506260328491938190819031403132604310
private theorem box13218_8_gram6_checked : box13218_8_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_8_gram6_run (by decide +kernel)

def box13218_8_gram4 : Tree 12 := .split 14 0x6098904191848431403143104031431040316183a381938143819081 1 9 (167451282601869) box13218_8_gram5 box13218_8_gram6
private theorem box13218_8_gram4_checked : box13218_8_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_8_gram4_run box13218_8_gram4_left_eq box13218_8_gram4_right_eq box13218_8_gram5_checked box13218_8_gram6_checked

private def box13218_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a8619893818031))).map Grid.toRows)
private def box13218_8_gram7_run0 : Option (Grid 12) := box13218_8_gram7_run0Rows.map Grid.ofRows
private theorem box13218_8_gram7_run0_eq : (box13218_8_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a8619893818031)) = box13218_8_gram7_run0 := by decide +kernel

private theorem box13218_8_gram7_run : box13218_8_gram3_right.bind (run row13218Orientation.signs 8 0x213032606032603161a8619893818031) = box13218_8_gram7_run0 :=
  box13218_8_gram7_run0_eq

private def box13218_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram7_run0 0 0 1 9 (170129946067955) false).map Grid.toRows)
private def box13218_8_gram7_left : Option (Grid 12) := box13218_8_gram7_leftRows.map Grid.ofRows
private theorem box13218_8_gram7_left_eq : splitChild? row13218Orientation.signs box13218_8_gram7_run0 0 0 1 9 (170129946067955) false = box13218_8_gram7_left := by decide +kernel

private def box13218_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram7_run0 0 0 1 9 (170129946067955) true).map Grid.toRows)
private def box13218_8_gram7_right : Option (Grid 12) := box13218_8_gram7_rightRows.map Grid.ofRows
private theorem box13218_8_gram7_right_eq : splitChild? row13218Orientation.signs box13218_8_gram7_run0 0 0 1 9 (170129946067955) true = box13218_8_gram7_right := by decide +kernel

private def box13218_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram7_left.bind (run row13218Orientation.signs 8 0xb09590b2b052b041b192509290819031))).map Grid.toRows)
private def box13218_8_gram8_run0 : Option (Grid 12) := box13218_8_gram8_run0Rows.map Grid.ofRows
private theorem box13218_8_gram8_run0_eq : (box13218_8_gram7_left.bind (run row13218Orientation.signs 8 0xb09590b2b052b041b192509290819031)) = box13218_8_gram8_run0 := by decide +kernel

private theorem box13218_8_gram8_run : box13218_8_gram7_left.bind (run row13218Orientation.signs 8 0xb09590b2b052b041b192509290819031) = box13218_8_gram8_run0 :=
  box13218_8_gram8_run0_eq

def box13218_8_gram8 : Tree 12 := .close 8 0xb09590b2b052b041b192509290819031
private theorem box13218_8_gram8_checked : box13218_8_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_8_gram8_run (by decide +kernel)

private def box13218_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram7_right.bind (run row13218Orientation.signs 9 0x609850626032903132606098849193819031))).map Grid.toRows)
private def box13218_8_gram9_run0 : Option (Grid 12) := box13218_8_gram9_run0Rows.map Grid.ofRows
private theorem box13218_8_gram9_run0_eq : (box13218_8_gram7_right.bind (run row13218Orientation.signs 9 0x609850626032903132606098849193819031)) = box13218_8_gram9_run0 := by decide +kernel

private theorem box13218_8_gram9_run : box13218_8_gram7_right.bind (run row13218Orientation.signs 9 0x609850626032903132606098849193819031) = box13218_8_gram9_run0 :=
  box13218_8_gram9_run0_eq

private def box13218_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram9_run0 0 0 1 8 (94263702111541) false).map Grid.toRows)
private def box13218_8_gram9_left : Option (Grid 12) := box13218_8_gram9_leftRows.map Grid.ofRows
private theorem box13218_8_gram9_left_eq : splitChild? row13218Orientation.signs box13218_8_gram9_run0 0 0 1 8 (94263702111541) false = box13218_8_gram9_left := by decide +kernel

private def box13218_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram9_run0 0 0 1 8 (94263702111541) true).map Grid.toRows)
private def box13218_8_gram9_right : Option (Grid 12) := box13218_8_gram9_rightRows.map Grid.ofRows
private theorem box13218_8_gram9_right_eq : splitChild? row13218Orientation.signs box13218_8_gram9_run0 0 0 1 8 (94263702111541) true = box13218_8_gram9_right := by decide +kernel

private def box13218_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram9_left.bind (run row13218Orientation.signs 32 0x60212160213061203210217660847263603276a132402130421072b96498428642b5a18497834381408187618490549082906480618072306320649861986098908650928491938190817081408187318031))).map Grid.toRows)
private def box13218_8_gram10_run0 : Option (Grid 12) := box13218_8_gram10_run0Rows.map Grid.ofRows
private theorem box13218_8_gram10_run0_eq : (box13218_8_gram9_left.bind (run row13218Orientation.signs 32 0x60212160213061203210217660847263603276a132402130421072b96498428642b5a18497834381408187618490549082906480618072306320649861986098908650928491938190817081408187318031)) = box13218_8_gram10_run0 := by decide +kernel

private def box13218_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram10_run0.bind (run row13218Orientation.signs 9 0x602121602130612032102176608472636032))).map Grid.toRows)
private def box13218_8_gram10_run32 : Option (Grid 12) := box13218_8_gram10_run32Rows.map Grid.ofRows
private theorem box13218_8_gram10_run32_eq : (box13218_8_gram10_run0.bind (run row13218Orientation.signs 9 0x602121602130612032102176608472636032)) = box13218_8_gram10_run32 := by decide +kernel

private theorem box13218_8_gram10_run : box13218_8_gram9_left.bind (run row13218Orientation.signs 41 0x60212160213061203210217660847263603276a132402130421072b96498428642b5a18497834381408187618490549082906480618072306320649861986098908650928491938190817081408187318031) = box13218_8_gram10_run32 :=
  run_from_eq row13218Orientation.signs 32 9 0x60212160213061203210217660847263603276a132402130421072b96498428642b5a18497834381408187618490549082906480618072306320649861986098908650928491938190817081408187318031 box13218_8_gram10_run0_eq (box13218_8_gram10_run32_eq)

def box13218_8_gram10 : Tree 12 := .close 41 0x60212160213061203210217660847263603276a132402130421072b96498428642b5a18497834381408187618490549082906480618072306320649861986098908650928491938190817081408187318031
private theorem box13218_8_gram10_checked : box13218_8_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_8_gram10_run (by decide +kernel)

private def box13218_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram9_right.bind (run row13218Orientation.signs 10 0x3120216332606130632061986098908690818031))).map Grid.toRows)
private def box13218_8_gram11_run0 : Option (Grid 12) := box13218_8_gram11_run0Rows.map Grid.ofRows
private theorem box13218_8_gram11_run0_eq : (box13218_8_gram9_right.bind (run row13218Orientation.signs 10 0x3120216332606130632061986098908690818031)) = box13218_8_gram11_run0 := by decide +kernel

private theorem box13218_8_gram11_run : box13218_8_gram9_right.bind (run row13218Orientation.signs 10 0x3120216332606130632061986098908690818031) = box13218_8_gram11_run0 :=
  box13218_8_gram11_run0_eq

def box13218_8_gram11 : Tree 12 := .close 10 0x3120216332606130632061986098908690818031
private theorem box13218_8_gram11_checked : box13218_8_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box13218_8_gram11_run (by decide +kernel)

def box13218_8_gram9 : Tree 12 := .split 9 0x609850626032903132606098849193819031 1 8 (94263702111541) box13218_8_gram10 box13218_8_gram11
private theorem box13218_8_gram9_checked : box13218_8_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_8_gram9_run box13218_8_gram9_left_eq box13218_8_gram9_right_eq box13218_8_gram10_checked box13218_8_gram11_checked

def box13218_8_gram7 : Tree 12 := .split 8 0x213032606032603161a8619893818031 1 9 (170129946067955) box13218_8_gram8 box13218_8_gram9
private theorem box13218_8_gram7_checked : box13218_8_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_8_gram7_run box13218_8_gram7_left_eq box13218_8_gram7_right_eq box13218_8_gram8_checked box13218_8_gram9_checked

def box13218_8_gram3 : Tree 12 := .split 0 0x0 1 8 (71693881273668) box13218_8_gram4 box13218_8_gram7
private theorem box13218_8_gram3_checked : box13218_8_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_8_gram3_run box13218_8_gram3_left_eq box13218_8_gram3_right_eq box13218_8_gram4_checked box13218_8_gram7_checked

def box13218_8_gram1 : Tree 12 := .split 0 0x0 1 9 (133147085835003) box13218_8_gram2 box13218_8_gram3
private theorem box13218_8_gram1_checked : box13218_8_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_8_gram1_run box13218_8_gram1_left_eq box13218_8_gram1_right_eq box13218_8_gram2_checked box13218_8_gram3_checked

private theorem box13218_8_gram12_run : box13218_8_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_8_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_8_gram0_right

private def box13218_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram0_right 0 0 1 9 (133147085835003) false).map Grid.toRows)
private def box13218_8_gram12_left : Option (Grid 12) := box13218_8_gram12_leftRows.map Grid.ofRows
private theorem box13218_8_gram12_left_eq : splitChild? row13218Orientation.signs box13218_8_gram0_right 0 0 1 9 (133147085835003) false = box13218_8_gram12_left := by decide +kernel

private def box13218_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram0_right 0 0 1 9 (133147085835003) true).map Grid.toRows)
private def box13218_8_gram12_right : Option (Grid 12) := box13218_8_gram12_rightRows.map Grid.ofRows
private theorem box13218_8_gram12_right_eq : splitChild? row13218Orientation.signs box13218_8_gram0_right 0 0 1 9 (133147085835003) true = box13218_8_gram12_right := by decide +kernel

private def box13218_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_8_gram13_run0 : Option (Grid 12) := box13218_8_gram13_run0Rows.map Grid.ofRows
private theorem box13218_8_gram13_run0_eq : (box13218_8_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_8_gram13_run0 := by decide +kernel

private theorem box13218_8_gram13_run : box13218_8_gram12_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_8_gram13_run0 :=
  box13218_8_gram13_run0_eq

def box13218_8_gram13 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_8_gram13_checked : box13218_8_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_8_gram13_run (by decide +kernel)

private theorem box13218_8_gram14_run : box13218_8_gram12_right.bind (run row13218Orientation.signs 0 0x0) = box13218_8_gram12_right :=
  run_from_zero row13218Orientation.signs 0 box13218_8_gram12_right

private def box13218_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram12_right 0 0 1 8 (161973164625161) false).map Grid.toRows)
private def box13218_8_gram14_left : Option (Grid 12) := box13218_8_gram14_leftRows.map Grid.ofRows
private theorem box13218_8_gram14_left_eq : splitChild? row13218Orientation.signs box13218_8_gram12_right 0 0 1 8 (161973164625161) false = box13218_8_gram14_left := by decide +kernel

private def box13218_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram12_right 0 0 1 8 (161973164625161) true).map Grid.toRows)
private def box13218_8_gram14_right : Option (Grid 12) := box13218_8_gram14_rightRows.map Grid.ofRows
private theorem box13218_8_gram14_right_eq : splitChild? row13218Orientation.signs box13218_8_gram12_right 0 0 1 8 (161973164625161) true = box13218_8_gram14_right := by decide +kernel

private def box13218_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198))).map Grid.toRows)
private def box13218_8_gram15_run0 : Option (Grid 12) := box13218_8_gram15_run0Rows.map Grid.ofRows
private theorem box13218_8_gram15_run0_eq : (box13218_8_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198)) = box13218_8_gram15_run0 := by decide +kernel

private theorem box13218_8_gram15_run : box13218_8_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198) = box13218_8_gram15_run0 :=
  box13218_8_gram15_run0_eq

private def box13218_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram15_run0 0 0 1 9 (170129946067955) false).map Grid.toRows)
private def box13218_8_gram15_left : Option (Grid 12) := box13218_8_gram15_leftRows.map Grid.ofRows
private theorem box13218_8_gram15_left_eq : splitChild? row13218Orientation.signs box13218_8_gram15_run0 0 0 1 9 (170129946067955) false = box13218_8_gram15_left := by decide +kernel

private def box13218_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram15_run0 0 0 1 9 (170129946067955) true).map Grid.toRows)
private def box13218_8_gram15_right : Option (Grid 12) := box13218_8_gram15_rightRows.map Grid.ofRows
private theorem box13218_8_gram15_right_eq : splitChild? row13218Orientation.signs box13218_8_gram15_run0 0 0 1 9 (170129946067955) true = box13218_8_gram15_right := by decide +kernel

private def box13218_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram15_left.bind (run row13218Orientation.signs 10 0xb932b39193212130321021b9b183b392b1929381))).map Grid.toRows)
private def box13218_8_gram16_run0 : Option (Grid 12) := box13218_8_gram16_run0Rows.map Grid.ofRows
private theorem box13218_8_gram16_run0_eq : (box13218_8_gram15_left.bind (run row13218Orientation.signs 10 0xb932b39193212130321021b9b183b392b1929381)) = box13218_8_gram16_run0 := by decide +kernel

private theorem box13218_8_gram16_run : box13218_8_gram15_left.bind (run row13218Orientation.signs 10 0xb932b39193212130321021b9b183b392b1929381) = box13218_8_gram16_run0 :=
  box13218_8_gram16_run0_eq

def box13218_8_gram16 : Tree 12 := .close 10 0xb932b39193212130321021b9b183b392b1929381
private theorem box13218_8_gram16_checked : box13218_8_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box13218_8_gram16_run (by decide +kernel)

private def box13218_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram15_right.bind (run row13218Orientation.signs 10 0x3260b05260325092506290316031619893819341))).map Grid.toRows)
private def box13218_8_gram17_run0 : Option (Grid 12) := box13218_8_gram17_run0Rows.map Grid.ofRows
private theorem box13218_8_gram17_run0_eq : (box13218_8_gram15_right.bind (run row13218Orientation.signs 10 0x3260b05260325092506290316031619893819341)) = box13218_8_gram17_run0 := by decide +kernel

private theorem box13218_8_gram17_run : box13218_8_gram15_right.bind (run row13218Orientation.signs 10 0x3260b05260325092506290316031619893819341) = box13218_8_gram17_run0 :=
  box13218_8_gram17_run0_eq

private def box13218_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram17_run0 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box13218_8_gram17_left : Option (Grid 12) := box13218_8_gram17_leftRows.map Grid.ofRows
private theorem box13218_8_gram17_left_eq : splitChild? row13218Orientation.signs box13218_8_gram17_run0 0 0 1 8 (139403343787288) false = box13218_8_gram17_left := by decide +kernel

private def box13218_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_8_gram17_run0 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box13218_8_gram17_right : Option (Grid 12) := box13218_8_gram17_rightRows.map Grid.ofRows
private theorem box13218_8_gram17_right_eq : splitChild? row13218Orientation.signs box13218_8_gram17_run0 0 0 1 8 (139403343787288) true = box13218_8_gram17_right := by decide +kernel

private def box13218_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram17_left.bind (run row13218Orientation.signs 23 0xb095b0737063b3925062603276a1b3616031b69095806580326061306320619860989086b0925092938190818031))).map Grid.toRows)
private def box13218_8_gram18_run0 : Option (Grid 12) := box13218_8_gram18_run0Rows.map Grid.ofRows
private theorem box13218_8_gram18_run0_eq : (box13218_8_gram17_left.bind (run row13218Orientation.signs 23 0xb095b0737063b3925062603276a1b3616031b69095806580326061306320619860989086b0925092938190818031)) = box13218_8_gram18_run0 := by decide +kernel

private theorem box13218_8_gram18_run : box13218_8_gram17_left.bind (run row13218Orientation.signs 23 0xb095b0737063b3925062603276a1b3616031b69095806580326061306320619860989086b0925092938190818031) = box13218_8_gram18_run0 :=
  box13218_8_gram18_run0_eq

def box13218_8_gram18 : Tree 12 := .close 23 0xb095b0737063b3925062603276a1b3616031b69095806580326061306320619860989086b0925092938190818031
private theorem box13218_8_gram18_checked : box13218_8_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box13218_8_gram18_run (by decide +kernel)

private def box13218_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram17_right.bind (run row13218Orientation.signs 32 0xb632b671b36132616321b1806180613021306320321021b960989086b095b1837183b873b673b0737063b392b652b052603287a176a12130321021b961986098b1837183b392509287a1938190818031))).map Grid.toRows)
private def box13218_8_gram19_run0 : Option (Grid 12) := box13218_8_gram19_run0Rows.map Grid.ofRows
private theorem box13218_8_gram19_run0_eq : (box13218_8_gram17_right.bind (run row13218Orientation.signs 32 0xb632b671b36132616321b1806180613021306320321021b960989086b095b1837183b873b673b0737063b392b652b052603287a176a12130321021b961986098b1837183b392509287a1938190818031)) = box13218_8_gram19_run0 := by decide +kernel

private def box13218_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram19_run0.bind (run row13218Orientation.signs 8 0xb632b671b36132616321b18061806130))).map Grid.toRows)
private def box13218_8_gram19_run32 : Option (Grid 12) := box13218_8_gram19_run32Rows.map Grid.ofRows
private theorem box13218_8_gram19_run32_eq : (box13218_8_gram19_run0.bind (run row13218Orientation.signs 8 0xb632b671b36132616321b18061806130)) = box13218_8_gram19_run32 := by decide +kernel

private theorem box13218_8_gram19_run : box13218_8_gram17_right.bind (run row13218Orientation.signs 40 0xb632b671b36132616321b1806180613021306320321021b960989086b095b1837183b873b673b0737063b392b652b052603287a176a12130321021b961986098b1837183b392509287a1938190818031) = box13218_8_gram19_run32 :=
  run_from_eq row13218Orientation.signs 32 8 0xb632b671b36132616321b1806180613021306320321021b960989086b095b1837183b873b673b0737063b392b652b052603287a176a12130321021b961986098b1837183b392509287a1938190818031 box13218_8_gram19_run0_eq (box13218_8_gram19_run32_eq)

def box13218_8_gram19 : Tree 12 := .close 40 0xb632b671b36132616321b1806180613021306320321021b960989086b095b1837183b873b673b0737063b392b652b052603287a176a12130321021b961986098b1837183b392509287a1938190818031
private theorem box13218_8_gram19_checked : box13218_8_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box13218_8_gram19_run (by decide +kernel)

def box13218_8_gram17 : Tree 12 := .split 10 0x3260b05260325092506290316031619893819341 1 8 (139403343787288) box13218_8_gram18 box13218_8_gram19
private theorem box13218_8_gram17_checked : box13218_8_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box13218_8_gram17_run box13218_8_gram17_left_eq box13218_8_gram17_right_eq box13218_8_gram18_checked box13218_8_gram19_checked

def box13218_8_gram15 : Tree 12 := .split 6 0x213032606032603161a86198 1 9 (170129946067955) box13218_8_gram16 box13218_8_gram17
private theorem box13218_8_gram15_checked : box13218_8_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box13218_8_gram15_run box13218_8_gram15_left_eq box13218_8_gram15_right_eq box13218_8_gram16_checked box13218_8_gram17_checked

private def box13218_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram14_right.bind (run row13218Orientation.signs 32 0x31203276217661946384726376a14361326072b964a861a864986398a896849697a46194a184a964936460329381746143616031326064a861a8649891a6a896849661949384a9647263814376a14361603164a861a864988496619464a86498a8968496a964603264a86498849664a86498849664a86498849664a86498849664a86498849664a864988431))).map Grid.toRows)
private def box13218_8_gram20_run0 : Option (Grid 12) := box13218_8_gram20_run0Rows.map Grid.ofRows
private theorem box13218_8_gram20_run0_eq : (box13218_8_gram14_right.bind (run row13218Orientation.signs 32 0x31203276217661946384726376a14361326072b964a861a864986398a896849697a46194a184a964936460329381746143616031326064a861a8649891a6a896849661949384a9647263814376a14361603164a861a864988496619464a86498a8968496a964603264a86498849664a86498849664a86498849664a86498849664a86498849664a864988431)) = box13218_8_gram20_run0 := by decide +kernel

private def box13218_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram20_run0.bind (run row13218Orientation.signs 32 0x31203276217661946384726376a14361326072b964a861a864986398a896849697a46194a184a964936460329381746143616031326064a861a8649891a6a896849661949384a96472638143))).map Grid.toRows)
private def box13218_8_gram20_run32 : Option (Grid 12) := box13218_8_gram20_run32Rows.map Grid.ofRows
private theorem box13218_8_gram20_run32_eq : (box13218_8_gram20_run0.bind (run row13218Orientation.signs 32 0x31203276217661946384726376a14361326072b964a861a864986398a896849697a46194a184a964936460329381746143616031326064a861a8649891a6a896849661949384a96472638143)) = box13218_8_gram20_run32 := by decide +kernel

private def box13218_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_8_gram20_run32.bind (run row13218Orientation.signs 6 0x312032762176619463847263))).map Grid.toRows)
private def box13218_8_gram20_run64 : Option (Grid 12) := box13218_8_gram20_run64Rows.map Grid.ofRows
private theorem box13218_8_gram20_run64_eq : (box13218_8_gram20_run32.bind (run row13218Orientation.signs 6 0x312032762176619463847263)) = box13218_8_gram20_run64 := by decide +kernel

private theorem box13218_8_gram20_run : box13218_8_gram14_right.bind (run row13218Orientation.signs 70 0x31203276217661946384726376a14361326072b964a861a864986398a896849697a46194a184a964936460329381746143616031326064a861a8649891a6a896849661949384a9647263814376a14361603164a861a864988496619464a86498a8968496a964603264a86498849664a86498849664a86498849664a86498849664a86498849664a864988431) = box13218_8_gram20_run64 :=
  run_from_eq row13218Orientation.signs 32 38 0x31203276217661946384726376a14361326072b964a861a864986398a896849697a46194a184a964936460329381746143616031326064a861a8649891a6a896849661949384a9647263814376a14361603164a861a864988496619464a86498a8968496a964603264a86498849664a86498849664a86498849664a86498849664a86498849664a864988431 box13218_8_gram20_run0_eq (run_from_eq row13218Orientation.signs 32 6 0x31203276217661946384726376a14361326072b964a861a864986398a896849697a46194a184a964936460329381746143616031326064a861a8649891a6a896849661949384a96472638143 box13218_8_gram20_run32_eq (box13218_8_gram20_run64_eq))

def box13218_8_gram20 : Tree 12 := .close 70 0x31203276217661946384726376a14361326072b964a861a864986398a896849697a46194a184a964936460329381746143616031326064a861a8649891a6a896849661949384a9647263814376a14361603164a861a864988496619464a86498a8968496a964603264a86498849664a86498849664a86498849664a86498849664a86498849664a864988431
private theorem box13218_8_gram20_checked : box13218_8_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box13218_8_gram20_run (by decide +kernel)

def box13218_8_gram14 : Tree 12 := .split 0 0x0 1 8 (161973164625161) box13218_8_gram15 box13218_8_gram20
private theorem box13218_8_gram14_checked : box13218_8_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box13218_8_gram14_run box13218_8_gram14_left_eq box13218_8_gram14_right_eq box13218_8_gram15_checked box13218_8_gram20_checked

def box13218_8_gram12 : Tree 12 := .split 0 0x0 1 9 (133147085835003) box13218_8_gram13 box13218_8_gram14
private theorem box13218_8_gram12_checked : box13218_8_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_8_gram12_run box13218_8_gram12_left_eq box13218_8_gram12_right_eq box13218_8_gram13_checked box13218_8_gram14_checked

def box13218_8_gram0 : Tree 12 := .split 6 0x21308496b29564a365923260 1 8 (116833522949415) box13218_8_gram1 box13218_8_gram12
private theorem box13218_8_gram0_checked : box13218_8_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_8_start = true :=
  Tree.checkToFrom_split_eq box13218_8_gram0_run box13218_8_gram0_left_eq box13218_8_gram0_right_eq box13218_8_gram1_checked box13218_8_gram12_checked

def box13218_8 : CoherenceTree 12 := .box box13218_8_gram0

theorem box13218_8_checked : box13218_8.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13218_8_gram0)
    box13218_8_start_eq box13218_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
