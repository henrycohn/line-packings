module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17480 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17480_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17480Pattern row17480Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box17480_3_start : Option (Grid 12) := box17480_3_startRows.map Grid.ofRows
private theorem box17480_3_start_eq : (some (angleStart row17480Pattern row17480Cuts (207482242207841, 207851678114774))) = box17480_3_start := by decide +kernel

private def box17480_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_start.bind (run row17480Orientation.signs 13 0x21304381328051b884b584a5b285a5b4b574b5a7427571b4a382))).map Grid.toRows)
private def box17480_3_gram0_run0 : Option (Grid 12) := box17480_3_gram0_run0Rows.map Grid.ofRows
private theorem box17480_3_gram0_run0_eq : (box17480_3_start.bind (run row17480Orientation.signs 13 0x21304381328051b884b584a5b285a5b4b574b5a7427571b4a382)) = box17480_3_gram0_run0 := by decide +kernel

private theorem box17480_3_gram0_run : box17480_3_start.bind (run row17480Orientation.signs 13 0x21304381328051b884b584a5b285a5b4b574b5a7427571b4a382) = box17480_3_gram0_run0 :=
  box17480_3_gram0_run0_eq

private def box17480_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_3_gram0_run0 0 0 2 4 (104221635148677) false).map Grid.toRows)
private def box17480_3_gram0_left : Option (Grid 12) := box17480_3_gram0_leftRows.map Grid.ofRows
private theorem box17480_3_gram0_left_eq : splitChild? row17480Orientation.signs box17480_3_gram0_run0 0 0 2 4 (104221635148677) false = box17480_3_gram0_left := by decide +kernel

private def box17480_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_3_gram0_run0 0 0 2 4 (104221635148677) true).map Grid.toRows)
private def box17480_3_gram0_right : Option (Grid 12) := box17480_3_gram0_rightRows.map Grid.ofRows
private theorem box17480_3_gram0_right_eq : splitChild? row17480Orientation.signs box17480_3_gram0_run0 0 0 2 4 (104221635148677) true = box17480_3_gram0_right := by decide +kernel

private def box17480_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram0_left.bind (run row17480Orientation.signs 4 0xb685864240314321))).map Grid.toRows)
private def box17480_3_gram1_run0 : Option (Grid 12) := box17480_3_gram1_run0Rows.map Grid.ofRows
private theorem box17480_3_gram1_run0_eq : (box17480_3_gram0_left.bind (run row17480Orientation.signs 4 0xb685864240314321)) = box17480_3_gram1_run0 := by decide +kernel

private theorem box17480_3_gram1_run : box17480_3_gram0_left.bind (run row17480Orientation.signs 4 0xb685864240314321) = box17480_3_gram1_run0 :=
  box17480_3_gram1_run0_eq

private def box17480_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_3_gram1_run0 0 0 2 4 (70747704738728) false).map Grid.toRows)
private def box17480_3_gram1_left : Option (Grid 12) := box17480_3_gram1_leftRows.map Grid.ofRows
private theorem box17480_3_gram1_left_eq : splitChild? row17480Orientation.signs box17480_3_gram1_run0 0 0 2 4 (70747704738728) false = box17480_3_gram1_left := by decide +kernel

private def box17480_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_3_gram1_run0 0 0 2 4 (70747704738728) true).map Grid.toRows)
private def box17480_3_gram1_right : Option (Grid 12) := box17480_3_gram1_rightRows.map Grid.ofRows
private theorem box17480_3_gram1_right_eq : splitChild? row17480Orientation.signs box17480_3_gram1_run0 0 0 2 4 (70747704738728) true = box17480_3_gram1_right := by decide +kernel

private def box17480_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram1_left.bind (run row17480Orientation.signs 11 0x84b684766485867587b476b4b674b672845287427642))).map Grid.toRows)
private def box17480_3_gram2_run0 : Option (Grid 12) := box17480_3_gram2_run0Rows.map Grid.ofRows
private theorem box17480_3_gram2_run0_eq : (box17480_3_gram1_left.bind (run row17480Orientation.signs 11 0x84b684766485867587b476b4b674b672845287427642)) = box17480_3_gram2_run0 := by decide +kernel

private theorem box17480_3_gram2_run : box17480_3_gram1_left.bind (run row17480Orientation.signs 11 0x84b684766485867587b476b4b674b672845287427642) = box17480_3_gram2_run0 :=
  box17480_3_gram2_run0_eq

def box17480_3_gram2 : Tree 12 := .close 11 0x84b684766485867587b476b4b674b672845287427642
private theorem box17480_3_gram2_checked : box17480_3_gram2.checkToFrom row17480Orientation.signs (fun _ => false) box17480_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box17480_3_gram2_run (by decide +kernel)

private def box17480_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram1_right.bind (run row17480Orientation.signs 32 0x20a7a096a685a075a8b4a5b4b574a27484b250a2a072756270426042403143212130321021b9a2b792b6a09650764076a6b476b4a2b4b674b274a0747064b254764284a5b685a5b4b57464527542))).map Grid.toRows)
private def box17480_3_gram3_run0 : Option (Grid 12) := box17480_3_gram3_run0Rows.map Grid.ofRows
private theorem box17480_3_gram3_run0_eq : (box17480_3_gram1_right.bind (run row17480Orientation.signs 32 0x20a7a096a685a075a8b4a5b4b574a27484b250a2a072756270426042403143212130321021b9a2b792b6a09650764076a6b476b4a2b4b674b274a0747064b254764284a5b685a5b4b57464527542)) = box17480_3_gram3_run0 := by decide +kernel

private def box17480_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram3_run0.bind (run row17480Orientation.signs 7 0x20a7a096a685a075a8b4a5b4b574))).map Grid.toRows)
private def box17480_3_gram3_run32 : Option (Grid 12) := box17480_3_gram3_run32Rows.map Grid.ofRows
private theorem box17480_3_gram3_run32_eq : (box17480_3_gram3_run0.bind (run row17480Orientation.signs 7 0x20a7a096a685a075a8b4a5b4b574)) = box17480_3_gram3_run32 := by decide +kernel

private theorem box17480_3_gram3_run : box17480_3_gram1_right.bind (run row17480Orientation.signs 39 0x20a7a096a685a075a8b4a5b4b574a27484b250a2a072756270426042403143212130321021b9a2b792b6a09650764076a6b476b4a2b4b674b274a0747064b254764284a5b685a5b4b57464527542) = box17480_3_gram3_run32 :=
  run_from_eq row17480Orientation.signs 32 7 0x20a7a096a685a075a8b4a5b4b574a27484b250a2a072756270426042403143212130321021b9a2b792b6a09650764076a6b476b4a2b4b674b274a0747064b254764284a5b685a5b4b57464527542 box17480_3_gram3_run0_eq (box17480_3_gram3_run32_eq)

def box17480_3_gram3 : Tree 12 := .close 39 0x20a7a096a685a075a8b4a5b4b574a27484b250a2a072756270426042403143212130321021b9a2b792b6a09650764076a6b476b4a2b4b674b274a0747064b254764284a5b685a5b4b57464527542
private theorem box17480_3_gram3_checked : box17480_3_gram3.checkToFrom row17480Orientation.signs (fun _ => false) box17480_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17480_3_gram3_run (by decide +kernel)

def box17480_3_gram1 : Tree 12 := .split 4 0xb685864240314321 2 4 (70747704738728) box17480_3_gram2 box17480_3_gram3
private theorem box17480_3_gram1_checked : box17480_3_gram1.checkToFrom row17480Orientation.signs (fun _ => false) box17480_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17480_3_gram1_run box17480_3_gram1_left_eq box17480_3_gram1_right_eq box17480_3_gram2_checked box17480_3_gram3_checked

private def box17480_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram0_right.bind (run row17480Orientation.signs 32 0x40212130321053b891a4a174b0546152714250428032a041b321402194602130321095b4403140219460213043203210a182b6524031213043203210a274b25421544031))).map Grid.toRows)
private def box17480_3_gram4_run0 : Option (Grid 12) := box17480_3_gram4_run0Rows.map Grid.ofRows
private theorem box17480_3_gram4_run0_eq : (box17480_3_gram0_right.bind (run row17480Orientation.signs 32 0x40212130321053b891a4a174b0546152714250428032a041b321402194602130321095b4403140219460213043203210a182b6524031213043203210a274b25421544031)) = box17480_3_gram4_run0 := by decide +kernel

private def box17480_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram4_run0.bind (run row17480Orientation.signs 2 0x40212130))).map Grid.toRows)
private def box17480_3_gram4_run32 : Option (Grid 12) := box17480_3_gram4_run32Rows.map Grid.ofRows
private theorem box17480_3_gram4_run32_eq : (box17480_3_gram4_run0.bind (run row17480Orientation.signs 2 0x40212130)) = box17480_3_gram4_run32 := by decide +kernel

private theorem box17480_3_gram4_run : box17480_3_gram0_right.bind (run row17480Orientation.signs 34 0x40212130321053b891a4a174b0546152714250428032a041b321402194602130321095b4403140219460213043203210a182b6524031213043203210a274b25421544031) = box17480_3_gram4_run32 :=
  run_from_eq row17480Orientation.signs 32 2 0x40212130321053b891a4a174b0546152714250428032a041b321402194602130321095b4403140219460213043203210a182b6524031213043203210a274b25421544031 box17480_3_gram4_run0_eq (box17480_3_gram4_run32_eq)

private def box17480_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_3_gram4_run32 0 0 2 4 (137695565558626) false).map Grid.toRows)
private def box17480_3_gram4_left : Option (Grid 12) := box17480_3_gram4_leftRows.map Grid.ofRows
private theorem box17480_3_gram4_left_eq : splitChild? row17480Orientation.signs box17480_3_gram4_run32 0 0 2 4 (137695565558626) false = box17480_3_gram4_left := by decide +kernel

private def box17480_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_3_gram4_run32 0 0 2 4 (137695565558626) true).map Grid.toRows)
private def box17480_3_gram4_right : Option (Grid 12) := box17480_3_gram4_rightRows.map Grid.ofRows
private theorem box17480_3_gram4_right_eq : splitChild? row17480Orientation.signs box17480_3_gram4_run32 0 0 2 4 (137695565558626) true = box17480_3_gram4_right := by decide +kernel

private def box17480_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram4_left.bind (run row17480Orientation.signs 32 0x40314321402121303210215451934253956243525342923143212130321053b892a6a296a685b3a491a4a17421649231432186a0a69021307120321061b9a395a095b685a07591a4216486b1a031b6909560946061b991b6b685b1a4a274a1747064b0546193645286427642634271426142504240314321b690))).map Grid.toRows)
private def box17480_3_gram5_run0 : Option (Grid 12) := box17480_3_gram5_run0Rows.map Grid.ofRows
private theorem box17480_3_gram5_run0_eq : (box17480_3_gram4_left.bind (run row17480Orientation.signs 32 0x40314321402121303210215451934253956243525342923143212130321053b892a6a296a685b3a491a4a17421649231432186a0a69021307120321061b9a395a095b685a07591a4216486b1a031b6909560946061b991b6b685b1a4a274a1747064b0546193645286427642634271426142504240314321b690)) = box17480_3_gram5_run0 := by decide +kernel

private def box17480_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram5_run0.bind (run row17480Orientation.signs 29 0x40314321402121303210215451934253956243525342923143212130321053b892a6a296a685b3a491a4a17421649231432186a0a69021307120))).map Grid.toRows)
private def box17480_3_gram5_run32 : Option (Grid 12) := box17480_3_gram5_run32Rows.map Grid.ofRows
private theorem box17480_3_gram5_run32_eq : (box17480_3_gram5_run0.bind (run row17480Orientation.signs 29 0x40314321402121303210215451934253956243525342923143212130321053b892a6a296a685b3a491a4a17421649231432186a0a69021307120)) = box17480_3_gram5_run32 := by decide +kernel

private theorem box17480_3_gram5_run : box17480_3_gram4_left.bind (run row17480Orientation.signs 61 0x40314321402121303210215451934253956243525342923143212130321053b892a6a296a685b3a491a4a17421649231432186a0a69021307120321061b9a395a095b685a07591a4216486b1a031b6909560946061b991b6b685b1a4a274a1747064b0546193645286427642634271426142504240314321b690) = box17480_3_gram5_run32 :=
  run_from_eq row17480Orientation.signs 32 29 0x40314321402121303210215451934253956243525342923143212130321053b892a6a296a685b3a491a4a17421649231432186a0a69021307120321061b9a395a095b685a07591a4216486b1a031b6909560946061b991b6b685b1a4a274a1747064b0546193645286427642634271426142504240314321b690 box17480_3_gram5_run0_eq (box17480_3_gram5_run32_eq)

def box17480_3_gram5 : Tree 12 := .close 61 0x40314321402121303210215451934253956243525342923143212130321053b892a6a296a685b3a491a4a17421649231432186a0a69021307120321061b9a395a095b685a07591a4216486b1a031b6909560946061b991b6b685b1a4a274a1747064b0546193645286427642634271426142504240314321b690
private theorem box17480_3_gram5_checked : box17480_3_gram5.checkToFrom row17480Orientation.signs (fun _ => false) box17480_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box17480_3_gram5_run (by decide +kernel)

private def box17480_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_3_gram4_right.bind (run row17480Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17480_3_gram6_run0 : Option (Grid 12) := box17480_3_gram6_run0Rows.map Grid.ofRows
private theorem box17480_3_gram6_run0_eq : (box17480_3_gram4_right.bind (run row17480Orientation.signs 1 0x7042)) = box17480_3_gram6_run0 := by decide +kernel

private theorem box17480_3_gram6_run : box17480_3_gram4_right.bind (run row17480Orientation.signs 1 0x7042) = box17480_3_gram6_run0 :=
  box17480_3_gram6_run0_eq

def box17480_3_gram6 : Tree 12 := .close 1 0x7042
private theorem box17480_3_gram6_checked : box17480_3_gram6.checkToFrom row17480Orientation.signs (fun _ => false) box17480_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box17480_3_gram6_run (by decide +kernel)

def box17480_3_gram4 : Tree 12 := .split 34 0x40212130321053b891a4a174b0546152714250428032a041b321402194602130321095b4403140219460213043203210a182b6524031213043203210a274b25421544031 2 4 (137695565558626) box17480_3_gram5 box17480_3_gram6
private theorem box17480_3_gram4_checked : box17480_3_gram4.checkToFrom row17480Orientation.signs (fun _ => false) box17480_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17480_3_gram4_run box17480_3_gram4_left_eq box17480_3_gram4_right_eq box17480_3_gram5_checked box17480_3_gram6_checked

def box17480_3_gram0 : Tree 12 := .split 13 0x21304381328051b884b584a5b285a5b4b574b5a7427571b4a382 2 4 (104221635148677) box17480_3_gram1 box17480_3_gram4
private theorem box17480_3_gram0_checked : box17480_3_gram0.checkToFrom row17480Orientation.signs (fun _ => false) box17480_3_start = true :=
  Tree.checkToFrom_split_eq box17480_3_gram0_run box17480_3_gram0_left_eq box17480_3_gram0_right_eq box17480_3_gram1_checked box17480_3_gram4_checked

def box17480_3 : CoherenceTree 12 := .box box17480_3_gram0

theorem box17480_3_checked : box17480_3.withAngles row17480Pattern row17480Orientation.signs row17480Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17480Pattern) (s := row17480Orientation.signs) (cuts := row17480Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17480_3_gram0)
    box17480_3_start_eq box17480_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
