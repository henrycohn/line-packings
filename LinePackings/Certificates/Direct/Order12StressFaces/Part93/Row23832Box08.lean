module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23832Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23832 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23832_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23832Pattern row23832Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box23832_8_start : Option (Grid 12) := box23832_8_startRows.map Grid.ofRows
private theorem box23832_8_start_eq : (some (angleStart row23832Pattern row23832Cuts (207482242207841, 207851678114774))) = box23832_8_start := by decide +kernel

private def box23832_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_start.bind (run row23832Orientation.signs 14 0x8051502121303210b19821533210b29595b385b3b093958321532130))).map Grid.toRows)
private def box23832_8_gram0_run0 : Option (Grid 12) := box23832_8_gram0_run0Rows.map Grid.ofRows
private theorem box23832_8_gram0_run0_eq : (box23832_8_start.bind (run row23832Orientation.signs 14 0x8051502121303210b19821533210b29595b385b3b093958321532130)) = box23832_8_gram0_run0 := by decide +kernel

private theorem box23832_8_gram0_run : box23832_8_start.bind (run row23832Orientation.signs 14 0x8051502121303210b19821533210b29595b385b3b093958321532130) = box23832_8_gram0_run0 :=
  box23832_8_gram0_run0_eq

private def box23832_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_8_gram0_run0 0 0 1 11 (116174687872762) false).map Grid.toRows)
private def box23832_8_gram0_left : Option (Grid 12) := box23832_8_gram0_leftRows.map Grid.ofRows
private theorem box23832_8_gram0_left_eq : splitChild? row23832Orientation.signs box23832_8_gram0_run0 0 0 1 11 (116174687872762) false = box23832_8_gram0_left := by decide +kernel

private def box23832_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_8_gram0_run0 0 0 1 11 (116174687872762) true).map Grid.toRows)
private def box23832_8_gram0_right : Option (Grid 12) := box23832_8_gram0_rightRows.map Grid.ofRows
private theorem box23832_8_gram0_right_eq : splitChild? row23832Orientation.signs box23832_8_gram0_run0 0 0 1 11 (116174687872762) true = box23832_8_gram0_right := by decide +kernel

private def box23832_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram0_left.bind (run row23832Orientation.signs 9 0xb53232b1b2312130321021b5b25321303210))).map Grid.toRows)
private def box23832_8_gram1_run0 : Option (Grid 12) := box23832_8_gram1_run0Rows.map Grid.ofRows
private theorem box23832_8_gram1_run0_eq : (box23832_8_gram0_left.bind (run row23832Orientation.signs 9 0xb53232b1b2312130321021b5b25321303210)) = box23832_8_gram1_run0 := by decide +kernel

private theorem box23832_8_gram1_run : box23832_8_gram0_left.bind (run row23832Orientation.signs 9 0xb53232b1b2312130321021b5b25321303210) = box23832_8_gram1_run0 :=
  box23832_8_gram1_run0_eq

def box23832_8_gram1 : Tree 12 := .close 9 0xb53232b1b2312130321021b5b25321303210
private theorem box23832_8_gram1_checked : box23832_8_gram1.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box23832_8_gram1_run (by decide +kernel)

private def box23832_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram0_right.bind (run row23832Orientation.signs 3 0xb08380b3b051))).map Grid.toRows)
private def box23832_8_gram2_run0 : Option (Grid 12) := box23832_8_gram2_run0Rows.map Grid.ofRows
private theorem box23832_8_gram2_run0_eq : (box23832_8_gram0_right.bind (run row23832Orientation.signs 3 0xb08380b3b051)) = box23832_8_gram2_run0 := by decide +kernel

private theorem box23832_8_gram2_run : box23832_8_gram0_right.bind (run row23832Orientation.signs 3 0xb08380b3b051) = box23832_8_gram2_run0 :=
  box23832_8_gram2_run0_eq

private def box23832_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_8_gram2_run0 0 0 1 11 (140536772037064) false).map Grid.toRows)
private def box23832_8_gram2_left : Option (Grid 12) := box23832_8_gram2_leftRows.map Grid.ofRows
private theorem box23832_8_gram2_left_eq : splitChild? row23832Orientation.signs box23832_8_gram2_run0 0 0 1 11 (140536772037064) false = box23832_8_gram2_left := by decide +kernel

private def box23832_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_8_gram2_run0 0 0 1 11 (140536772037064) true).map Grid.toRows)
private def box23832_8_gram2_right : Option (Grid 12) := box23832_8_gram2_rightRows.map Grid.ofRows
private theorem box23832_8_gram2_right_eq : splitChild? row23832Orientation.signs box23832_8_gram2_run0 0 0 1 11 (140536772037064) true = box23832_8_gram2_right := by decide +kernel

private def box23832_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram2_left.bind (run row23832Orientation.signs 11 0x21b5b2532130321021b5b2532130321021b5b2533210))).map Grid.toRows)
private def box23832_8_gram3_run0 : Option (Grid 12) := box23832_8_gram3_run0Rows.map Grid.ofRows
private theorem box23832_8_gram3_run0_eq : (box23832_8_gram2_left.bind (run row23832Orientation.signs 11 0x21b5b2532130321021b5b2532130321021b5b2533210)) = box23832_8_gram3_run0 := by decide +kernel

private theorem box23832_8_gram3_run : box23832_8_gram2_left.bind (run row23832Orientation.signs 11 0x21b5b2532130321021b5b2532130321021b5b2533210) = box23832_8_gram3_run0 :=
  box23832_8_gram3_run0_eq

private def box23832_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_8_gram3_run0 0 0 1 11 (128355729954913) false).map Grid.toRows)
private def box23832_8_gram3_left : Option (Grid 12) := box23832_8_gram3_leftRows.map Grid.ofRows
private theorem box23832_8_gram3_left_eq : splitChild? row23832Orientation.signs box23832_8_gram3_run0 0 0 1 11 (128355729954913) false = box23832_8_gram3_left := by decide +kernel

private def box23832_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_8_gram3_run0 0 0 1 11 (128355729954913) true).map Grid.toRows)
private def box23832_8_gram3_right : Option (Grid 12) := box23832_8_gram3_rightRows.map Grid.ofRows
private theorem box23832_8_gram3_right_eq : splitChild? row23832Orientation.signs box23832_8_gram3_run0 0 0 1 11 (128355729954913) true = box23832_8_gram3_right := by decide +kernel

private def box23832_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram3_left.bind (run row23832Orientation.signs 32 0xb43232414231432121303210428774a676a482b3b253849164b0b6907490649091302130321097b876b821b5709484b39083b25360b2b73243b194b043b0b6902130321073b821b590b380b3b25360b2b7324051b03150315021b69074902130321091b521b5738585b3b25354b153b1b051502121303210))).map Grid.toRows)
private def box23832_8_gram4_run0 : Option (Grid 12) := box23832_8_gram4_run0Rows.map Grid.ofRows
private theorem box23832_8_gram4_run0_eq : (box23832_8_gram3_left.bind (run row23832Orientation.signs 32 0xb43232414231432121303210428774a676a482b3b253849164b0b6907490649091302130321097b876b821b5709484b39083b25360b2b73243b194b043b0b6902130321073b821b590b380b3b25360b2b7324051b03150315021b69074902130321091b521b5738585b3b25354b153b1b051502121303210)) = box23832_8_gram4_run0 := by decide +kernel

private def box23832_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram4_run0.bind (run row23832Orientation.signs 28 0xb43232414231432121303210428774a676a482b3b253849164b0b6907490649091302130321097b876b821b5709484b39083b25360b2b732))).map Grid.toRows)
private def box23832_8_gram4_run32 : Option (Grid 12) := box23832_8_gram4_run32Rows.map Grid.ofRows
private theorem box23832_8_gram4_run32_eq : (box23832_8_gram4_run0.bind (run row23832Orientation.signs 28 0xb43232414231432121303210428774a676a482b3b253849164b0b6907490649091302130321097b876b821b5709484b39083b25360b2b732)) = box23832_8_gram4_run32 := by decide +kernel

private theorem box23832_8_gram4_run : box23832_8_gram3_left.bind (run row23832Orientation.signs 60 0xb43232414231432121303210428774a676a482b3b253849164b0b6907490649091302130321097b876b821b5709484b39083b25360b2b73243b194b043b0b6902130321073b821b590b380b3b25360b2b7324051b03150315021b69074902130321091b521b5738585b3b25354b153b1b051502121303210) = box23832_8_gram4_run32 :=
  run_from_eq row23832Orientation.signs 32 28 0xb43232414231432121303210428774a676a482b3b253849164b0b6907490649091302130321097b876b821b5709484b39083b25360b2b73243b194b043b0b6902130321073b821b590b380b3b25360b2b7324051b03150315021b69074902130321091b521b5738585b3b25354b153b1b051502121303210 box23832_8_gram4_run0_eq (box23832_8_gram4_run32_eq)

def box23832_8_gram4 : Tree 12 := .close 60 0xb43232414231432121303210428774a676a482b3b253849164b0b6907490649091302130321097b876b821b5709484b39083b25360b2b73243b194b043b0b6902130321073b821b590b380b3b25360b2b7324051b03150315021b69074902130321091b521b5738585b3b25354b153b1b051502121303210
private theorem box23832_8_gram4_checked : box23832_8_gram4.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box23832_8_gram4_run (by decide +kernel)

private def box23832_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram3_right.bind (run row23832Orientation.signs 26 0x60b2b69060b2b690b25360b232b0b690b25332b074909083b25343514051534132b0a1b4a39480b354b143b150b1b051b0315021))).map Grid.toRows)
private def box23832_8_gram5_run0 : Option (Grid 12) := box23832_8_gram5_run0Rows.map Grid.ofRows
private theorem box23832_8_gram5_run0_eq : (box23832_8_gram3_right.bind (run row23832Orientation.signs 26 0x60b2b69060b2b690b25360b232b0b690b25332b074909083b25343514051534132b0a1b4a39480b354b143b150b1b051b0315021)) = box23832_8_gram5_run0 := by decide +kernel

private theorem box23832_8_gram5_run : box23832_8_gram3_right.bind (run row23832Orientation.signs 26 0x60b2b69060b2b690b25360b232b0b690b25332b074909083b25343514051534132b0a1b4a39480b354b143b150b1b051b0315021) = box23832_8_gram5_run0 :=
  box23832_8_gram5_run0_eq

private def box23832_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_8_gram5_run0 0 0 1 11 (134446250995988) false).map Grid.toRows)
private def box23832_8_gram5_left : Option (Grid 12) := box23832_8_gram5_leftRows.map Grid.ofRows
private theorem box23832_8_gram5_left_eq : splitChild? row23832Orientation.signs box23832_8_gram5_run0 0 0 1 11 (134446250995988) false = box23832_8_gram5_left := by decide +kernel

private def box23832_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23832Orientation.signs box23832_8_gram5_run0 0 0 1 11 (134446250995988) true).map Grid.toRows)
private def box23832_8_gram5_right : Option (Grid 12) := box23832_8_gram5_rightRows.map Grid.ofRows
private theorem box23832_8_gram5_right_eq : splitChild? row23832Orientation.signs box23832_8_gram5_run0 0 0 1 11 (134446250995988) true = box23832_8_gram5_right := by decide +kernel

private def box23832_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram5_left.bind (run row23832Orientation.signs 32 0x907676a460a47094a064a072a09174906490a96076b864a774a6a27676a47094a964b78360b2a072b73294b032b0b6907490649076b873b874a691b5738576a47094b7839083b253a24360b2a372b73243514051534194b064b032b0b690769074907385709485b394b380b3b253425360b254b153b143b150b1b051b031b6906490))).map Grid.toRows)
private def box23832_8_gram6_run0 : Option (Grid 12) := box23832_8_gram6_run0Rows.map Grid.ofRows
private theorem box23832_8_gram6_run0_eq : (box23832_8_gram5_left.bind (run row23832Orientation.signs 32 0x907676a460a47094a064a072a09174906490a96076b864a774a6a27676a47094a964b78360b2a072b73294b032b0b6907490649076b873b874a691b5738576a47094b7839083b253a24360b2a372b73243514051534194b064b032b0b690769074907385709485b394b380b3b253425360b254b153b143b150b1b051b031b6906490)) = box23832_8_gram6_run0 := by decide +kernel

private def box23832_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram6_run0.bind (run row23832Orientation.signs 32 0x907676a460a47094a064a072a09174906490a96076b864a774a6a27676a47094a964b78360b2a072b73294b032b0b6907490649076b873b874a691b5738576a47094))).map Grid.toRows)
private def box23832_8_gram6_run32 : Option (Grid 12) := box23832_8_gram6_run32Rows.map Grid.ofRows
private theorem box23832_8_gram6_run32_eq : (box23832_8_gram6_run0.bind (run row23832Orientation.signs 32 0x907676a460a47094a064a072a09174906490a96076b864a774a6a27676a47094a964b78360b2a072b73294b032b0b6907490649076b873b874a691b5738576a47094)) = box23832_8_gram6_run32 := by decide +kernel

private def box23832_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram6_run32.bind (run row23832Orientation.signs 1 0x9076))).map Grid.toRows)
private def box23832_8_gram6_run64 : Option (Grid 12) := box23832_8_gram6_run64Rows.map Grid.ofRows
private theorem box23832_8_gram6_run64_eq : (box23832_8_gram6_run32.bind (run row23832Orientation.signs 1 0x9076)) = box23832_8_gram6_run64 := by decide +kernel

private theorem box23832_8_gram6_run : box23832_8_gram5_left.bind (run row23832Orientation.signs 65 0x907676a460a47094a064a072a09174906490a96076b864a774a6a27676a47094a964b78360b2a072b73294b032b0b6907490649076b873b874a691b5738576a47094b7839083b253a24360b2a372b73243514051534194b064b032b0b690769074907385709485b394b380b3b253425360b254b153b143b150b1b051b031b6906490) = box23832_8_gram6_run64 :=
  run_from_eq row23832Orientation.signs 32 33 0x907676a460a47094a064a072a09174906490a96076b864a774a6a27676a47094a964b78360b2a072b73294b032b0b6907490649076b873b874a691b5738576a47094b7839083b253a24360b2a372b73243514051534194b064b032b0b690769074907385709485b394b380b3b253425360b254b153b143b150b1b051b031b6906490 box23832_8_gram6_run0_eq (run_from_eq row23832Orientation.signs 32 1 0x907676a460a47094a064a072a09174906490a96076b864a774a6a27676a47094a964b78360b2a072b73294b032b0b6907490649076b873b874a691b5738576a47094 box23832_8_gram6_run32_eq (box23832_8_gram6_run64_eq))

def box23832_8_gram6 : Tree 12 := .close 65 0x907676a460a47094a064a072a09174906490a96076b864a774a6a27676a47094a964b78360b2a072b73294b032b0b6907490649076b873b874a691b5738576a47094b7839083b253a24360b2a372b73243514051534194b064b032b0b690769074907385709485b394b380b3b253425360b254b153b143b150b1b051b031b6906490
private theorem box23832_8_gram6_checked : box23832_8_gram6.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box23832_8_gram6_run (by decide +kernel)

private def box23832_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram5_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_8_gram7_run0 : Option (Grid 12) := box23832_8_gram7_run0Rows.map Grid.ofRows
private theorem box23832_8_gram7_run0_eq : (box23832_8_gram5_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_8_gram7_run0 := by decide +kernel

private theorem box23832_8_gram7_run : box23832_8_gram5_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_8_gram7_run0 :=
  box23832_8_gram7_run0_eq

def box23832_8_gram7 : Tree 12 := .close 1 0xb031
private theorem box23832_8_gram7_checked : box23832_8_gram7.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box23832_8_gram7_run (by decide +kernel)

def box23832_8_gram5 : Tree 12 := .split 26 0x60b2b69060b2b690b25360b232b0b690b25332b074909083b25343514051534132b0a1b4a39480b354b143b150b1b051b0315021 1 11 (134446250995988) box23832_8_gram6 box23832_8_gram7
private theorem box23832_8_gram5_checked : box23832_8_gram5.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box23832_8_gram5_run box23832_8_gram5_left_eq box23832_8_gram5_right_eq box23832_8_gram6_checked box23832_8_gram7_checked

def box23832_8_gram3 : Tree 12 := .split 11 0x21b5b2532130321021b5b2532130321021b5b2533210 1 11 (128355729954913) box23832_8_gram4 box23832_8_gram5
private theorem box23832_8_gram3_checked : box23832_8_gram3.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box23832_8_gram3_run box23832_8_gram3_left_eq box23832_8_gram3_right_eq box23832_8_gram4_checked box23832_8_gram5_checked

private def box23832_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23832_8_gram2_right.bind (run row23832Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23832_8_gram8_run0 : Option (Grid 12) := box23832_8_gram8_run0Rows.map Grid.ofRows
private theorem box23832_8_gram8_run0_eq : (box23832_8_gram2_right.bind (run row23832Orientation.signs 1 0xb031)) = box23832_8_gram8_run0 := by decide +kernel

private theorem box23832_8_gram8_run : box23832_8_gram2_right.bind (run row23832Orientation.signs 1 0xb031) = box23832_8_gram8_run0 :=
  box23832_8_gram8_run0_eq

def box23832_8_gram8 : Tree 12 := .close 1 0xb031
private theorem box23832_8_gram8_checked : box23832_8_gram8.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box23832_8_gram8_run (by decide +kernel)

def box23832_8_gram2 : Tree 12 := .split 3 0xb08380b3b051 1 11 (140536772037064) box23832_8_gram3 box23832_8_gram8
private theorem box23832_8_gram2_checked : box23832_8_gram2.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23832_8_gram2_run box23832_8_gram2_left_eq box23832_8_gram2_right_eq box23832_8_gram3_checked box23832_8_gram8_checked

def box23832_8_gram0 : Tree 12 := .split 14 0x8051502121303210b19821533210b29595b385b3b093958321532130 1 11 (116174687872762) box23832_8_gram1 box23832_8_gram2
private theorem box23832_8_gram0_checked : box23832_8_gram0.checkToFrom row23832Orientation.signs (fun _ => false) box23832_8_start = true :=
  Tree.checkToFrom_split_eq box23832_8_gram0_run box23832_8_gram0_left_eq box23832_8_gram0_right_eq box23832_8_gram1_checked box23832_8_gram2_checked

def box23832_8 : CoherenceTree 12 := .box box23832_8_gram0

theorem box23832_8_checked : box23832_8.withAngles row23832Pattern row23832Orientation.signs row23832Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23832Pattern) (s := row23832Orientation.signs) (cuts := row23832Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23832_8_gram0)
    box23832_8_start_eq box23832_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
