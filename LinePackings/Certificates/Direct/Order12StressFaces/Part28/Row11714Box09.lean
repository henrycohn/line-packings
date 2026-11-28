module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11714_9_start : Option (Grid 12) := box11714_9_startRows.map Grid.ofRows
private theorem box11714_9_start_eq : (some (angleStart row11714Pattern row11714Cuts (207112806300908, 207482242207841))) = box11714_9_start := by decide +kernel

private def box11714_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_9_start.bind (run row11714Orientation.signs 32 0x324121303241213032412130a08232412130432087ba74ba82ba42baba87b987b387a387a087a4b582b574a5b2a582a597657083b1738173a0733241403121304320321087ba85ba75ba42ba85b7a3b7ba87a387a4b5a08370834031213087ba75a8b3a8ba8787a3))).map Grid.toRows)
private def box11714_9_gram0_run0 : Option (Grid 12) := box11714_9_gram0_run0Rows.map Grid.ofRows
private theorem box11714_9_gram0_run0_eq : (box11714_9_start.bind (run row11714Orientation.signs 32 0x324121303241213032412130a08232412130432087ba74ba82ba42baba87b987b387a387a087a4b582b574a5b2a582a597657083b1738173a0733241403121304320321087ba85ba75ba42ba85b7a3b7ba87a387a4b5a08370834031213087ba75a8b3a8ba8787a3)) = box11714_9_gram0_run0 := by decide +kernel

private def box11714_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_9_gram0_run0.bind (run row11714Orientation.signs 20 0x324121303241213032412130a08232412130432087ba74ba82ba42baba87b987b387a387a087a4b5))).map Grid.toRows)
private def box11714_9_gram0_run32 : Option (Grid 12) := box11714_9_gram0_run32Rows.map Grid.ofRows
private theorem box11714_9_gram0_run32_eq : (box11714_9_gram0_run0.bind (run row11714Orientation.signs 20 0x324121303241213032412130a08232412130432087ba74ba82ba42baba87b987b387a387a087a4b5)) = box11714_9_gram0_run32 := by decide +kernel

private theorem box11714_9_gram0_run : box11714_9_start.bind (run row11714Orientation.signs 52 0x324121303241213032412130a08232412130432087ba74ba82ba42baba87b987b387a387a087a4b582b574a5b2a582a597657083b1738173a0733241403121304320321087ba85ba75ba42ba85b7a3b7ba87a387a4b5a08370834031213087ba75a8b3a8ba8787a3) = box11714_9_gram0_run32 :=
  run_from_eq row11714Orientation.signs 32 20 0x324121303241213032412130a08232412130432087ba74ba82ba42baba87b987b387a387a087a4b582b574a5b2a582a597657083b1738173a0733241403121304320321087ba85ba75ba42ba85b7a3b7ba87a387a4b5a08370834031213087ba75a8b3a8ba8787a3 box11714_9_gram0_run0_eq (box11714_9_gram0_run32_eq)

private def box11714_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_9_gram0_run32 0 0 5 9 (85512130412712) false).map Grid.toRows)
private def box11714_9_gram0_left : Option (Grid 12) := box11714_9_gram0_leftRows.map Grid.ofRows
private theorem box11714_9_gram0_left_eq : splitChild? row11714Orientation.signs box11714_9_gram0_run32 0 0 5 9 (85512130412712) false = box11714_9_gram0_left := by decide +kernel

private def box11714_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_9_gram0_run32 0 0 5 9 (85512130412712) true).map Grid.toRows)
private def box11714_9_gram0_right : Option (Grid 12) := box11714_9_gram0_rightRows.map Grid.ofRows
private theorem box11714_9_gram0_right_eq : splitChild? row11714Orientation.signs box11714_9_gram0_run32 0 0 5 9 (85512130412712) true = box11714_9_gram0_right := by decide +kernel

private def box11714_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_9_gram0_left.bind (run row11714Orientation.signs 25 0xb783b3a287a1321021a881a7a187a1b4b187a194b183b3a23241a130213091b4a194b1743241213074ba42baa49532412130))).map Grid.toRows)
private def box11714_9_gram1_run0 : Option (Grid 12) := box11714_9_gram1_run0Rows.map Grid.ofRows
private theorem box11714_9_gram1_run0_eq : (box11714_9_gram0_left.bind (run row11714Orientation.signs 25 0xb783b3a287a1321021a881a7a187a1b4b187a194b183b3a23241a130213091b4a194b1743241213074ba42baa49532412130)) = box11714_9_gram1_run0 := by decide +kernel

private theorem box11714_9_gram1_run : box11714_9_gram0_left.bind (run row11714Orientation.signs 25 0xb783b3a287a1321021a881a7a187a1b4b187a194b183b3a23241a130213091b4a194b1743241213074ba42baa49532412130) = box11714_9_gram1_run0 :=
  box11714_9_gram1_run0_eq

def box11714_9_gram1 : Tree 12 := .close 25 0xb783b3a287a1321021a881a7a187a1b4b187a194b183b3a23241a130213091b4a194b1743241213074ba42baa49532412130
private theorem box11714_9_gram1_checked : box11714_9_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box11714_9_gram1_run (by decide +kernel)

private def box11714_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_9_gram0_right.bind (run row11714Orientation.signs 4 0x60a2a68786954031))).map Grid.toRows)
private def box11714_9_gram2_run0 : Option (Grid 12) := box11714_9_gram2_run0Rows.map Grid.ofRows
private theorem box11714_9_gram2_run0_eq : (box11714_9_gram0_right.bind (run row11714Orientation.signs 4 0x60a2a68786954031)) = box11714_9_gram2_run0 := by decide +kernel

private theorem box11714_9_gram2_run : box11714_9_gram0_right.bind (run row11714Orientation.signs 4 0x60a2a68786954031) = box11714_9_gram2_run0 :=
  box11714_9_gram2_run0_eq

private def box11714_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_9_gram2_run0 0 0 5 6 (84912728881972) false).map Grid.toRows)
private def box11714_9_gram2_left : Option (Grid 12) := box11714_9_gram2_leftRows.map Grid.ofRows
private theorem box11714_9_gram2_left_eq : splitChild? row11714Orientation.signs box11714_9_gram2_run0 0 0 5 6 (84912728881972) false = box11714_9_gram2_left := by decide +kernel

private def box11714_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_9_gram2_run0 0 0 5 6 (84912728881972) true).map Grid.toRows)
private def box11714_9_gram2_right : Option (Grid 12) := box11714_9_gram2_rightRows.map Grid.ofRows
private theorem box11714_9_gram2_right_eq : splitChild? row11714Orientation.signs box11714_9_gram2_run0 0 0 5 6 (84912728881972) true = box11714_9_gram2_right := by decide +kernel

private def box11714_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_9_gram2_left.bind (run row11714Orientation.signs 23 0xb78387b0b780b340431080b740b7b08770b44031431040bab0a8a087b0a2b0624031432042ba7465b26540314320))).map Grid.toRows)
private def box11714_9_gram3_run0 : Option (Grid 12) := box11714_9_gram3_run0Rows.map Grid.ofRows
private theorem box11714_9_gram3_run0_eq : (box11714_9_gram2_left.bind (run row11714Orientation.signs 23 0xb78387b0b780b340431080b740b7b08770b44031431040bab0a8a087b0a2b0624031432042ba7465b26540314320)) = box11714_9_gram3_run0 := by decide +kernel

private theorem box11714_9_gram3_run : box11714_9_gram2_left.bind (run row11714Orientation.signs 23 0xb78387b0b780b340431080b740b7b08770b44031431040bab0a8a087b0a2b0624031432042ba7465b26540314320) = box11714_9_gram3_run0 :=
  box11714_9_gram3_run0_eq

def box11714_9_gram3 : Tree 12 := .close 23 0xb78387b0b780b340431080b740b7b08770b44031431040bab0a8a087b0a2b0624031432042ba7465b26540314320
private theorem box11714_9_gram3_checked : box11714_9_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_9_gram3_run (by decide +kernel)

private def box11714_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_9_gram2_right.bind (run row11714Orientation.signs 3 0x879686959765))).map Grid.toRows)
private def box11714_9_gram4_run0 : Option (Grid 12) := box11714_9_gram4_run0Rows.map Grid.ofRows
private theorem box11714_9_gram4_run0_eq : (box11714_9_gram2_right.bind (run row11714Orientation.signs 3 0x879686959765)) = box11714_9_gram4_run0 := by decide +kernel

private theorem box11714_9_gram4_run : box11714_9_gram2_right.bind (run row11714Orientation.signs 3 0x879686959765) = box11714_9_gram4_run0 :=
  box11714_9_gram4_run0_eq

def box11714_9_gram4 : Tree 12 := .close 3 0x879686959765
private theorem box11714_9_gram4_checked : box11714_9_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box11714_9_gram4_run (by decide +kernel)

def box11714_9_gram2 : Tree 12 := .split 4 0x60a2a68786954031 5 6 (84912728881972) box11714_9_gram3 box11714_9_gram4
private theorem box11714_9_gram2_checked : box11714_9_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11714_9_gram2_run box11714_9_gram2_left_eq box11714_9_gram2_right_eq box11714_9_gram3_checked box11714_9_gram4_checked

def box11714_9_gram0 : Tree 12 := .split 52 0x324121303241213032412130a08232412130432087ba74ba82ba42baba87b987b387a387a087a4b582b574a5b2a582a597657083b1738173a0733241403121304320321087ba85ba75ba42ba85b7a3b7ba87a387a4b5a08370834031213087ba75a8b3a8ba8787a3 5 9 (85512130412712) box11714_9_gram1 box11714_9_gram2
private theorem box11714_9_gram0_checked : box11714_9_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_9_start = true :=
  Tree.checkToFrom_split_eq box11714_9_gram0_run box11714_9_gram0_left_eq box11714_9_gram0_right_eq box11714_9_gram1_checked box11714_9_gram2_checked

def box11714_9 : CoherenceTree 12 := .box box11714_9_gram0

theorem box11714_9_checked : box11714_9.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11714_9_gram0)
    box11714_9_start_eq box11714_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
