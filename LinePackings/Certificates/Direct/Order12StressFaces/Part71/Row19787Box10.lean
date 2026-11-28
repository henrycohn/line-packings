module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19787 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19787_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19787Pattern row19787Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box19787_10_start : Option (Grid 12) := box19787_10_startRows.map Grid.ofRows
private theorem box19787_10_start_eq : (some (angleStart row19787Pattern row19787Cuts (207482242207841, 207851678114774))) = box19787_10_start := by decide +kernel

private def box19787_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_10_start.bind (run row19787Orientation.signs 32 0x2153a152b052b081b271502121303210b78372532153b38187312130321081b4b384215343b1b48121303210b384215343b182302130321081b4b384b084b753215343b1b4812130321081b4b384a1842153b431b031438021303210))).map Grid.toRows)
private def box19787_10_gram0_run0 : Option (Grid 12) := box19787_10_gram0_run0Rows.map Grid.ofRows
private theorem box19787_10_gram0_run0_eq : (box19787_10_start.bind (run row19787Orientation.signs 32 0x2153a152b052b081b271502121303210b78372532153b38187312130321081b4b384215343b1b48121303210b384215343b182302130321081b4b384b084b753215343b1b4812130321081b4b384a1842153b431b031438021303210)) = box19787_10_gram0_run0 := by decide +kernel

private def box19787_10_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_10_gram0_run0.bind (run row19787Orientation.signs 14 0x2153a152b052b081b271502121303210b78372532153b38187312130))).map Grid.toRows)
private def box19787_10_gram0_run32 : Option (Grid 12) := box19787_10_gram0_run32Rows.map Grid.ofRows
private theorem box19787_10_gram0_run32_eq : (box19787_10_gram0_run0.bind (run row19787Orientation.signs 14 0x2153a152b052b081b271502121303210b78372532153b38187312130)) = box19787_10_gram0_run32 := by decide +kernel

private theorem box19787_10_gram0_run : box19787_10_start.bind (run row19787Orientation.signs 46 0x2153a152b052b081b271502121303210b78372532153b38187312130321081b4b384215343b1b48121303210b384215343b182302130321081b4b384b084b753215343b1b4812130321081b4b384a1842153b431b031438021303210) = box19787_10_gram0_run32 :=
  run_from_eq row19787Orientation.signs 32 14 0x2153a152b052b081b271502121303210b78372532153b38187312130321081b4b384215343b1b48121303210b384215343b182302130321081b4b384b084b753215343b1b4812130321081b4b384a1842153b431b031438021303210 box19787_10_gram0_run0_eq (box19787_10_gram0_run32_eq)

private def box19787_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_10_gram0_run32 0 0 1 10 (126328999588932) false).map Grid.toRows)
private def box19787_10_gram0_left : Option (Grid 12) := box19787_10_gram0_leftRows.map Grid.ofRows
private theorem box19787_10_gram0_left_eq : splitChild? row19787Orientation.signs box19787_10_gram0_run32 0 0 1 10 (126328999588932) false = box19787_10_gram0_left := by decide +kernel

private def box19787_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_10_gram0_run32 0 0 1 10 (126328999588932) true).map Grid.toRows)
private def box19787_10_gram0_right : Option (Grid 12) := box19787_10_gram0_rightRows.map Grid.ofRows
private theorem box19787_10_gram0_right_eq : splitChild? row19787Orientation.signs box19787_10_gram0_run32 0 0 1 10 (126328999588932) true = box19787_10_gram0_right := by decide +kernel

private def box19787_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_10_gram0_left.bind (run row19787Orientation.signs 7 0xb84181b0b180b052b2a1ba41ba21))).map Grid.toRows)
private def box19787_10_gram1_run0 : Option (Grid 12) := box19787_10_gram1_run0Rows.map Grid.ofRows
private theorem box19787_10_gram1_run0_eq : (box19787_10_gram0_left.bind (run row19787Orientation.signs 7 0xb84181b0b180b052b2a1ba41ba21)) = box19787_10_gram1_run0 := by decide +kernel

private theorem box19787_10_gram1_run : box19787_10_gram0_left.bind (run row19787Orientation.signs 7 0xb84181b0b180b052b2a1ba41ba21) = box19787_10_gram1_run0 :=
  box19787_10_gram1_run0_eq

def box19787_10_gram1 : Tree 12 := .close 7 0xb84181b0b180b052b2a1ba41ba21
private theorem box19787_10_gram1_checked : box19787_10_gram1.checkToFrom row19787Orientation.signs (fun _ => false) box19787_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box19787_10_gram1_run (by decide +kernel)

private def box19787_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_10_gram0_right.bind (run row19787Orientation.signs 28 0x843181b0b05243b180b1b310b2a8b0528210b2a882b52175851072b5b78380b1b721b310b052b2a882b5b1a5857387a1ba818510b2108210))).map Grid.toRows)
private def box19787_10_gram2_run0 : Option (Grid 12) := box19787_10_gram2_run0Rows.map Grid.ofRows
private theorem box19787_10_gram2_run0_eq : (box19787_10_gram0_right.bind (run row19787Orientation.signs 28 0x843181b0b05243b180b1b310b2a8b0528210b2a882b52175851072b5b78380b1b721b310b052b2a882b5b1a5857387a1ba818510b2108210)) = box19787_10_gram2_run0 := by decide +kernel

private theorem box19787_10_gram2_run : box19787_10_gram0_right.bind (run row19787Orientation.signs 28 0x843181b0b05243b180b1b310b2a8b0528210b2a882b52175851072b5b78380b1b721b310b052b2a882b5b1a5857387a1ba818510b2108210) = box19787_10_gram2_run0 :=
  box19787_10_gram2_run0_eq

def box19787_10_gram2 : Tree 12 := .close 28 0x843181b0b05243b180b1b310b2a8b0528210b2a882b52175851072b5b78380b1b721b310b052b2a882b5b1a5857387a1ba818510b2108210
private theorem box19787_10_gram2_checked : box19787_10_gram2.checkToFrom row19787Orientation.signs (fun _ => false) box19787_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box19787_10_gram2_run (by decide +kernel)

def box19787_10_gram0 : Tree 12 := .split 46 0x2153a152b052b081b271502121303210b78372532153b38187312130321081b4b384215343b1b48121303210b384215343b182302130321081b4b384b084b753215343b1b4812130321081b4b384a1842153b431b031438021303210 1 10 (126328999588932) box19787_10_gram1 box19787_10_gram2
private theorem box19787_10_gram0_checked : box19787_10_gram0.checkToFrom row19787Orientation.signs (fun _ => false) box19787_10_start = true :=
  Tree.checkToFrom_split_eq box19787_10_gram0_run box19787_10_gram0_left_eq box19787_10_gram0_right_eq box19787_10_gram1_checked box19787_10_gram2_checked

def box19787_10 : CoherenceTree 12 := .box box19787_10_gram0

theorem box19787_10_checked : box19787_10.withAngles row19787Pattern row19787Orientation.signs row19787Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19787Pattern) (s := row19787Orientation.signs) (cuts := row19787Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box19787_10_gram0)
    box19787_10_start_eq box19787_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
