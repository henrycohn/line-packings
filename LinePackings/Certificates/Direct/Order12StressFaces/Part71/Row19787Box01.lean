module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19787 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19787_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19787Pattern row19787Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box19787_1_start : Option (Grid 12) := box19787_1_startRows.map Grid.ofRows
private theorem box19787_1_start_eq : (some (angleStart row19787Pattern row19787Cuts (204157319045446, 204526754952379))) = box19787_1_start := by decide +kernel

private def box19787_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_1_start.bind (run row19787Orientation.signs 17 0x2153a152213032102153213032102153213032102153213032102153814321303210))).map Grid.toRows)
private def box19787_1_gram0_run0 : Option (Grid 12) := box19787_1_gram0_run0Rows.map Grid.ofRows
private theorem box19787_1_gram0_run0_eq : (box19787_1_start.bind (run row19787Orientation.signs 17 0x2153a152213032102153213032102153213032102153213032102153814321303210)) = box19787_1_gram0_run0 := by decide +kernel

private theorem box19787_1_gram0_run : box19787_1_start.bind (run row19787Orientation.signs 17 0x2153a152213032102153213032102153213032102153213032102153814321303210) = box19787_1_gram0_run0 :=
  box19787_1_gram0_run0_eq

private def box19787_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_1_gram0_run0 0 0 3 10 (-104544354822263) false).map Grid.toRows)
private def box19787_1_gram0_left : Option (Grid 12) := box19787_1_gram0_leftRows.map Grid.ofRows
private theorem box19787_1_gram0_left_eq : splitChild? row19787Orientation.signs box19787_1_gram0_run0 0 0 3 10 (-104544354822263) false = box19787_1_gram0_left := by decide +kernel

private def box19787_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_1_gram0_run0 0 0 3 10 (-104544354822263) true).map Grid.toRows)
private def box19787_1_gram0_right : Option (Grid 12) := box19787_1_gram0_rightRows.map Grid.ofRows
private theorem box19787_1_gram0_right_eq : splitChild? row19787Orientation.signs box19787_1_gram0_run0 0 0 3 10 (-104544354822263) true = box19787_1_gram0_right := by decide +kernel

private def box19787_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_1_gram0_left.bind (run row19787Orientation.signs 9 0xb253b352b2313210b3a821a5ba53a352a132))).map Grid.toRows)
private def box19787_1_gram1_run0 : Option (Grid 12) := box19787_1_gram1_run0Rows.map Grid.ofRows
private theorem box19787_1_gram1_run0_eq : (box19787_1_gram0_left.bind (run row19787Orientation.signs 9 0xb253b352b2313210b3a821a5ba53a352a132)) = box19787_1_gram1_run0 := by decide +kernel

private theorem box19787_1_gram1_run : box19787_1_gram0_left.bind (run row19787Orientation.signs 9 0xb253b352b2313210b3a821a5ba53a352a132) = box19787_1_gram1_run0 :=
  box19787_1_gram1_run0_eq

def box19787_1_gram1 : Tree 12 := .close 9 0xb253b352b2313210b3a821a5ba53a352a132
private theorem box19787_1_gram1_checked : box19787_1_gram1.checkToFrom row19787Orientation.signs (fun _ => false) box19787_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box19787_1_gram1_run (by decide +kernel)

private def box19787_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_1_gram0_right.bind (run row19787Orientation.signs 32 0xb081803181b0b084b183b352b0528132b48181b0218082103210b2a882b5b0842153b0528132b481b271b031ba2121808210321082b572b5b783b352a1328132b271b341b721b4802180321082b581b4b7838573827372532153b352b05272b1b481b271b341502121303210b7a881b487a372532153b4814381ba2121303210))).map Grid.toRows)
private def box19787_1_gram2_run0 : Option (Grid 12) := box19787_1_gram2_run0Rows.map Grid.ofRows
private theorem box19787_1_gram2_run0_eq : (box19787_1_gram0_right.bind (run row19787Orientation.signs 32 0xb081803181b0b084b183b352b0528132b48181b0218082103210b2a882b5b0842153b0528132b481b271b031ba2121808210321082b572b5b783b352a1328132b271b341b721b4802180321082b581b4b7838573827372532153b352b05272b1b481b271b341502121303210b7a881b487a372532153b4814381ba2121303210)) = box19787_1_gram2_run0 := by decide +kernel

private def box19787_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_1_gram2_run0.bind (run row19787Orientation.signs 32 0xb081803181b0b084b183b352b0528132b48181b0218082103210b2a882b5b0842153b0528132b481b271b031ba2121808210321082b572b5b783b352a1328132))).map Grid.toRows)
private def box19787_1_gram2_run32 : Option (Grid 12) := box19787_1_gram2_run32Rows.map Grid.ofRows
private theorem box19787_1_gram2_run32_eq : (box19787_1_gram2_run0.bind (run row19787Orientation.signs 32 0xb081803181b0b084b183b352b0528132b48181b0218082103210b2a882b5b0842153b0528132b481b271b031ba2121808210321082b572b5b783b352a1328132)) = box19787_1_gram2_run32 := by decide +kernel

private theorem box19787_1_gram2_run : box19787_1_gram0_right.bind (run row19787Orientation.signs 64 0xb081803181b0b084b183b352b0528132b48181b0218082103210b2a882b5b0842153b0528132b481b271b031ba2121808210321082b572b5b783b352a1328132b271b341b721b4802180321082b581b4b7838573827372532153b352b05272b1b481b271b341502121303210b7a881b487a372532153b4814381ba2121303210) = box19787_1_gram2_run32 :=
  run_from_eq row19787Orientation.signs 32 32 0xb081803181b0b084b183b352b0528132b48181b0218082103210b2a882b5b0842153b0528132b481b271b031ba2121808210321082b572b5b783b352a1328132b271b341b721b4802180321082b581b4b7838573827372532153b352b05272b1b481b271b341502121303210b7a881b487a372532153b4814381ba2121303210 box19787_1_gram2_run0_eq (box19787_1_gram2_run32_eq)

def box19787_1_gram2 : Tree 12 := .close 64 0xb081803181b0b084b183b352b0528132b48181b0218082103210b2a882b5b0842153b0528132b481b271b031ba2121808210321082b572b5b783b352a1328132b271b341b721b4802180321082b581b4b7838573827372532153b352b05272b1b481b271b341502121303210b7a881b487a372532153b4814381ba2121303210
private theorem box19787_1_gram2_checked : box19787_1_gram2.checkToFrom row19787Orientation.signs (fun _ => false) box19787_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box19787_1_gram2_run (by decide +kernel)

def box19787_1_gram0 : Tree 12 := .split 17 0x2153a152213032102153213032102153213032102153213032102153814321303210 3 10 (-104544354822263) box19787_1_gram1 box19787_1_gram2
private theorem box19787_1_gram0_checked : box19787_1_gram0.checkToFrom row19787Orientation.signs (fun _ => false) box19787_1_start = true :=
  Tree.checkToFrom_split_eq box19787_1_gram0_run box19787_1_gram0_left_eq box19787_1_gram0_right_eq box19787_1_gram1_checked box19787_1_gram2_checked

def box19787_1 : CoherenceTree 12 := .box box19787_1_gram0

theorem box19787_1_checked : box19787_1.withAngles row19787Pattern row19787Orientation.signs row19787Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19787Pattern) (s := row19787Orientation.signs) (cuts := row19787Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box19787_1_gram0)
    box19787_1_start_eq box19787_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
