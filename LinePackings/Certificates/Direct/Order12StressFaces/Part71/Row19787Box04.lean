module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19787 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19787_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19787Pattern row19787Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19787_4_start : Option (Grid 12) := box19787_4_startRows.map Grid.ofRows
private theorem box19787_4_start_eq : (some (angleStart row19787Pattern row19787Cuts (205265626766245, 205635062673177))) = box19787_4_start := by decide +kernel

private def box19787_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_4_start.bind (run row19787Orientation.signs 24 0x8230321081b4b0842153b4812130321081b42153b4812130321081b4213032102153b48132102153b031814021303210))).map Grid.toRows)
private def box19787_4_gram0_run0 : Option (Grid 12) := box19787_4_gram0_run0Rows.map Grid.ofRows
private theorem box19787_4_gram0_run0_eq : (box19787_4_start.bind (run row19787Orientation.signs 24 0x8230321081b4b0842153b4812130321081b42153b4812130321081b4213032102153b48132102153b031814021303210)) = box19787_4_gram0_run0 := by decide +kernel

private theorem box19787_4_gram0_run : box19787_4_start.bind (run row19787Orientation.signs 24 0x8230321081b4b0842153b4812130321081b42153b4812130321081b4213032102153b48132102153b031814021303210) = box19787_4_gram0_run0 :=
  box19787_4_gram0_run0_eq

private def box19787_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_4_gram0_run0 0 0 3 10 (-105646451096380) false).map Grid.toRows)
private def box19787_4_gram0_left : Option (Grid 12) := box19787_4_gram0_leftRows.map Grid.ofRows
private theorem box19787_4_gram0_left_eq : splitChild? row19787Orientation.signs box19787_4_gram0_run0 0 0 3 10 (-105646451096380) false = box19787_4_gram0_left := by decide +kernel

private def box19787_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_4_gram0_run0 0 0 3 10 (-105646451096380) true).map Grid.toRows)
private def box19787_4_gram0_right : Option (Grid 12) := box19787_4_gram0_rightRows.map Grid.ofRows
private theorem box19787_4_gram0_right_eq : splitChild? row19787Orientation.signs box19787_4_gram0_run0 0 0 3 10 (-105646451096380) true = box19787_4_gram0_right := by decide +kernel

private def box19787_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_4_gram0_left.bind (run row19787Orientation.signs 10 0xb253b352b2313210b3a821a5ba53a352a1322130))).map Grid.toRows)
private def box19787_4_gram1_run0 : Option (Grid 12) := box19787_4_gram1_run0Rows.map Grid.ofRows
private theorem box19787_4_gram1_run0_eq : (box19787_4_gram0_left.bind (run row19787Orientation.signs 10 0xb253b352b2313210b3a821a5ba53a352a1322130)) = box19787_4_gram1_run0 := by decide +kernel

private theorem box19787_4_gram1_run : box19787_4_gram0_left.bind (run row19787Orientation.signs 10 0xb253b352b2313210b3a821a5ba53a352a1322130) = box19787_4_gram1_run0 :=
  box19787_4_gram1_run0_eq

def box19787_4_gram1 : Tree 12 := .close 10 0xb253b352b2313210b3a821a5ba53a352a1322130
private theorem box19787_4_gram1_checked : box19787_4_gram1.checkToFrom row19787Orientation.signs (fun _ => false) box19787_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box19787_4_gram1_run (by decide +kernel)

private def box19787_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_4_gram0_right.bind (run row19787Orientation.signs 22 0xb052b2a882b58210215332102153ba2150212130321085732153a152b2713210b7a887a3a0837253ba212130))).map Grid.toRows)
private def box19787_4_gram2_run0 : Option (Grid 12) := box19787_4_gram2_run0Rows.map Grid.ofRows
private theorem box19787_4_gram2_run0_eq : (box19787_4_gram0_right.bind (run row19787Orientation.signs 22 0xb052b2a882b58210215332102153ba2150212130321085732153a152b2713210b7a887a3a0837253ba212130)) = box19787_4_gram2_run0 := by decide +kernel

private theorem box19787_4_gram2_run : box19787_4_gram0_right.bind (run row19787Orientation.signs 22 0xb052b2a882b58210215332102153ba2150212130321085732153a152b2713210b7a887a3a0837253ba212130) = box19787_4_gram2_run0 :=
  box19787_4_gram2_run0_eq

private def box19787_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_4_gram2_run0 0 0 1 10 (127106557723942) false).map Grid.toRows)
private def box19787_4_gram2_left : Option (Grid 12) := box19787_4_gram2_leftRows.map Grid.ofRows
private theorem box19787_4_gram2_left_eq : splitChild? row19787Orientation.signs box19787_4_gram2_run0 0 0 1 10 (127106557723942) false = box19787_4_gram2_left := by decide +kernel

private def box19787_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_4_gram2_run0 0 0 1 10 (127106557723942) true).map Grid.toRows)
private def box19787_4_gram2_right : Option (Grid 12) := box19787_4_gram2_rightRows.map Grid.ofRows
private theorem box19787_4_gram2_right_eq : splitChild? row19787Orientation.signs box19787_4_gram2_run0 0 0 1 10 (127106557723942) true = box19787_4_gram2_right := by decide +kernel

private def box19787_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_4_gram2_left.bind (run row19787Orientation.signs 19 0xb432b481b381438142814251823181b0b4803210b0a821a5b052a0b154a1b2a1a051ba41ba21))).map Grid.toRows)
private def box19787_4_gram3_run0 : Option (Grid 12) := box19787_4_gram3_run0Rows.map Grid.ofRows
private theorem box19787_4_gram3_run0_eq : (box19787_4_gram2_left.bind (run row19787Orientation.signs 19 0xb432b481b381438142814251823181b0b4803210b0a821a5b052a0b154a1b2a1a051ba41ba21)) = box19787_4_gram3_run0 := by decide +kernel

private theorem box19787_4_gram3_run : box19787_4_gram2_left.bind (run row19787Orientation.signs 19 0xb432b481b381438142814251823181b0b4803210b0a821a5b052a0b154a1b2a1a051ba41ba21) = box19787_4_gram3_run0 :=
  box19787_4_gram3_run0_eq

def box19787_4_gram3 : Tree 12 := .close 19 0xb432b481b381438142814251823181b0b4803210b0a821a5b052a0b154a1b2a1a051ba41ba21
private theorem box19787_4_gram3_checked : box19787_4_gram3.checkToFrom row19787Orientation.signs (fun _ => false) box19787_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box19787_4_gram3_run (by decide +kernel)

private def box19787_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_4_gram2_right.bind (run row19787Orientation.signs 17 0xb081803181b081a5b084b1838573b352b05287a1b48181b0b2a882b5b052b2a8ba81))).map Grid.toRows)
private def box19787_4_gram4_run0 : Option (Grid 12) := box19787_4_gram4_run0Rows.map Grid.ofRows
private theorem box19787_4_gram4_run0_eq : (box19787_4_gram2_right.bind (run row19787Orientation.signs 17 0xb081803181b081a5b084b1838573b352b05287a1b48181b0b2a882b5b052b2a8ba81)) = box19787_4_gram4_run0 := by decide +kernel

private theorem box19787_4_gram4_run : box19787_4_gram2_right.bind (run row19787Orientation.signs 17 0xb081803181b081a5b084b1838573b352b05287a1b48181b0b2a882b5b052b2a8ba81) = box19787_4_gram4_run0 :=
  box19787_4_gram4_run0_eq

def box19787_4_gram4 : Tree 12 := .close 17 0xb081803181b081a5b084b1838573b352b05287a1b48181b0b2a882b5b052b2a8ba81
private theorem box19787_4_gram4_checked : box19787_4_gram4.checkToFrom row19787Orientation.signs (fun _ => false) box19787_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box19787_4_gram4_run (by decide +kernel)

def box19787_4_gram2 : Tree 12 := .split 22 0xb052b2a882b58210215332102153ba2150212130321085732153a152b2713210b7a887a3a0837253ba212130 1 10 (127106557723942) box19787_4_gram3 box19787_4_gram4
private theorem box19787_4_gram2_checked : box19787_4_gram2.checkToFrom row19787Orientation.signs (fun _ => false) box19787_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box19787_4_gram2_run box19787_4_gram2_left_eq box19787_4_gram2_right_eq box19787_4_gram3_checked box19787_4_gram4_checked

def box19787_4_gram0 : Tree 12 := .split 24 0x8230321081b4b0842153b4812130321081b42153b4812130321081b4213032102153b48132102153b031814021303210 3 10 (-105646451096380) box19787_4_gram1 box19787_4_gram2
private theorem box19787_4_gram0_checked : box19787_4_gram0.checkToFrom row19787Orientation.signs (fun _ => false) box19787_4_start = true :=
  Tree.checkToFrom_split_eq box19787_4_gram0_run box19787_4_gram0_left_eq box19787_4_gram0_right_eq box19787_4_gram1_checked box19787_4_gram2_checked

def box19787_4 : CoherenceTree 12 := .box box19787_4_gram0

theorem box19787_4_checked : box19787_4.withAngles row19787Pattern row19787Orientation.signs row19787Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19787Pattern) (s := row19787Orientation.signs) (cuts := row19787Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19787_4_gram0)
    box19787_4_start_eq box19787_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
