module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19787Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19787 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19787_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19787Pattern row19787Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box19787_2_start : Option (Grid 12) := box19787_2_startRows.map Grid.ofRows
private theorem box19787_2_start_eq : (some (angleStart row19787Pattern row19787Cuts (204526754952379, 204896190859312))) = box19787_2_start := by decide +kernel

private def box19787_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_2_start.bind (run row19787Orientation.signs 16 0x81b4213032102153a152b4812130321021532130321021538143438021303210))).map Grid.toRows)
private def box19787_2_gram0_run0 : Option (Grid 12) := box19787_2_gram0_run0Rows.map Grid.ofRows
private theorem box19787_2_gram0_run0_eq : (box19787_2_start.bind (run row19787Orientation.signs 16 0x81b4213032102153a152b4812130321021532130321021538143438021303210)) = box19787_2_gram0_run0 := by decide +kernel

private theorem box19787_2_gram0_run : box19787_2_start.bind (run row19787Orientation.signs 16 0x81b4213032102153a152b4812130321021532130321021538143438021303210) = box19787_2_gram0_run0 :=
  box19787_2_gram0_run0_eq

private def box19787_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_2_gram0_run0 0 0 3 10 (-104912912225087) false).map Grid.toRows)
private def box19787_2_gram0_left : Option (Grid 12) := box19787_2_gram0_leftRows.map Grid.ofRows
private theorem box19787_2_gram0_left_eq : splitChild? row19787Orientation.signs box19787_2_gram0_run0 0 0 3 10 (-104912912225087) false = box19787_2_gram0_left := by decide +kernel

private def box19787_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19787Orientation.signs box19787_2_gram0_run0 0 0 3 10 (-104912912225087) true).map Grid.toRows)
private def box19787_2_gram0_right : Option (Grid 12) := box19787_2_gram0_rightRows.map Grid.ofRows
private theorem box19787_2_gram0_right_eq : splitChild? row19787Orientation.signs box19787_2_gram0_run0 0 0 3 10 (-104912912225087) true = box19787_2_gram0_right := by decide +kernel

private def box19787_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_2_gram0_left.bind (run row19787Orientation.signs 10 0xb253b352b2313210b3a821a5ba53a352a132b321))).map Grid.toRows)
private def box19787_2_gram1_run0 : Option (Grid 12) := box19787_2_gram1_run0Rows.map Grid.ofRows
private theorem box19787_2_gram1_run0_eq : (box19787_2_gram0_left.bind (run row19787Orientation.signs 10 0xb253b352b2313210b3a821a5ba53a352a132b321)) = box19787_2_gram1_run0 := by decide +kernel

private theorem box19787_2_gram1_run : box19787_2_gram0_left.bind (run row19787Orientation.signs 10 0xb253b352b2313210b3a821a5ba53a352a132b321) = box19787_2_gram1_run0 :=
  box19787_2_gram1_run0_eq

def box19787_2_gram1 : Tree 12 := .close 10 0xb253b352b2313210b3a821a5ba53a352a132b321
private theorem box19787_2_gram1_checked : box19787_2_gram1.checkToFrom row19787Orientation.signs (fun _ => false) box19787_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box19787_2_gram1_run (by decide +kernel)

private def box19787_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_2_gram0_right.bind (run row19787Orientation.signs 32 0xb183b352b27181b02180321072b5b084b783b18372532153b352b0528132b481b381b72181b021803210b2a882b5b0842153b0528132b4815021218082103210b2a882b58132ba21218082103210b2a882b58132213082103210b2a882b52153a1328132b271ba21213082103210b7a882b58573827372532153a13272b1b271ba2121303210b7a881b487a372532153a132b481ba2121303210))).map Grid.toRows)
private def box19787_2_gram2_run0 : Option (Grid 12) := box19787_2_gram2_run0Rows.map Grid.ofRows
private theorem box19787_2_gram2_run0_eq : (box19787_2_gram0_right.bind (run row19787Orientation.signs 32 0xb183b352b27181b02180321072b5b084b783b18372532153b352b0528132b481b381b72181b021803210b2a882b5b0842153b0528132b4815021218082103210b2a882b58132ba21218082103210b2a882b58132213082103210b2a882b52153a1328132b271ba21213082103210b7a882b58573827372532153a13272b1b271ba2121303210b7a881b487a372532153a132b481ba2121303210)) = box19787_2_gram2_run0 := by decide +kernel

private def box19787_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_2_gram2_run0.bind (run row19787Orientation.signs 32 0xb183b352b27181b02180321072b5b084b783b18372532153b352b0528132b481b381b72181b021803210b2a882b5b0842153b0528132b4815021218082103210b2a882b58132ba21218082103210b2a882b58132213082103210))).map Grid.toRows)
private def box19787_2_gram2_run32 : Option (Grid 12) := box19787_2_gram2_run32Rows.map Grid.ofRows
private theorem box19787_2_gram2_run32_eq : (box19787_2_gram2_run0.bind (run row19787Orientation.signs 32 0xb183b352b27181b02180321072b5b084b783b18372532153b352b0528132b481b381b72181b021803210b2a882b5b0842153b0528132b4815021218082103210b2a882b58132ba21218082103210b2a882b58132213082103210)) = box19787_2_gram2_run32 := by decide +kernel

private def box19787_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19787_2_gram2_run32.bind (run row19787Orientation.signs 13 0xb183b352b27181b02180321072b5b084b783b18372532153b352))).map Grid.toRows)
private def box19787_2_gram2_run64 : Option (Grid 12) := box19787_2_gram2_run64Rows.map Grid.ofRows
private theorem box19787_2_gram2_run64_eq : (box19787_2_gram2_run32.bind (run row19787Orientation.signs 13 0xb183b352b27181b02180321072b5b084b783b18372532153b352)) = box19787_2_gram2_run64 := by decide +kernel

private theorem box19787_2_gram2_run : box19787_2_gram0_right.bind (run row19787Orientation.signs 77 0xb183b352b27181b02180321072b5b084b783b18372532153b352b0528132b481b381b72181b021803210b2a882b5b0842153b0528132b4815021218082103210b2a882b58132ba21218082103210b2a882b58132213082103210b2a882b52153a1328132b271ba21213082103210b7a882b58573827372532153a13272b1b271ba2121303210b7a881b487a372532153a132b481ba2121303210) = box19787_2_gram2_run64 :=
  run_from_eq row19787Orientation.signs 32 45 0xb183b352b27181b02180321072b5b084b783b18372532153b352b0528132b481b381b72181b021803210b2a882b5b0842153b0528132b4815021218082103210b2a882b58132ba21218082103210b2a882b58132213082103210b2a882b52153a1328132b271ba21213082103210b7a882b58573827372532153a13272b1b271ba2121303210b7a881b487a372532153a132b481ba2121303210 box19787_2_gram2_run0_eq (run_from_eq row19787Orientation.signs 32 13 0xb183b352b27181b02180321072b5b084b783b18372532153b352b0528132b481b381b72181b021803210b2a882b5b0842153b0528132b4815021218082103210b2a882b58132ba21218082103210b2a882b58132213082103210 box19787_2_gram2_run32_eq (box19787_2_gram2_run64_eq))

def box19787_2_gram2 : Tree 12 := .close 77 0xb183b352b27181b02180321072b5b084b783b18372532153b352b0528132b481b381b72181b021803210b2a882b5b0842153b0528132b4815021218082103210b2a882b58132ba21218082103210b2a882b58132213082103210b2a882b52153a1328132b271ba21213082103210b7a882b58573827372532153a13272b1b271ba2121303210b7a881b487a372532153a132b481ba2121303210
private theorem box19787_2_gram2_checked : box19787_2_gram2.checkToFrom row19787Orientation.signs (fun _ => false) box19787_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box19787_2_gram2_run (by decide +kernel)

def box19787_2_gram0 : Tree 12 := .split 16 0x81b4213032102153a152b4812130321021532130321021538143438021303210 3 10 (-104912912225087) box19787_2_gram1 box19787_2_gram2
private theorem box19787_2_gram0_checked : box19787_2_gram0.checkToFrom row19787Orientation.signs (fun _ => false) box19787_2_start = true :=
  Tree.checkToFrom_split_eq box19787_2_gram0_run box19787_2_gram0_left_eq box19787_2_gram0_right_eq box19787_2_gram1_checked box19787_2_gram2_checked

def box19787_2 : CoherenceTree 12 := .box box19787_2_gram0

theorem box19787_2_checked : box19787_2.withAngles row19787Pattern row19787Orientation.signs row19787Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19787Pattern) (s := row19787Orientation.signs) (cuts := row19787Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box19787_2_gram0)
    box19787_2_start_eq box19787_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
