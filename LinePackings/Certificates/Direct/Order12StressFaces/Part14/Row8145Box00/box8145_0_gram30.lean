module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box00.Bounds

/-! # Gram checks for row 8145 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_0_gram30_run : box8145_0_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_0_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_0_gram0_right

private def box8145_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram0_right 0 0 4 5 (108883598559678) false).map Grid.toRows)
private def box8145_0_gram30_left : Option (Grid 12) := box8145_0_gram30_leftRows.map Grid.ofRows
private theorem box8145_0_gram30_left_eq : splitChild? row8145Orientation.signs box8145_0_gram0_right 0 0 4 5 (108883598559678) false = box8145_0_gram30_left := by decide +kernel

private def box8145_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram0_right 0 0 4 5 (108883598559678) true).map Grid.toRows)
private def box8145_0_gram30_right : Option (Grid 12) := box8145_0_gram30_rightRows.map Grid.ofRows
private theorem box8145_0_gram30_right_eq : splitChild? row8145Orientation.signs box8145_0_gram0_right 0 0 4 5 (108883598559678) true = box8145_0_gram30_right := by decide +kernel

private theorem box8145_0_gram31_run : box8145_0_gram30_left.bind (run row8145Orientation.signs 0 0x0) = box8145_0_gram30_left :=
  run_from_zero row8145Orientation.signs 0 box8145_0_gram30_left

private def box8145_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram30_left 0 0 5 6 (108883598559678) false).map Grid.toRows)
private def box8145_0_gram31_left : Option (Grid 12) := box8145_0_gram31_leftRows.map Grid.ofRows
private theorem box8145_0_gram31_left_eq : splitChild? row8145Orientation.signs box8145_0_gram30_left 0 0 5 6 (108883598559678) false = box8145_0_gram31_left := by decide +kernel

private def box8145_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram30_left 0 0 5 6 (108883598559678) true).map Grid.toRows)
private def box8145_0_gram31_right : Option (Grid 12) := box8145_0_gram31_rightRows.map Grid.ofRows
private theorem box8145_0_gram31_right_eq : splitChild? row8145Orientation.signs box8145_0_gram30_left 0 0 5 6 (108883598559678) true = box8145_0_gram31_right := by decide +kernel

private def box8145_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram31_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_0_gram32_run0 : Option (Grid 12) := box8145_0_gram32_run0Rows.map Grid.ofRows
private theorem box8145_0_gram32_run0_eq : (box8145_0_gram31_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_0_gram32_run0 := by decide +kernel

private theorem box8145_0_gram32_run : box8145_0_gram31_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_0_gram32_run0 :=
  box8145_0_gram32_run0_eq

private def box8145_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram32_run0 0 0 1 5 (125473212053848) false).map Grid.toRows)
private def box8145_0_gram32_left : Option (Grid 12) := box8145_0_gram32_leftRows.map Grid.ofRows
private theorem box8145_0_gram32_left_eq : splitChild? row8145Orientation.signs box8145_0_gram32_run0 0 0 1 5 (125473212053848) false = box8145_0_gram32_left := by decide +kernel

private def box8145_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram32_run0 0 0 1 5 (125473212053848) true).map Grid.toRows)
private def box8145_0_gram32_right : Option (Grid 12) := box8145_0_gram32_rightRows.map Grid.ofRows
private theorem box8145_0_gram32_right_eq : splitChild? row8145Orientation.signs box8145_0_gram32_run0 0 0 1 5 (125473212053848) true = box8145_0_gram32_right := by decide +kernel

private theorem box8145_0_gram33_run : box8145_0_gram32_left.bind (run row8145Orientation.signs 0 0x0) = box8145_0_gram32_left :=
  run_from_zero row8145Orientation.signs 0 box8145_0_gram32_left

private def box8145_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram32_left 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box8145_0_gram33_left : Option (Grid 12) := box8145_0_gram33_leftRows.map Grid.ofRows
private theorem box8145_0_gram33_left_eq : splitChild? row8145Orientation.signs box8145_0_gram32_left 0 0 4 5 (61246738316794) false = box8145_0_gram33_left := by decide +kernel

private def box8145_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram32_left 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box8145_0_gram33_right : Option (Grid 12) := box8145_0_gram33_rightRows.map Grid.ofRows
private theorem box8145_0_gram33_right_eq : splitChild? row8145Orientation.signs box8145_0_gram32_left 0 0 4 5 (61246738316794) true = box8145_0_gram33_right := by decide +kernel

private def box8145_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram33_left.bind (run row8145Orientation.signs 19 0x2130321021545142213032102154514221303210215451422130321021545142213032102154))).map Grid.toRows)
private def box8145_0_gram34_run0 : Option (Grid 12) := box8145_0_gram34_run0Rows.map Grid.ofRows
private theorem box8145_0_gram34_run0_eq : (box8145_0_gram33_left.bind (run row8145Orientation.signs 19 0x2130321021545142213032102154514221303210215451422130321021545142213032102154)) = box8145_0_gram34_run0 := by decide +kernel

private theorem box8145_0_gram34_run : box8145_0_gram33_left.bind (run row8145Orientation.signs 19 0x2130321021545142213032102154514221303210215451422130321021545142213032102154) = box8145_0_gram34_run0 :=
  box8145_0_gram34_run0_eq

private def box8145_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram34_run0 0 0 5 6 (60825094006576) false).map Grid.toRows)
private def box8145_0_gram34_left : Option (Grid 12) := box8145_0_gram34_leftRows.map Grid.ofRows
private theorem box8145_0_gram34_left_eq : splitChild? row8145Orientation.signs box8145_0_gram34_run0 0 0 5 6 (60825094006576) false = box8145_0_gram34_left := by decide +kernel

private def box8145_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram34_run0 0 0 5 6 (60825094006576) true).map Grid.toRows)
private def box8145_0_gram34_right : Option (Grid 12) := box8145_0_gram34_rightRows.map Grid.ofRows
private theorem box8145_0_gram34_right_eq : splitChild? row8145Orientation.signs box8145_0_gram34_run0 0 0 5 6 (60825094006576) true = box8145_0_gram34_right := by decide +kernel

private def box8145_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram34_left.bind (run row8145Orientation.signs 19 0x516461525142213032102165615465a251422130321042a6a465a2652165615465a2a452a265))).map Grid.toRows)
private def box8145_0_gram35_run0 : Option (Grid 12) := box8145_0_gram35_run0Rows.map Grid.ofRows
private theorem box8145_0_gram35_run0_eq : (box8145_0_gram34_left.bind (run row8145Orientation.signs 19 0x516461525142213032102165615465a251422130321042a6a465a2652165615465a2a452a265)) = box8145_0_gram35_run0 := by decide +kernel

private theorem box8145_0_gram35_run : box8145_0_gram34_left.bind (run row8145Orientation.signs 19 0x516461525142213032102165615465a251422130321042a6a465a2652165615465a2a452a265) = box8145_0_gram35_run0 :=
  box8145_0_gram35_run0_eq

def box8145_0_gram35 : Tree 12 := .close 19 0x516461525142213032102165615465a251422130321042a6a465a2652165615465a2a452a265
private theorem box8145_0_gram35_checked : box8145_0_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram35_run (by decide +kernel)

private def box8145_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram34_right.bind (run row8145Orientation.signs 32 0x516454626152425165212130321021655164615451626152546165212130321021655162615265212130321021655162615265212130321021655162615265212130321021545162615221303210))).map Grid.toRows)
private def box8145_0_gram36_run0 : Option (Grid 12) := box8145_0_gram36_run0Rows.map Grid.ofRows
private theorem box8145_0_gram36_run0_eq : (box8145_0_gram34_right.bind (run row8145Orientation.signs 32 0x516454626152425165212130321021655164615451626152546165212130321021655162615265212130321021655162615265212130321021655162615265212130321021545162615221303210)) = box8145_0_gram36_run0 := by decide +kernel

private def box8145_0_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram36_run0.bind (run row8145Orientation.signs 7 0x5164546261524251652121303210))).map Grid.toRows)
private def box8145_0_gram36_run32 : Option (Grid 12) := box8145_0_gram36_run32Rows.map Grid.ofRows
private theorem box8145_0_gram36_run32_eq : (box8145_0_gram36_run0.bind (run row8145Orientation.signs 7 0x5164546261524251652121303210)) = box8145_0_gram36_run32 := by decide +kernel

private theorem box8145_0_gram36_run : box8145_0_gram34_right.bind (run row8145Orientation.signs 39 0x516454626152425165212130321021655164615451626152546165212130321021655162615265212130321021655162615265212130321021655162615265212130321021545162615221303210) = box8145_0_gram36_run32 :=
  run_from_eq row8145Orientation.signs 32 7 0x516454626152425165212130321021655164615451626152546165212130321021655162615265212130321021655162615265212130321021655162615265212130321021545162615221303210 box8145_0_gram36_run0_eq (box8145_0_gram36_run32_eq)

def box8145_0_gram36 : Tree 12 := .close 39 0x516454626152425165212130321021655164615451626152546165212130321021655162615265212130321021655162615265212130321021655162615265212130321021545162615221303210
private theorem box8145_0_gram36_checked : box8145_0_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram34_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram36_run (by decide +kernel)

def box8145_0_gram34 : Tree 12 := .split 19 0x2130321021545142213032102154514221303210215451422130321021545142213032102154 5 6 (60825094006576) box8145_0_gram35 box8145_0_gram36
private theorem box8145_0_gram34_checked : box8145_0_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram33_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram34_run box8145_0_gram34_left_eq box8145_0_gram34_right_eq box8145_0_gram35_checked box8145_0_gram36_checked

private def box8145_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452))).map Grid.toRows)
private def box8145_0_gram37_run0 : Option (Grid 12) := box8145_0_gram37_run0Rows.map Grid.ofRows
private theorem box8145_0_gram37_run0_eq : (box8145_0_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452)) = box8145_0_gram37_run0 := by decide +kernel

private theorem box8145_0_gram37_run : box8145_0_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452) = box8145_0_gram37_run0 :=
  box8145_0_gram37_run0_eq

private def box8145_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram37_run0 0 0 5 6 (61246738316794) false).map Grid.toRows)
private def box8145_0_gram37_left : Option (Grid 12) := box8145_0_gram37_leftRows.map Grid.ofRows
private theorem box8145_0_gram37_left_eq : splitChild? row8145Orientation.signs box8145_0_gram37_run0 0 0 5 6 (61246738316794) false = box8145_0_gram37_left := by decide +kernel

private def box8145_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram37_run0 0 0 5 6 (61246738316794) true).map Grid.toRows)
private def box8145_0_gram37_right : Option (Grid 12) := box8145_0_gram37_rightRows.map Grid.ofRows
private theorem box8145_0_gram37_right_eq : splitChild? row8145Orientation.signs box8145_0_gram37_run0 0 0 5 6 (61246738316794) true = box8145_0_gram37_right := by decide +kernel

private def box8145_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram37_left.bind (run row8145Orientation.signs 32 0x418551848564815486a285a25162864282412130321081a6a26542652165a184856465a28192a1625162a45291422130321082a6a465a26542652165865465a2a15221303210a265216565a2a265))).map Grid.toRows)
private def box8145_0_gram38_run0 : Option (Grid 12) := box8145_0_gram38_run0Rows.map Grid.ofRows
private theorem box8145_0_gram38_run0_eq : (box8145_0_gram37_left.bind (run row8145Orientation.signs 32 0x418551848564815486a285a25162864282412130321081a6a26542652165a184856465a28192a1625162a45291422130321082a6a465a26542652165865465a2a15221303210a265216565a2a265)) = box8145_0_gram38_run0 := by decide +kernel

private def box8145_0_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram38_run0.bind (run row8145Orientation.signs 7 0x418551848564815486a285a25162))).map Grid.toRows)
private def box8145_0_gram38_run32 : Option (Grid 12) := box8145_0_gram38_run32Rows.map Grid.ofRows
private theorem box8145_0_gram38_run32_eq : (box8145_0_gram38_run0.bind (run row8145Orientation.signs 7 0x418551848564815486a285a25162)) = box8145_0_gram38_run32 := by decide +kernel

private theorem box8145_0_gram38_run : box8145_0_gram37_left.bind (run row8145Orientation.signs 39 0x418551848564815486a285a25162864282412130321081a6a26542652165a184856465a28192a1625162a45291422130321082a6a465a26542652165865465a2a15221303210a265216565a2a265) = box8145_0_gram38_run32 :=
  run_from_eq row8145Orientation.signs 32 7 0x418551848564815486a285a25162864282412130321081a6a26542652165a184856465a28192a1625162a45291422130321082a6a465a26542652165865465a2a15221303210a265216565a2a265 box8145_0_gram38_run0_eq (box8145_0_gram38_run32_eq)

def box8145_0_gram38 : Tree 12 := .close 39 0x418551848564815486a285a25162864282412130321081a6a26542652165a184856465a28192a1625162a45291422130321082a6a465a26542652165865465a2a15221303210a265216565a2a265
private theorem box8145_0_gram38_checked : box8145_0_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram37_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram38_run (by decide +kernel)

private def box8145_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram37_right.bind (run row8145Orientation.signs 2 0x82a68654))).map Grid.toRows)
private def box8145_0_gram39_run0 : Option (Grid 12) := box8145_0_gram39_run0Rows.map Grid.ofRows
private theorem box8145_0_gram39_run0_eq : (box8145_0_gram37_right.bind (run row8145Orientation.signs 2 0x82a68654)) = box8145_0_gram39_run0 := by decide +kernel

private theorem box8145_0_gram39_run : box8145_0_gram37_right.bind (run row8145Orientation.signs 2 0x82a68654) = box8145_0_gram39_run0 :=
  box8145_0_gram39_run0_eq

private def box8145_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram39_run0 0 0 1 5 (86131158558049) false).map Grid.toRows)
private def box8145_0_gram39_left : Option (Grid 12) := box8145_0_gram39_leftRows.map Grid.ofRows
private theorem box8145_0_gram39_left_eq : splitChild? row8145Orientation.signs box8145_0_gram39_run0 0 0 1 5 (86131158558049) false = box8145_0_gram39_left := by decide +kernel

private def box8145_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram39_run0 0 0 1 5 (86131158558049) true).map Grid.toRows)
private def box8145_0_gram39_right : Option (Grid 12) := box8145_0_gram39_rightRows.map Grid.ofRows
private theorem box8145_0_gram39_right_eq : splitChild? row8145Orientation.signs box8145_0_gram39_run0 0 0 1 5 (86131158558049) true = box8145_0_gram39_right := by decide +kernel

private def box8145_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram39_left.bind (run row8145Orientation.signs 32 0x41a881a686a5a465a184a16261528691a4619651854165212130321021a6a1849154a162516261528142a4612130321082a621a6a184a16261528691a46182412130321021a6a184a1626152a46121303210a1848192a1626152a46196519251824121303210a162a15261522130321021659154))).map Grid.toRows)
private def box8145_0_gram40_run0 : Option (Grid 12) := box8145_0_gram40_run0Rows.map Grid.ofRows
private theorem box8145_0_gram40_run0_eq : (box8145_0_gram39_left.bind (run row8145Orientation.signs 32 0x41a881a686a5a465a184a16261528691a4619651854165212130321021a6a1849154a162516261528142a4612130321082a621a6a184a16261528691a46182412130321021a6a184a1626152a46121303210a1848192a1626152a46196519251824121303210a162a15261522130321021659154)) = box8145_0_gram40_run0 := by decide +kernel

private def box8145_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram40_run0.bind (run row8145Orientation.signs 26 0x41a881a686a5a465a184a16261528691a4619651854165212130321021a6a1849154a162516261528142a4612130321082a621a6))).map Grid.toRows)
private def box8145_0_gram40_run32 : Option (Grid 12) := box8145_0_gram40_run32Rows.map Grid.ofRows
private theorem box8145_0_gram40_run32_eq : (box8145_0_gram40_run0.bind (run row8145Orientation.signs 26 0x41a881a686a5a465a184a16261528691a4619651854165212130321021a6a1849154a162516261528142a4612130321082a621a6)) = box8145_0_gram40_run32 := by decide +kernel

private theorem box8145_0_gram40_run : box8145_0_gram39_left.bind (run row8145Orientation.signs 58 0x41a881a686a5a465a184a16261528691a4619651854165212130321021a6a1849154a162516261528142a4612130321082a621a6a184a16261528691a46182412130321021a6a184a1626152a46121303210a1848192a1626152a46196519251824121303210a162a15261522130321021659154) = box8145_0_gram40_run32 :=
  run_from_eq row8145Orientation.signs 32 26 0x41a881a686a5a465a184a16261528691a4619651854165212130321021a6a1849154a162516261528142a4612130321082a621a6a184a16261528691a46182412130321021a6a184a1626152a46121303210a1848192a1626152a46196519251824121303210a162a15261522130321021659154 box8145_0_gram40_run0_eq (box8145_0_gram40_run32_eq)

def box8145_0_gram40 : Tree 12 := .close 58 0x41a881a686a5a465a184a16261528691a4619651854165212130321021a6a1849154a162516261528142a4612130321082a621a6a184a16261528691a46182412130321021a6a184a1626152a46121303210a1848192a1626152a46196519251824121303210a162a15261522130321021659154
private theorem box8145_0_gram40_checked : box8145_0_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram40_run (by decide +kernel)

private def box8145_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram39_right.bind (run row8145Orientation.signs 9 0x615265212130321051622130321021652154))).map Grid.toRows)
private def box8145_0_gram41_run0 : Option (Grid 12) := box8145_0_gram41_run0Rows.map Grid.ofRows
private theorem box8145_0_gram41_run0_eq : (box8145_0_gram39_right.bind (run row8145Orientation.signs 9 0x615265212130321051622130321021652154)) = box8145_0_gram41_run0 := by decide +kernel

private theorem box8145_0_gram41_run : box8145_0_gram39_right.bind (run row8145Orientation.signs 9 0x615265212130321051622130321021652154) = box8145_0_gram41_run0 :=
  box8145_0_gram41_run0_eq

def box8145_0_gram41 : Tree 12 := .close 9 0x615265212130321051622130321021652154
private theorem box8145_0_gram41_checked : box8145_0_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram41_run (by decide +kernel)

def box8145_0_gram39 : Tree 12 := .split 2 0x82a68654 1 5 (86131158558049) box8145_0_gram40 box8145_0_gram41
private theorem box8145_0_gram39_checked : box8145_0_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram37_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram39_run box8145_0_gram39_left_eq box8145_0_gram39_right_eq box8145_0_gram40_checked box8145_0_gram41_checked

def box8145_0_gram37 : Tree 12 := .split 3 0x92549154a452 5 6 (61246738316794) box8145_0_gram38 box8145_0_gram39
private theorem box8145_0_gram37_checked : box8145_0_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram37_run box8145_0_gram37_left_eq box8145_0_gram37_right_eq box8145_0_gram38_checked box8145_0_gram39_checked

def box8145_0_gram33 : Tree 12 := .split 0 0x0 4 5 (61246738316794) box8145_0_gram34 box8145_0_gram37
private theorem box8145_0_gram33_checked : box8145_0_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram33_run box8145_0_gram33_left_eq box8145_0_gram33_right_eq box8145_0_gram34_checked box8145_0_gram37_checked

private def box8145_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram32_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_0_gram42_run0 : Option (Grid 12) := box8145_0_gram42_run0Rows.map Grid.ofRows
private theorem box8145_0_gram42_run0_eq : (box8145_0_gram32_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_0_gram42_run0 := by decide +kernel

private theorem box8145_0_gram42_run : box8145_0_gram32_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_0_gram42_run0 :=
  box8145_0_gram42_run0_eq

private def box8145_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram42_run0 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box8145_0_gram42_left : Option (Grid 12) := box8145_0_gram42_leftRows.map Grid.ofRows
private theorem box8145_0_gram42_left_eq : splitChild? row8145Orientation.signs box8145_0_gram42_run0 0 0 4 5 (61246738316794) false = box8145_0_gram42_left := by decide +kernel

private def box8145_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram42_run0 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box8145_0_gram42_right : Option (Grid 12) := box8145_0_gram42_rightRows.map Grid.ofRows
private theorem box8145_0_gram42_right_eq : splitChild? row8145Orientation.signs box8145_0_gram42_run0 0 0 4 5 (61246738316794) true = box8145_0_gram42_right := by decide +kernel

private def box8145_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram42_left.bind (run row8145Orientation.signs 5 0x42102154405251425041))).map Grid.toRows)
private def box8145_0_gram43_run0 : Option (Grid 12) := box8145_0_gram43_run0Rows.map Grid.ofRows
private theorem box8145_0_gram43_run0_eq : (box8145_0_gram42_left.bind (run row8145Orientation.signs 5 0x42102154405251425041)) = box8145_0_gram43_run0 := by decide +kernel

private theorem box8145_0_gram43_run : box8145_0_gram42_left.bind (run row8145Orientation.signs 5 0x42102154405251425041) = box8145_0_gram43_run0 :=
  box8145_0_gram43_run0_eq

def box8145_0_gram43 : Tree 12 := .close 5 0x42102154405251425041
private theorem box8145_0_gram43_checked : box8145_0_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram43_run (by decide +kernel)

private def box8145_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram42_right.bind (run row8145Orientation.signs 26 0x21545142213032102154514221303210215451422130321021545142213043103210215451422130321021545142213032102154))).map Grid.toRows)
private def box8145_0_gram44_run0 : Option (Grid 12) := box8145_0_gram44_run0Rows.map Grid.ofRows
private theorem box8145_0_gram44_run0_eq : (box8145_0_gram42_right.bind (run row8145Orientation.signs 26 0x21545142213032102154514221303210215451422130321021545142213043103210215451422130321021545142213032102154)) = box8145_0_gram44_run0 := by decide +kernel

private theorem box8145_0_gram44_run : box8145_0_gram42_right.bind (run row8145Orientation.signs 26 0x21545142213032102154514221303210215451422130321021545142213043103210215451422130321021545142213032102154) = box8145_0_gram44_run0 :=
  box8145_0_gram44_run0_eq

private def box8145_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram44_run0 0 0 5 6 (61246738316794) false).map Grid.toRows)
private def box8145_0_gram44_left : Option (Grid 12) := box8145_0_gram44_leftRows.map Grid.ofRows
private theorem box8145_0_gram44_left_eq : splitChild? row8145Orientation.signs box8145_0_gram44_run0 0 0 5 6 (61246738316794) false = box8145_0_gram44_left := by decide +kernel

private def box8145_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram44_run0 0 0 5 6 (61246738316794) true).map Grid.toRows)
private def box8145_0_gram44_right : Option (Grid 12) := box8145_0_gram44_rightRows.map Grid.ofRows
private theorem box8145_0_gram44_right_eq : splitChild? row8145Orientation.signs box8145_0_gram44_run0 0 0 5 6 (61246738316794) true = box8145_0_gram44_right := by decide +kernel

private def box8145_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram44_left.bind (run row8145Orientation.signs 12 0x21a661a5a16565a2a162a1522130321021a6a265a165a152))).map Grid.toRows)
private def box8145_0_gram45_run0 : Option (Grid 12) := box8145_0_gram45_run0Rows.map Grid.ofRows
private theorem box8145_0_gram45_run0_eq : (box8145_0_gram44_left.bind (run row8145Orientation.signs 12 0x21a661a5a16565a2a162a1522130321021a6a265a165a152)) = box8145_0_gram45_run0 := by decide +kernel

private theorem box8145_0_gram45_run : box8145_0_gram44_left.bind (run row8145Orientation.signs 12 0x21a661a5a16565a2a162a1522130321021a6a265a165a152) = box8145_0_gram45_run0 :=
  box8145_0_gram45_run0_eq

def box8145_0_gram45 : Tree 12 := .close 12 0x21a661a5a16565a2a162a1522130321021a6a265a165a152
private theorem box8145_0_gram45_checked : box8145_0_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram45_run (by decide +kernel)

private def box8145_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram44_right.bind (run row8145Orientation.signs 14 0x30616321213063203210216551626152605251426341432121303210))).map Grid.toRows)
private def box8145_0_gram46_run0 : Option (Grid 12) := box8145_0_gram46_run0Rows.map Grid.ofRows
private theorem box8145_0_gram46_run0_eq : (box8145_0_gram44_right.bind (run row8145Orientation.signs 14 0x30616321213063203210216551626152605251426341432121303210)) = box8145_0_gram46_run0 := by decide +kernel

private theorem box8145_0_gram46_run : box8145_0_gram44_right.bind (run row8145Orientation.signs 14 0x30616321213063203210216551626152605251426341432121303210) = box8145_0_gram46_run0 :=
  box8145_0_gram46_run0_eq

def box8145_0_gram46 : Tree 12 := .close 14 0x30616321213063203210216551626152605251426341432121303210
private theorem box8145_0_gram46_checked : box8145_0_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram46_run (by decide +kernel)

def box8145_0_gram44 : Tree 12 := .split 26 0x21545142213032102154514221303210215451422130321021545142213043103210215451422130321021545142213032102154 5 6 (61246738316794) box8145_0_gram45 box8145_0_gram46
private theorem box8145_0_gram44_checked : box8145_0_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram44_run box8145_0_gram44_left_eq box8145_0_gram44_right_eq box8145_0_gram45_checked box8145_0_gram46_checked

def box8145_0_gram42 : Tree 12 := .split 1 0x5041 4 5 (61246738316794) box8145_0_gram43 box8145_0_gram44
private theorem box8145_0_gram42_checked : box8145_0_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram32_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram42_run box8145_0_gram42_left_eq box8145_0_gram42_right_eq box8145_0_gram43_checked box8145_0_gram44_checked

def box8145_0_gram32 : Tree 12 := .split 1 0xa265 1 5 (125473212053848) box8145_0_gram33 box8145_0_gram42
private theorem box8145_0_gram32_checked : box8145_0_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram32_run box8145_0_gram32_left_eq box8145_0_gram32_right_eq box8145_0_gram33_checked box8145_0_gram42_checked

private def box8145_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062))).map Grid.toRows)
private def box8145_0_gram47_run0 : Option (Grid 12) := box8145_0_gram47_run0Rows.map Grid.ofRows
private theorem box8145_0_gram47_run0_eq : (box8145_0_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062)) = box8145_0_gram47_run0 := by decide +kernel

private theorem box8145_0_gram47_run : box8145_0_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062) = box8145_0_gram47_run0 :=
  box8145_0_gram47_run0_eq

private def box8145_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram47_run0 0 0 1 5 (125473212053848) false).map Grid.toRows)
private def box8145_0_gram47_left : Option (Grid 12) := box8145_0_gram47_leftRows.map Grid.ofRows
private theorem box8145_0_gram47_left_eq : splitChild? row8145Orientation.signs box8145_0_gram47_run0 0 0 1 5 (125473212053848) false = box8145_0_gram47_left := by decide +kernel

private def box8145_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram47_run0 0 0 1 5 (125473212053848) true).map Grid.toRows)
private def box8145_0_gram47_right : Option (Grid 12) := box8145_0_gram47_rightRows.map Grid.ofRows
private theorem box8145_0_gram47_right_eq : splitChild? row8145Orientation.signs box8145_0_gram47_run0 0 0 1 5 (125473212053848) true = box8145_0_gram47_right := by decide +kernel

private theorem box8145_0_gram48_run : box8145_0_gram47_left.bind (run row8145Orientation.signs 0 0x0) = box8145_0_gram47_left :=
  run_from_zero row8145Orientation.signs 0 box8145_0_gram47_left

private def box8145_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram47_left 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box8145_0_gram48_left : Option (Grid 12) := box8145_0_gram48_leftRows.map Grid.ofRows
private theorem box8145_0_gram48_left_eq : splitChild? row8145Orientation.signs box8145_0_gram47_left 0 0 4 5 (61246738316794) false = box8145_0_gram48_left := by decide +kernel

private def box8145_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram47_left 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box8145_0_gram48_right : Option (Grid 12) := box8145_0_gram48_rightRows.map Grid.ofRows
private theorem box8145_0_gram48_right_eq : splitChild? row8145Orientation.signs box8145_0_gram47_left 0 0 4 5 (61246738316794) true = box8145_0_gram48_right := by decide +kernel

private def box8145_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram48_left.bind (run row8145Orientation.signs 14 0x52616521215451626152514221303210215451625142213032102154))).map Grid.toRows)
private def box8145_0_gram49_run0 : Option (Grid 12) := box8145_0_gram49_run0Rows.map Grid.ofRows
private theorem box8145_0_gram49_run0_eq : (box8145_0_gram48_left.bind (run row8145Orientation.signs 14 0x52616521215451626152514221303210215451625142213032102154)) = box8145_0_gram49_run0 := by decide +kernel

private theorem box8145_0_gram49_run : box8145_0_gram48_left.bind (run row8145Orientation.signs 14 0x52616521215451626152514221303210215451625142213032102154) = box8145_0_gram49_run0 :=
  box8145_0_gram49_run0_eq

def box8145_0_gram49 : Tree 12 := .close 14 0x52616521215451626152514221303210215451625142213032102154
private theorem box8145_0_gram49_checked : box8145_0_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram49_run (by decide +kernel)

private def box8145_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram48_right.bind (run row8145Orientation.signs 32 0x6541652121303210218481925162615282412130321082a62184a2548192829182412140a4b882a68196b864a254405196b8a4b8b465b8649164516496548654925491546542))).map Grid.toRows)
private def box8145_0_gram50_run0 : Option (Grid 12) := box8145_0_gram50_run0Rows.map Grid.ofRows
private theorem box8145_0_gram50_run0_eq : (box8145_0_gram48_right.bind (run row8145Orientation.signs 32 0x6541652121303210218481925162615282412130321082a62184a2548192829182412140a4b882a68196b864a254405196b8a4b8b465b8649164516496548654925491546542)) = box8145_0_gram50_run0 := by decide +kernel

private def box8145_0_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram50_run0.bind (run row8145Orientation.signs 3 0x654165212130))).map Grid.toRows)
private def box8145_0_gram50_run32 : Option (Grid 12) := box8145_0_gram50_run32Rows.map Grid.ofRows
private theorem box8145_0_gram50_run32_eq : (box8145_0_gram50_run0.bind (run row8145Orientation.signs 3 0x654165212130)) = box8145_0_gram50_run32 := by decide +kernel

private theorem box8145_0_gram50_run : box8145_0_gram48_right.bind (run row8145Orientation.signs 35 0x6541652121303210218481925162615282412130321082a62184a2548192829182412140a4b882a68196b864a254405196b8a4b8b465b8649164516496548654925491546542) = box8145_0_gram50_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0x6541652121303210218481925162615282412130321082a62184a2548192829182412140a4b882a68196b864a254405196b8a4b8b465b8649164516496548654925491546542 box8145_0_gram50_run0_eq (box8145_0_gram50_run32_eq)

def box8145_0_gram50 : Tree 12 := .close 35 0x6541652121303210218481925162615282412130321082a62184a2548192829182412140a4b882a68196b864a254405196b8a4b8b465b8649164516496548654925491546542
private theorem box8145_0_gram50_checked : box8145_0_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram50_run (by decide +kernel)

def box8145_0_gram48 : Tree 12 := .split 0 0x0 4 5 (61246738316794) box8145_0_gram49 box8145_0_gram50
private theorem box8145_0_gram48_checked : box8145_0_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram48_run box8145_0_gram48_left_eq box8145_0_gram48_right_eq box8145_0_gram49_checked box8145_0_gram50_checked

private def box8145_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram47_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_0_gram51_run0 : Option (Grid 12) := box8145_0_gram51_run0Rows.map Grid.ofRows
private theorem box8145_0_gram51_run0_eq : (box8145_0_gram47_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_0_gram51_run0 := by decide +kernel

private theorem box8145_0_gram51_run : box8145_0_gram47_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_0_gram51_run0 :=
  box8145_0_gram51_run0_eq

private def box8145_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram51_run0 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box8145_0_gram51_left : Option (Grid 12) := box8145_0_gram51_leftRows.map Grid.ofRows
private theorem box8145_0_gram51_left_eq : splitChild? row8145Orientation.signs box8145_0_gram51_run0 0 0 4 5 (61246738316794) false = box8145_0_gram51_left := by decide +kernel

private def box8145_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram51_run0 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box8145_0_gram51_right : Option (Grid 12) := box8145_0_gram51_rightRows.map Grid.ofRows
private theorem box8145_0_gram51_right_eq : splitChild? row8145Orientation.signs box8145_0_gram51_run0 0 0 4 5 (61246738316794) true = box8145_0_gram51_right := by decide +kernel

private def box8145_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram51_left.bind (run row8145Orientation.signs 5 0x42102154405251425041))).map Grid.toRows)
private def box8145_0_gram52_run0 : Option (Grid 12) := box8145_0_gram52_run0Rows.map Grid.ofRows
private theorem box8145_0_gram52_run0_eq : (box8145_0_gram51_left.bind (run row8145Orientation.signs 5 0x42102154405251425041)) = box8145_0_gram52_run0 := by decide +kernel

private theorem box8145_0_gram52_run : box8145_0_gram51_left.bind (run row8145Orientation.signs 5 0x42102154405251425041) = box8145_0_gram52_run0 :=
  box8145_0_gram52_run0_eq

def box8145_0_gram52 : Tree 12 := .close 5 0x42102154405251425041
private theorem box8145_0_gram52_checked : box8145_0_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram52_run (by decide +kernel)

private def box8145_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram51_right.bind (run row8145Orientation.signs 15 0x617371434361631074b8b864632043103210b46586542154605265424051))).map Grid.toRows)
private def box8145_0_gram53_run0 : Option (Grid 12) := box8145_0_gram53_run0Rows.map Grid.ofRows
private theorem box8145_0_gram53_run0_eq : (box8145_0_gram51_right.bind (run row8145Orientation.signs 15 0x617371434361631074b8b864632043103210b46586542154605265424051)) = box8145_0_gram53_run0 := by decide +kernel

private theorem box8145_0_gram53_run : box8145_0_gram51_right.bind (run row8145Orientation.signs 15 0x617371434361631074b8b864632043103210b46586542154605265424051) = box8145_0_gram53_run0 :=
  box8145_0_gram53_run0_eq

def box8145_0_gram53 : Tree 12 := .close 15 0x617371434361631074b8b864632043103210b46586542154605265424051
private theorem box8145_0_gram53_checked : box8145_0_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram53_run (by decide +kernel)

def box8145_0_gram51 : Tree 12 := .split 1 0x5041 4 5 (61246738316794) box8145_0_gram52 box8145_0_gram53
private theorem box8145_0_gram51_checked : box8145_0_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram47_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram51_run box8145_0_gram51_left_eq box8145_0_gram51_right_eq box8145_0_gram52_checked box8145_0_gram53_checked

def box8145_0_gram47 : Tree 12 := .split 2 0xb4655062 1 5 (125473212053848) box8145_0_gram48 box8145_0_gram51
private theorem box8145_0_gram47_checked : box8145_0_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram47_run box8145_0_gram47_left_eq box8145_0_gram47_right_eq box8145_0_gram48_checked box8145_0_gram51_checked

def box8145_0_gram31 : Tree 12 := .split 0 0x0 5 6 (108883598559678) box8145_0_gram32 box8145_0_gram47
private theorem box8145_0_gram31_checked : box8145_0_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram31_run box8145_0_gram31_left_eq box8145_0_gram31_right_eq box8145_0_gram32_checked box8145_0_gram47_checked

private def box8145_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram30_right.bind (run row8145Orientation.signs 4 0x86a4a45250424295))).map Grid.toRows)
private def box8145_0_gram54_run0 : Option (Grid 12) := box8145_0_gram54_run0Rows.map Grid.ofRows
private theorem box8145_0_gram54_run0_eq : (box8145_0_gram30_right.bind (run row8145Orientation.signs 4 0x86a4a45250424295)) = box8145_0_gram54_run0 := by decide +kernel

private theorem box8145_0_gram54_run : box8145_0_gram30_right.bind (run row8145Orientation.signs 4 0x86a4a45250424295) = box8145_0_gram54_run0 :=
  box8145_0_gram54_run0_eq

private def box8145_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram54_run0 0 0 1 5 (125473212053848) false).map Grid.toRows)
private def box8145_0_gram54_left : Option (Grid 12) := box8145_0_gram54_leftRows.map Grid.ofRows
private theorem box8145_0_gram54_left_eq : splitChild? row8145Orientation.signs box8145_0_gram54_run0 0 0 1 5 (125473212053848) false = box8145_0_gram54_left := by decide +kernel

private def box8145_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram54_run0 0 0 1 5 (125473212053848) true).map Grid.toRows)
private def box8145_0_gram54_right : Option (Grid 12) := box8145_0_gram54_rightRows.map Grid.ofRows
private theorem box8145_0_gram54_right_eq : splitChild? row8145Orientation.signs box8145_0_gram54_run0 0 0 1 5 (125473212053848) true = box8145_0_gram54_right := by decide +kernel

private def box8145_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram54_left.bind (run row8145Orientation.signs 11 0x213032102130321021848165854282a6a26582546541))).map Grid.toRows)
private def box8145_0_gram55_run0 : Option (Grid 12) := box8145_0_gram55_run0Rows.map Grid.ofRows
private theorem box8145_0_gram55_run0_eq : (box8145_0_gram54_left.bind (run row8145Orientation.signs 11 0x213032102130321021848165854282a6a26582546541)) = box8145_0_gram55_run0 := by decide +kernel

private theorem box8145_0_gram55_run : box8145_0_gram54_left.bind (run row8145Orientation.signs 11 0x213032102130321021848165854282a6a26582546541) = box8145_0_gram55_run0 :=
  box8145_0_gram55_run0_eq

private def box8145_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram55_run0 0 0 5 6 (64090866960449) false).map Grid.toRows)
private def box8145_0_gram55_left : Option (Grid 12) := box8145_0_gram55_leftRows.map Grid.ofRows
private theorem box8145_0_gram55_left_eq : splitChild? row8145Orientation.signs box8145_0_gram55_run0 0 0 5 6 (64090866960449) false = box8145_0_gram55_left := by decide +kernel

private def box8145_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram55_run0 0 0 5 6 (64090866960449) true).map Grid.toRows)
private def box8145_0_gram55_right : Option (Grid 12) := box8145_0_gram55_rightRows.map Grid.ofRows
private theorem box8145_0_gram55_right_eq : splitChild? row8145Orientation.signs box8145_0_gram55_run0 0 0 5 6 (64090866960449) true = box8145_0_gram55_right := by decide +kernel

private def box8145_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram55_left.bind (run row8145Orientation.signs 24 0xb1a8b187b8a6b186718386a2a16283428142824143212130321082a681a6a26586a42184a16465a2a452a152a2658165))).map Grid.toRows)
private def box8145_0_gram56_run0 : Option (Grid 12) := box8145_0_gram56_run0Rows.map Grid.ofRows
private theorem box8145_0_gram56_run0_eq : (box8145_0_gram55_left.bind (run row8145Orientation.signs 24 0xb1a8b187b8a6b186718386a2a16283428142824143212130321082a681a6a26586a42184a16465a2a452a152a2658165)) = box8145_0_gram56_run0 := by decide +kernel

private theorem box8145_0_gram56_run : box8145_0_gram55_left.bind (run row8145Orientation.signs 24 0xb1a8b187b8a6b186718386a2a16283428142824143212130321082a681a6a26586a42184a16465a2a452a152a2658165) = box8145_0_gram56_run0 :=
  box8145_0_gram56_run0_eq

def box8145_0_gram56 : Tree 12 := .close 24 0xb1a8b187b8a6b186718386a2a16283428142824143212130321082a681a6a26586a42184a16465a2a452a152a2658165
private theorem box8145_0_gram56_checked : box8145_0_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram55_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram56_run (by decide +kernel)

private def box8145_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram55_right.bind (run row8145Orientation.signs 5 0x51622130321021655164))).map Grid.toRows)
private def box8145_0_gram57_run0 : Option (Grid 12) := box8145_0_gram57_run0Rows.map Grid.ofRows
private theorem box8145_0_gram57_run0_eq : (box8145_0_gram55_right.bind (run row8145Orientation.signs 5 0x51622130321021655164)) = box8145_0_gram57_run0 := by decide +kernel

private theorem box8145_0_gram57_run : box8145_0_gram55_right.bind (run row8145Orientation.signs 5 0x51622130321021655164) = box8145_0_gram57_run0 :=
  box8145_0_gram57_run0_eq

def box8145_0_gram57 : Tree 12 := .close 5 0x51622130321021655164
private theorem box8145_0_gram57_checked : box8145_0_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram55_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram57_run (by decide +kernel)

def box8145_0_gram55 : Tree 12 := .split 11 0x213032102130321021848165854282a6a26582546541 5 6 (64090866960449) box8145_0_gram56 box8145_0_gram57
private theorem box8145_0_gram55_checked : box8145_0_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram55_run box8145_0_gram55_left_eq box8145_0_gram55_right_eq box8145_0_gram56_checked box8145_0_gram57_checked

private theorem box8145_0_gram58_run : box8145_0_gram54_right.bind (run row8145Orientation.signs 0 0x0) = box8145_0_gram54_right :=
  run_from_zero row8145Orientation.signs 0 box8145_0_gram54_right

private def box8145_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram54_right 0 0 5 6 (70852486719372) false).map Grid.toRows)
private def box8145_0_gram58_left : Option (Grid 12) := box8145_0_gram58_leftRows.map Grid.ofRows
private theorem box8145_0_gram58_left_eq : splitChild? row8145Orientation.signs box8145_0_gram54_right 0 0 5 6 (70852486719372) false = box8145_0_gram58_left := by decide +kernel

private def box8145_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram54_right 0 0 5 6 (70852486719372) true).map Grid.toRows)
private def box8145_0_gram58_right : Option (Grid 12) := box8145_0_gram58_rightRows.map Grid.ofRows
private theorem box8145_0_gram58_right_eq : splitChild? row8145Orientation.signs box8145_0_gram54_right 0 0 5 6 (70852486719372) true = box8145_0_gram58_right := by decide +kernel

private def box8145_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram58_left.bind (run row8145Orientation.signs 8 0xa452a05274a6a265726465a2a452a265))).map Grid.toRows)
private def box8145_0_gram59_run0 : Option (Grid 12) := box8145_0_gram59_run0Rows.map Grid.ofRows
private theorem box8145_0_gram59_run0_eq : (box8145_0_gram58_left.bind (run row8145Orientation.signs 8 0xa452a05274a6a265726465a2a452a265)) = box8145_0_gram59_run0 := by decide +kernel

private theorem box8145_0_gram59_run : box8145_0_gram58_left.bind (run row8145Orientation.signs 8 0xa452a05274a6a265726465a2a452a265) = box8145_0_gram59_run0 :=
  box8145_0_gram59_run0_eq

private def box8145_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram59_run0 0 0 4 5 (150600531006575) false).map Grid.toRows)
private def box8145_0_gram59_left : Option (Grid 12) := box8145_0_gram59_leftRows.map Grid.ofRows
private theorem box8145_0_gram59_left_eq : splitChild? row8145Orientation.signs box8145_0_gram59_run0 0 0 4 5 (150600531006575) false = box8145_0_gram59_left := by decide +kernel

private def box8145_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_0_gram59_run0 0 0 4 5 (150600531006575) true).map Grid.toRows)
private def box8145_0_gram59_right : Option (Grid 12) := box8145_0_gram59_rightRows.map Grid.ofRows
private theorem box8145_0_gram59_right_eq : splitChild? row8145Orientation.signs box8145_0_gram59_run0 0 0 4 5 (150600531006575) true = box8145_0_gram59_right := by decide +kernel

private def box8145_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram59_left.bind (run row8145Orientation.signs 24 0x10737143438283427432824143217230321070a421848192a04240212130321021848192915282a68654925482549154))).map Grid.toRows)
private def box8145_0_gram60_run0 : Option (Grid 12) := box8145_0_gram60_run0Rows.map Grid.ofRows
private theorem box8145_0_gram60_run0_eq : (box8145_0_gram59_left.bind (run row8145Orientation.signs 24 0x10737143438283427432824143217230321070a421848192a04240212130321021848192915282a68654925482549154)) = box8145_0_gram60_run0 := by decide +kernel

private theorem box8145_0_gram60_run : box8145_0_gram59_left.bind (run row8145Orientation.signs 24 0x10737143438283427432824143217230321070a421848192a04240212130321021848192915282a68654925482549154) = box8145_0_gram60_run0 :=
  box8145_0_gram60_run0_eq

def box8145_0_gram60 : Tree 12 := .close 24 0x10737143438283427432824143217230321070a421848192a04240212130321021848192915282a68654925482549154
private theorem box8145_0_gram60_checked : box8145_0_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram59_left = true :=
  Tree.checkToFrom_close_eq box8145_0_gram60_run (by decide +kernel)

private def box8145_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram59_right.bind (run row8145Orientation.signs 1 0x4295))).map Grid.toRows)
private def box8145_0_gram61_run0 : Option (Grid 12) := box8145_0_gram61_run0Rows.map Grid.ofRows
private theorem box8145_0_gram61_run0_eq : (box8145_0_gram59_right.bind (run row8145Orientation.signs 1 0x4295)) = box8145_0_gram61_run0 := by decide +kernel

private theorem box8145_0_gram61_run : box8145_0_gram59_right.bind (run row8145Orientation.signs 1 0x4295) = box8145_0_gram61_run0 :=
  box8145_0_gram61_run0_eq

def box8145_0_gram61 : Tree 12 := .close 1 0x4295
private theorem box8145_0_gram61_checked : box8145_0_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram59_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram61_run (by decide +kernel)

def box8145_0_gram59 : Tree 12 := .split 8 0xa452a05274a6a265726465a2a452a265 4 5 (150600531006575) box8145_0_gram60 box8145_0_gram61
private theorem box8145_0_gram59_checked : box8145_0_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram58_left = true :=
  Tree.checkToFrom_split_eq box8145_0_gram59_run box8145_0_gram59_left_eq box8145_0_gram59_right_eq box8145_0_gram60_checked box8145_0_gram61_checked

private def box8145_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_0_gram58_right.bind (run row8145Orientation.signs 13 0x31202184819282a6916496548654a25492548254915454b9b465))).map Grid.toRows)
private def box8145_0_gram62_run0 : Option (Grid 12) := box8145_0_gram62_run0Rows.map Grid.ofRows
private theorem box8145_0_gram62_run0_eq : (box8145_0_gram58_right.bind (run row8145Orientation.signs 13 0x31202184819282a6916496548654a25492548254915454b9b465)) = box8145_0_gram62_run0 := by decide +kernel

private theorem box8145_0_gram62_run : box8145_0_gram58_right.bind (run row8145Orientation.signs 13 0x31202184819282a6916496548654a25492548254915454b9b465) = box8145_0_gram62_run0 :=
  box8145_0_gram62_run0_eq

def box8145_0_gram62 : Tree 12 := .close 13 0x31202184819282a6916496548654a25492548254915454b9b465
private theorem box8145_0_gram62_checked : box8145_0_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box8145_0_gram62_run (by decide +kernel)

def box8145_0_gram58 : Tree 12 := .split 0 0x0 5 6 (70852486719372) box8145_0_gram59 box8145_0_gram62
private theorem box8145_0_gram58_checked : box8145_0_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram54_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram58_run box8145_0_gram58_left_eq box8145_0_gram58_right_eq box8145_0_gram59_checked box8145_0_gram62_checked

def box8145_0_gram54 : Tree 12 := .split 4 0x86a4a45250424295 1 5 (125473212053848) box8145_0_gram55 box8145_0_gram58
private theorem box8145_0_gram54_checked : box8145_0_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram54_run box8145_0_gram54_left_eq box8145_0_gram54_right_eq box8145_0_gram55_checked box8145_0_gram58_checked

def box8145_0_gram30 : Tree 12 := .split 0 0x0 4 5 (108883598559678) box8145_0_gram31 box8145_0_gram54
theorem box8145_0_gram30_checked : box8145_0_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_0_gram30_run box8145_0_gram30_left_eq box8145_0_gram30_right_eq box8145_0_gram31_checked box8145_0_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
