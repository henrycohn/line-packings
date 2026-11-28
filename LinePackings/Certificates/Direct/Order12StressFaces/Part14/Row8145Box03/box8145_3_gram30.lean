module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box03.Bounds

/-! # Gram checks for row 8145 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_3_gram30_run : box8145_3_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram0_right

private def box8145_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram0_right 0 0 4 5 (111046945961443) false).map Grid.toRows)
private def box8145_3_gram30_left : Option (Grid 12) := box8145_3_gram30_leftRows.map Grid.ofRows
private theorem box8145_3_gram30_left_eq : splitChild? row8145Orientation.signs box8145_3_gram0_right 0 0 4 5 (111046945961443) false = box8145_3_gram30_left := by decide +kernel

private def box8145_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram0_right 0 0 4 5 (111046945961443) true).map Grid.toRows)
private def box8145_3_gram30_right : Option (Grid 12) := box8145_3_gram30_rightRows.map Grid.ofRows
private theorem box8145_3_gram30_right_eq : splitChild? row8145Orientation.signs box8145_3_gram0_right 0 0 4 5 (111046945961443) true = box8145_3_gram30_right := by decide +kernel

private theorem box8145_3_gram31_run : box8145_3_gram30_left.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram30_left :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram30_left

private def box8145_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram30_left 0 0 5 6 (111046945961443) false).map Grid.toRows)
private def box8145_3_gram31_left : Option (Grid 12) := box8145_3_gram31_leftRows.map Grid.ofRows
private theorem box8145_3_gram31_left_eq : splitChild? row8145Orientation.signs box8145_3_gram30_left 0 0 5 6 (111046945961443) false = box8145_3_gram31_left := by decide +kernel

private def box8145_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram30_left 0 0 5 6 (111046945961443) true).map Grid.toRows)
private def box8145_3_gram31_right : Option (Grid 12) := box8145_3_gram31_rightRows.map Grid.ofRows
private theorem box8145_3_gram31_right_eq : splitChild? row8145Orientation.signs box8145_3_gram30_left 0 0 5 6 (111046945961443) true = box8145_3_gram31_right := by decide +kernel

private theorem box8145_3_gram32_run : box8145_3_gram31_left.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram31_left :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram31_left

private def box8145_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram31_left 0 0 1 5 (128613756509692) false).map Grid.toRows)
private def box8145_3_gram32_left : Option (Grid 12) := box8145_3_gram32_leftRows.map Grid.ofRows
private theorem box8145_3_gram32_left_eq : splitChild? row8145Orientation.signs box8145_3_gram31_left 0 0 1 5 (128613756509692) false = box8145_3_gram32_left := by decide +kernel

private def box8145_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram31_left 0 0 1 5 (128613756509692) true).map Grid.toRows)
private def box8145_3_gram32_right : Option (Grid 12) := box8145_3_gram32_rightRows.map Grid.ofRows
private theorem box8145_3_gram32_right_eq : splitChild? row8145Orientation.signs box8145_3_gram31_left 0 0 1 5 (128613756509692) true = box8145_3_gram32_right := by decide +kernel

private theorem box8145_3_gram33_run : box8145_3_gram32_left.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram32_left :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram32_left

private def box8145_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram32_left 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box8145_3_gram33_left : Option (Grid 12) := box8145_3_gram33_leftRows.map Grid.ofRows
private theorem box8145_3_gram33_left_eq : splitChild? row8145Orientation.signs box8145_3_gram32_left 0 0 4 5 (63937605559042) false = box8145_3_gram33_left := by decide +kernel

private def box8145_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram32_left 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box8145_3_gram33_right : Option (Grid 12) := box8145_3_gram33_rightRows.map Grid.ofRows
private theorem box8145_3_gram33_right_eq : splitChild? row8145Orientation.signs box8145_3_gram32_left 0 0 4 5 (63937605559042) true = box8145_3_gram33_right := by decide +kernel

private def box8145_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram33_left.bind (run row8145Orientation.signs 5 0x21303210213032102154))).map Grid.toRows)
private def box8145_3_gram34_run0 : Option (Grid 12) := box8145_3_gram34_run0Rows.map Grid.ofRows
private theorem box8145_3_gram34_run0_eq : (box8145_3_gram33_left.bind (run row8145Orientation.signs 5 0x21303210213032102154)) = box8145_3_gram34_run0 := by decide +kernel

private theorem box8145_3_gram34_run : box8145_3_gram33_left.bind (run row8145Orientation.signs 5 0x21303210213032102154) = box8145_3_gram34_run0 :=
  box8145_3_gram34_run0_eq

private def box8145_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram34_run0 0 0 5 6 (63937605559042) false).map Grid.toRows)
private def box8145_3_gram34_left : Option (Grid 12) := box8145_3_gram34_leftRows.map Grid.ofRows
private theorem box8145_3_gram34_left_eq : splitChild? row8145Orientation.signs box8145_3_gram34_run0 0 0 5 6 (63937605559042) false = box8145_3_gram34_left := by decide +kernel

private def box8145_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram34_run0 0 0 5 6 (63937605559042) true).map Grid.toRows)
private def box8145_3_gram34_right : Option (Grid 12) := box8145_3_gram34_rightRows.map Grid.ofRows
private theorem box8145_3_gram34_right_eq : splitChild? row8145Orientation.signs box8145_3_gram34_run0 0 0 5 6 (63937605559042) true = box8145_3_gram34_right := by decide +kernel

private def box8145_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram34_left.bind (run row8145Orientation.signs 32 0x4321438742a6a46521737143834274325421432172302130321082a642a6a465a265216586a472648654615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265))).map Grid.toRows)
private def box8145_3_gram35_run0 : Option (Grid 12) := box8145_3_gram35_run0Rows.map Grid.ofRows
private theorem box8145_3_gram35_run0_eq : (box8145_3_gram34_left.bind (run row8145Orientation.signs 32 0x4321438742a6a46521737143834274325421432172302130321082a642a6a465a265216586a472648654615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265)) = box8145_3_gram35_run0 := by decide +kernel

private def box8145_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram35_run0.bind (run row8145Orientation.signs 10 0x4321438742a6a465217371438342743254214321))).map Grid.toRows)
private def box8145_3_gram35_run32 : Option (Grid 12) := box8145_3_gram35_run32Rows.map Grid.ofRows
private theorem box8145_3_gram35_run32_eq : (box8145_3_gram35_run0.bind (run row8145Orientation.signs 10 0x4321438742a6a465217371438342743254214321)) = box8145_3_gram35_run32 := by decide +kernel

private theorem box8145_3_gram35_run : box8145_3_gram34_left.bind (run row8145Orientation.signs 42 0x4321438742a6a46521737143834274325421432172302130321082a642a6a465a265216586a472648654615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265) = box8145_3_gram35_run32 :=
  run_from_eq row8145Orientation.signs 32 10 0x4321438742a6a46521737143834274325421432172302130321082a642a6a465a265216586a472648654615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265 box8145_3_gram35_run0_eq (box8145_3_gram35_run32_eq)

def box8145_3_gram35 : Tree 12 := .close 42 0x4321438742a6a46521737143834274325421432172302130321082a642a6a465a265216586a472648654615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265
private theorem box8145_3_gram35_checked : box8145_3_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram35_run (by decide +kernel)

private theorem box8145_3_gram36_run : box8145_3_gram34_right.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram34_right :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram34_right

private def box8145_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram34_right 0 0 1 5 (90287821381416) false).map Grid.toRows)
private def box8145_3_gram36_left : Option (Grid 12) := box8145_3_gram36_leftRows.map Grid.ofRows
private theorem box8145_3_gram36_left_eq : splitChild? row8145Orientation.signs box8145_3_gram34_right 0 0 1 5 (90287821381416) false = box8145_3_gram36_left := by decide +kernel

private def box8145_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram34_right 0 0 1 5 (90287821381416) true).map Grid.toRows)
private def box8145_3_gram36_right : Option (Grid 12) := box8145_3_gram36_rightRows.map Grid.ofRows
private theorem box8145_3_gram36_right_eq : splitChild? row8145Orientation.signs box8145_3_gram34_right 0 0 1 5 (90287821381416) true = box8145_3_gram36_right := by decide +kernel

private def box8145_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154))).map Grid.toRows)
private def box8145_3_gram37_run0 : Option (Grid 12) := box8145_3_gram37_run0Rows.map Grid.ofRows
private theorem box8145_3_gram37_run0_eq : (box8145_3_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154)) = box8145_3_gram37_run0 := by decide +kernel

private theorem box8145_3_gram37_run : box8145_3_gram36_left.bind (run row8145Orientation.signs 5 0x21303210213032102154) = box8145_3_gram37_run0 :=
  box8145_3_gram37_run0_eq

private def box8145_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram37_run0 0 0 5 6 (87492275760242) false).map Grid.toRows)
private def box8145_3_gram37_left : Option (Grid 12) := box8145_3_gram37_leftRows.map Grid.ofRows
private theorem box8145_3_gram37_left_eq : splitChild? row8145Orientation.signs box8145_3_gram37_run0 0 0 5 6 (87492275760242) false = box8145_3_gram37_left := by decide +kernel

private def box8145_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram37_run0 0 0 5 6 (87492275760242) true).map Grid.toRows)
private def box8145_3_gram37_right : Option (Grid 12) := box8145_3_gram37_rightRows.map Grid.ofRows
private theorem box8145_3_gram37_right_eq : splitChild? row8145Orientation.signs box8145_3_gram37_run0 0 0 5 6 (87492275760242) true = box8145_3_gram37_right := by decide +kernel

private def box8145_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram37_left.bind (run row8145Orientation.signs 32 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a1526152546192514251854182412130321082a6a4652165516486549154615481926152546182412130321082a621655164865492549154615481926152546121303210216551649254915461525461425182412130321082a6216551648654615254612130321021655162a45261522130321021655162213032102165516221303210a2652165))).map Grid.toRows)
private def box8145_3_gram38_run0 : Option (Grid 12) := box8145_3_gram38_run0Rows.map Grid.ofRows
private theorem box8145_3_gram38_run0_eq : (box8145_3_gram37_left.bind (run row8145Orientation.signs 32 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a1526152546192514251854182412130321082a6a4652165516486549154615481926152546182412130321082a621655164865492549154615481926152546121303210216551649254915461525461425182412130321082a6216551648654615254612130321021655162a45261522130321021655162213032102165516221303210a2652165)) = box8145_3_gram38_run0 := by decide +kernel

private def box8145_3_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram38_run0.bind (run row8145Orientation.signs 32 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a1526152546192514251854182412130321082a6a4652165516486549154615481926152546182412130321082a62165516486549254915461548192615254612130321021655164))).map Grid.toRows)
private def box8145_3_gram38_run32 : Option (Grid 12) := box8145_3_gram38_run32Rows.map Grid.ofRows
private theorem box8145_3_gram38_run32_eq : (box8145_3_gram38_run0.bind (run row8145Orientation.signs 32 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a1526152546192514251854182412130321082a6a4652165516486549154615481926152546182412130321082a62165516486549254915461548192615254612130321021655164)) = box8145_3_gram38_run32 := by decide +kernel

private def box8145_3_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram38_run32.bind (run row8145Orientation.signs 21 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a152615254619251))).map Grid.toRows)
private def box8145_3_gram38_run64 : Option (Grid 12) := box8145_3_gram38_run64Rows.map Grid.ofRows
private theorem box8145_3_gram38_run64_eq : (box8145_3_gram38_run32.bind (run row8145Orientation.signs 21 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a152615254619251)) = box8145_3_gram38_run64 := by decide +kernel

private theorem box8145_3_gram38_run : box8145_3_gram37_left.bind (run row8145Orientation.signs 85 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a1526152546192514251854182412130321082a6a4652165516486549154615481926152546182412130321082a621655164865492549154615481926152546121303210216551649254915461525461425182412130321082a6216551648654615254612130321021655162a45261522130321021655162213032102165516221303210a2652165) = box8145_3_gram38_run64 :=
  run_from_eq row8145Orientation.signs 32 53 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a1526152546192514251854182412130321082a6a4652165516486549154615481926152546182412130321082a621655164865492549154615481926152546121303210216551649254915461525461425182412130321082a6216551648654615254612130321021655162a45261522130321021655162213032102165516221303210a2652165 box8145_3_gram38_run0_eq (run_from_eq row8145Orientation.signs 32 21 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a1526152546192514251854182412130321082a6a4652165516486549154615481926152546182412130321082a62165516486549254915461548192615254612130321021655164 box8145_3_gram38_run32_eq (box8145_3_gram38_run64_eq))

def box8145_3_gram38 : Tree 12 := .close 85 0x82a686a586545461854182412130321042a681a621a6a465a1845164865461548192a1526152546192514251854182412130321082a6a4652165516486549154615481926152546182412130321082a621655164865492549154615481926152546121303210216551649254915461525461425182412130321082a6216551648654615254612130321021655162a45261522130321021655162213032102165516221303210a2652165
private theorem box8145_3_gram38_checked : box8145_3_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram38_run (by decide +kernel)

private def box8145_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram37_right.bind (run row8145Orientation.signs 6 0x652121303210216551626152))).map Grid.toRows)
private def box8145_3_gram39_run0 : Option (Grid 12) := box8145_3_gram39_run0Rows.map Grid.ofRows
private theorem box8145_3_gram39_run0_eq : (box8145_3_gram37_right.bind (run row8145Orientation.signs 6 0x652121303210216551626152)) = box8145_3_gram39_run0 := by decide +kernel

private theorem box8145_3_gram39_run : box8145_3_gram37_right.bind (run row8145Orientation.signs 6 0x652121303210216551626152) = box8145_3_gram39_run0 :=
  box8145_3_gram39_run0_eq

def box8145_3_gram39 : Tree 12 := .close 6 0x652121303210216551626152
private theorem box8145_3_gram39_checked : box8145_3_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram39_run (by decide +kernel)

def box8145_3_gram37 : Tree 12 := .split 5 0x21303210213032102154 5 6 (87492275760242) box8145_3_gram38 box8145_3_gram39
private theorem box8145_3_gram37_checked : box8145_3_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram37_run box8145_3_gram37_left_eq box8145_3_gram37_right_eq box8145_3_gram38_checked box8145_3_gram39_checked

private def box8145_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram36_right.bind (run row8145Orientation.signs 6 0x516461525142213032102154))).map Grid.toRows)
private def box8145_3_gram40_run0 : Option (Grid 12) := box8145_3_gram40_run0Rows.map Grid.ofRows
private theorem box8145_3_gram40_run0_eq : (box8145_3_gram36_right.bind (run row8145Orientation.signs 6 0x516461525142213032102154)) = box8145_3_gram40_run0 := by decide +kernel

private theorem box8145_3_gram40_run : box8145_3_gram36_right.bind (run row8145Orientation.signs 6 0x516461525142213032102154) = box8145_3_gram40_run0 :=
  box8145_3_gram40_run0_eq

def box8145_3_gram40 : Tree 12 := .close 6 0x516461525142213032102154
private theorem box8145_3_gram40_checked : box8145_3_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram40_run (by decide +kernel)

def box8145_3_gram36 : Tree 12 := .split 0 0x0 1 5 (90287821381416) box8145_3_gram37 box8145_3_gram40
private theorem box8145_3_gram36_checked : box8145_3_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram36_run box8145_3_gram36_left_eq box8145_3_gram36_right_eq box8145_3_gram37_checked box8145_3_gram40_checked

def box8145_3_gram34 : Tree 12 := .split 5 0x21303210213032102154 5 6 (63937605559042) box8145_3_gram35 box8145_3_gram36
private theorem box8145_3_gram34_checked : box8145_3_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram34_run box8145_3_gram34_left_eq box8145_3_gram34_right_eq box8145_3_gram35_checked box8145_3_gram36_checked

private def box8145_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452))).map Grid.toRows)
private def box8145_3_gram41_run0 : Option (Grid 12) := box8145_3_gram41_run0Rows.map Grid.ofRows
private theorem box8145_3_gram41_run0_eq : (box8145_3_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452)) = box8145_3_gram41_run0 := by decide +kernel

private theorem box8145_3_gram41_run : box8145_3_gram33_right.bind (run row8145Orientation.signs 3 0x92549154a452) = box8145_3_gram41_run0 :=
  box8145_3_gram41_run0_eq

private def box8145_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram41_run0 0 0 5 6 (63937605559042) false).map Grid.toRows)
private def box8145_3_gram41_left : Option (Grid 12) := box8145_3_gram41_leftRows.map Grid.ofRows
private theorem box8145_3_gram41_left_eq : splitChild? row8145Orientation.signs box8145_3_gram41_run0 0 0 5 6 (63937605559042) false = box8145_3_gram41_left := by decide +kernel

private def box8145_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram41_run0 0 0 5 6 (63937605559042) true).map Grid.toRows)
private def box8145_3_gram41_right : Option (Grid 12) := box8145_3_gram41_rightRows.map Grid.ofRows
private theorem box8145_3_gram41_right_eq : splitChild? row8145Orientation.signs box8145_3_gram41_run0 0 0 5 6 (63937605559042) true = box8145_3_gram41_right := by decide +kernel

private def box8145_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram41_left.bind (run row8145Orientation.signs 32 0x418551848564815486a285a2516282412130321082a681a6a2654265216565a25162864282412130321082a681a6a2654265a1652165865465a28192a162516221303210a265216565a2a15282a6a265865465a2a265))).map Grid.toRows)
private def box8145_3_gram42_run0 : Option (Grid 12) := box8145_3_gram42_run0Rows.map Grid.ofRows
private theorem box8145_3_gram42_run0_eq : (box8145_3_gram41_left.bind (run row8145Orientation.signs 32 0x418551848564815486a285a2516282412130321082a681a6a2654265216565a25162864282412130321082a681a6a2654265a1652165865465a28192a162516221303210a265216565a2a15282a6a265865465a2a265)) = box8145_3_gram42_run0 := by decide +kernel

private def box8145_3_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram42_run0.bind (run row8145Orientation.signs 11 0x418551848564815486a285a2516282412130321082a6))).map Grid.toRows)
private def box8145_3_gram42_run32 : Option (Grid 12) := box8145_3_gram42_run32Rows.map Grid.ofRows
private theorem box8145_3_gram42_run32_eq : (box8145_3_gram42_run0.bind (run row8145Orientation.signs 11 0x418551848564815486a285a2516282412130321082a6)) = box8145_3_gram42_run32 := by decide +kernel

private theorem box8145_3_gram42_run : box8145_3_gram41_left.bind (run row8145Orientation.signs 43 0x418551848564815486a285a2516282412130321082a681a6a2654265216565a25162864282412130321082a681a6a2654265a1652165865465a28192a162516221303210a265216565a2a15282a6a265865465a2a265) = box8145_3_gram42_run32 :=
  run_from_eq row8145Orientation.signs 32 11 0x418551848564815486a285a2516282412130321082a681a6a2654265216565a25162864282412130321082a681a6a2654265a1652165865465a28192a162516221303210a265216565a2a15282a6a265865465a2a265 box8145_3_gram42_run0_eq (box8145_3_gram42_run32_eq)

def box8145_3_gram42 : Tree 12 := .close 43 0x418551848564815486a285a2516282412130321082a681a6a2654265216565a25162864282412130321082a681a6a2654265a1652165865465a28192a162516221303210a265216565a2a15282a6a265865465a2a265
private theorem box8145_3_gram42_checked : box8145_3_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram42_run (by decide +kernel)

private def box8145_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram41_right.bind (run row8145Orientation.signs 3 0x82a6a2658654))).map Grid.toRows)
private def box8145_3_gram43_run0 : Option (Grid 12) := box8145_3_gram43_run0Rows.map Grid.ofRows
private theorem box8145_3_gram43_run0_eq : (box8145_3_gram41_right.bind (run row8145Orientation.signs 3 0x82a6a2658654)) = box8145_3_gram43_run0 := by decide +kernel

private theorem box8145_3_gram43_run : box8145_3_gram41_right.bind (run row8145Orientation.signs 3 0x82a6a2658654) = box8145_3_gram43_run0 :=
  box8145_3_gram43_run0_eq

private def box8145_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram43_run0 0 0 1 5 (90287821381416) false).map Grid.toRows)
private def box8145_3_gram43_left : Option (Grid 12) := box8145_3_gram43_leftRows.map Grid.ofRows
private theorem box8145_3_gram43_left_eq : splitChild? row8145Orientation.signs box8145_3_gram43_run0 0 0 1 5 (90287821381416) false = box8145_3_gram43_left := by decide +kernel

private def box8145_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram43_run0 0 0 1 5 (90287821381416) true).map Grid.toRows)
private def box8145_3_gram43_right : Option (Grid 12) := box8145_3_gram43_rightRows.map Grid.ofRows
private theorem box8145_3_gram43_right_eq : splitChild? row8145Orientation.signs box8145_3_gram43_run0 0 0 1 5 (90287821381416) true = box8145_3_gram43_right := by decide +kernel

private def box8145_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram43_left.bind (run row8145Orientation.signs 32 0xa184a461a1848192a1626152a461925121303210a184a162a46121303210a184a46121303210a162a15261529142213032102184819292518241213043103210819291422130321021659154))).map Grid.toRows)
private def box8145_3_gram44_run0 : Option (Grid 12) := box8145_3_gram44_run0Rows.map Grid.ofRows
private theorem box8145_3_gram44_run0_eq : (box8145_3_gram43_left.bind (run row8145Orientation.signs 32 0xa184a461a1848192a1626152a461925121303210a184a162a46121303210a184a46121303210a162a15261529142213032102184819292518241213043103210819291422130321021659154)) = box8145_3_gram44_run0 := by decide +kernel

private def box8145_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram44_run0.bind (run row8145Orientation.signs 6 0xa184a461a1848192a1626152))).map Grid.toRows)
private def box8145_3_gram44_run32 : Option (Grid 12) := box8145_3_gram44_run32Rows.map Grid.ofRows
private theorem box8145_3_gram44_run32_eq : (box8145_3_gram44_run0.bind (run row8145Orientation.signs 6 0xa184a461a1848192a1626152)) = box8145_3_gram44_run32 := by decide +kernel

private theorem box8145_3_gram44_run : box8145_3_gram43_left.bind (run row8145Orientation.signs 38 0xa184a461a1848192a1626152a461925121303210a184a162a46121303210a184a46121303210a162a15261529142213032102184819292518241213043103210819291422130321021659154) = box8145_3_gram44_run32 :=
  run_from_eq row8145Orientation.signs 32 6 0xa184a461a1848192a1626152a461925121303210a184a162a46121303210a184a46121303210a162a15261529142213032102184819292518241213043103210819291422130321021659154 box8145_3_gram44_run0_eq (box8145_3_gram44_run32_eq)

private def box8145_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram44_run32 0 0 4 5 (87492275760242) false).map Grid.toRows)
private def box8145_3_gram44_left : Option (Grid 12) := box8145_3_gram44_leftRows.map Grid.ofRows
private theorem box8145_3_gram44_left_eq : splitChild? row8145Orientation.signs box8145_3_gram44_run32 0 0 4 5 (87492275760242) false = box8145_3_gram44_left := by decide +kernel

private def box8145_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram44_run32 0 0 4 5 (87492275760242) true).map Grid.toRows)
private def box8145_3_gram44_right : Option (Grid 12) := box8145_3_gram44_rightRows.map Grid.ofRows
private theorem box8145_3_gram44_right_eq : splitChild? row8145Orientation.signs box8145_3_gram44_run32 0 0 4 5 (87492275760242) true = box8145_3_gram44_right := by decide +kernel

private def box8145_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram44_left.bind (run row8145Orientation.signs 29 0x832121303210219882a686a58164865491545162615283428541824165212130321086a521848542814285418241432182a681a6865492548541))).map Grid.toRows)
private def box8145_3_gram45_run0 : Option (Grid 12) := box8145_3_gram45_run0Rows.map Grid.ofRows
private theorem box8145_3_gram45_run0_eq : (box8145_3_gram44_left.bind (run row8145Orientation.signs 29 0x832121303210219882a686a58164865491545162615283428541824165212130321086a521848542814285418241432182a681a6865492548541)) = box8145_3_gram45_run0 := by decide +kernel

private theorem box8145_3_gram45_run : box8145_3_gram44_left.bind (run row8145Orientation.signs 29 0x832121303210219882a686a58164865491545162615283428541824165212130321086a521848542814285418241432182a681a6865492548541) = box8145_3_gram45_run0 :=
  box8145_3_gram45_run0_eq

def box8145_3_gram45 : Tree 12 := .close 29 0x832121303210219882a686a58164865491545162615283428541824165212130321086a521848542814285418241432182a681a6865492548541
private theorem box8145_3_gram45_checked : box8145_3_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram45_run (by decide +kernel)

private def box8145_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram44_right.bind (run row8145Orientation.signs 32 0x7031713071a970a9a9b8a7b897b8a798a19881a6a184b864916491549054a982a1625162a06250628652615285428291a461a26192519051605140516521502121303210219882a681a6b465a184916496548654925491546154a45260525042a4618541))).map Grid.toRows)
private def box8145_3_gram46_run0 : Option (Grid 12) := box8145_3_gram46_run0Rows.map Grid.ofRows
private theorem box8145_3_gram46_run0_eq : (box8145_3_gram44_right.bind (run row8145Orientation.signs 32 0x7031713071a970a9a9b8a7b897b8a798a19881a6a184b864916491549054a982a1625162a06250628652615285428291a461a26192519051605140516521502121303210219882a681a6b465a184916496548654925491546154a45260525042a4618541)) = box8145_3_gram46_run0 := by decide +kernel

private def box8145_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram46_run0.bind (run row8145Orientation.signs 18 0x7031713071a970a9a9b8a7b897b8a798a19881a6a184b864916491549054a982a1625162))).map Grid.toRows)
private def box8145_3_gram46_run32 : Option (Grid 12) := box8145_3_gram46_run32Rows.map Grid.ofRows
private theorem box8145_3_gram46_run32_eq : (box8145_3_gram46_run0.bind (run row8145Orientation.signs 18 0x7031713071a970a9a9b8a7b897b8a798a19881a6a184b864916491549054a982a1625162)) = box8145_3_gram46_run32 := by decide +kernel

private theorem box8145_3_gram46_run : box8145_3_gram44_right.bind (run row8145Orientation.signs 50 0x7031713071a970a9a9b8a7b897b8a798a19881a6a184b864916491549054a982a1625162a06250628652615285428291a461a26192519051605140516521502121303210219882a681a6b465a184916496548654925491546154a45260525042a4618541) = box8145_3_gram46_run32 :=
  run_from_eq row8145Orientation.signs 32 18 0x7031713071a970a9a9b8a7b897b8a798a19881a6a184b864916491549054a982a1625162a06250628652615285428291a461a26192519051605140516521502121303210219882a681a6b465a184916496548654925491546154a45260525042a4618541 box8145_3_gram46_run0_eq (box8145_3_gram46_run32_eq)

def box8145_3_gram46 : Tree 12 := .close 50 0x7031713071a970a9a9b8a7b897b8a798a19881a6a184b864916491549054a982a1625162a06250628652615285428291a461a26192519051605140516521502121303210219882a681a6b465a184916496548654925491546154a45260525042a4618541
private theorem box8145_3_gram46_checked : box8145_3_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram46_run (by decide +kernel)

def box8145_3_gram44 : Tree 12 := .split 38 0xa184a461a1848192a1626152a461925121303210a184a162a46121303210a184a46121303210a162a15261529142213032102184819292518241213043103210819291422130321021659154 4 5 (87492275760242) box8145_3_gram45 box8145_3_gram46
private theorem box8145_3_gram44_checked : box8145_3_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram44_run box8145_3_gram44_left_eq box8145_3_gram44_right_eq box8145_3_gram45_checked box8145_3_gram46_checked

private def box8145_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram43_right.bind (run row8145Orientation.signs 10 0x5162213032102165516261522130321021652154))).map Grid.toRows)
private def box8145_3_gram47_run0 : Option (Grid 12) := box8145_3_gram47_run0Rows.map Grid.ofRows
private theorem box8145_3_gram47_run0_eq : (box8145_3_gram43_right.bind (run row8145Orientation.signs 10 0x5162213032102165516261522130321021652154)) = box8145_3_gram47_run0 := by decide +kernel

private theorem box8145_3_gram47_run : box8145_3_gram43_right.bind (run row8145Orientation.signs 10 0x5162213032102165516261522130321021652154) = box8145_3_gram47_run0 :=
  box8145_3_gram47_run0_eq

def box8145_3_gram47 : Tree 12 := .close 10 0x5162213032102165516261522130321021652154
private theorem box8145_3_gram47_checked : box8145_3_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram47_run (by decide +kernel)

def box8145_3_gram43 : Tree 12 := .split 3 0x82a6a2658654 1 5 (90287821381416) box8145_3_gram44 box8145_3_gram47
private theorem box8145_3_gram43_checked : box8145_3_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram43_run box8145_3_gram43_left_eq box8145_3_gram43_right_eq box8145_3_gram44_checked box8145_3_gram47_checked

def box8145_3_gram41 : Tree 12 := .split 3 0x92549154a452 5 6 (63937605559042) box8145_3_gram42 box8145_3_gram43
private theorem box8145_3_gram41_checked : box8145_3_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram41_run box8145_3_gram41_left_eq box8145_3_gram41_right_eq box8145_3_gram42_checked box8145_3_gram43_checked

def box8145_3_gram33 : Tree 12 := .split 0 0x0 4 5 (63937605559042) box8145_3_gram34 box8145_3_gram41
private theorem box8145_3_gram33_checked : box8145_3_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram33_run box8145_3_gram33_left_eq box8145_3_gram33_right_eq box8145_3_gram34_checked box8145_3_gram41_checked

private def box8145_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram32_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_3_gram48_run0 : Option (Grid 12) := box8145_3_gram48_run0Rows.map Grid.ofRows
private theorem box8145_3_gram48_run0_eq : (box8145_3_gram32_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_3_gram48_run0 := by decide +kernel

private theorem box8145_3_gram48_run : box8145_3_gram32_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_3_gram48_run0 :=
  box8145_3_gram48_run0_eq

private def box8145_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram48_run0 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box8145_3_gram48_left : Option (Grid 12) := box8145_3_gram48_leftRows.map Grid.ofRows
private theorem box8145_3_gram48_left_eq : splitChild? row8145Orientation.signs box8145_3_gram48_run0 0 0 4 5 (63937605559042) false = box8145_3_gram48_left := by decide +kernel

private def box8145_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram48_run0 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box8145_3_gram48_right : Option (Grid 12) := box8145_3_gram48_rightRows.map Grid.ofRows
private theorem box8145_3_gram48_right_eq : splitChild? row8145Orientation.signs box8145_3_gram48_run0 0 0 4 5 (63937605559042) true = box8145_3_gram48_right := by decide +kernel

private def box8145_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram48_left.bind (run row8145Orientation.signs 7 0x5042405150415410405251425041))).map Grid.toRows)
private def box8145_3_gram49_run0 : Option (Grid 12) := box8145_3_gram49_run0Rows.map Grid.ofRows
private theorem box8145_3_gram49_run0_eq : (box8145_3_gram48_left.bind (run row8145Orientation.signs 7 0x5042405150415410405251425041)) = box8145_3_gram49_run0 := by decide +kernel

private theorem box8145_3_gram49_run : box8145_3_gram48_left.bind (run row8145Orientation.signs 7 0x5042405150415410405251425041) = box8145_3_gram49_run0 :=
  box8145_3_gram49_run0_eq

def box8145_3_gram49 : Tree 12 := .close 7 0x5042405150415410405251425041
private theorem box8145_3_gram49_checked : box8145_3_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram49_run (by decide +kernel)

private theorem box8145_3_gram50_run : box8145_3_gram48_right.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram48_right :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram48_right

private def box8145_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram48_right 0 0 5 6 (63937605559042) false).map Grid.toRows)
private def box8145_3_gram50_left : Option (Grid 12) := box8145_3_gram50_leftRows.map Grid.ofRows
private theorem box8145_3_gram50_left_eq : splitChild? row8145Orientation.signs box8145_3_gram48_right 0 0 5 6 (63937605559042) false = box8145_3_gram50_left := by decide +kernel

private def box8145_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram48_right 0 0 5 6 (63937605559042) true).map Grid.toRows)
private def box8145_3_gram50_right : Option (Grid 12) := box8145_3_gram50_rightRows.map Grid.ofRows
private theorem box8145_3_gram50_right_eq : splitChild? row8145Orientation.signs box8145_3_gram48_right 0 0 5 6 (63937605559042) true = box8145_3_gram50_right := by decide +kernel

private def box8145_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram50_left.bind (run row8145Orientation.signs 26 0x615251422130321021a6a165a1525142213032104265215465a2514221303210a2654265215465a2a265426565a2a26565a2a265))).map Grid.toRows)
private def box8145_3_gram51_run0 : Option (Grid 12) := box8145_3_gram51_run0Rows.map Grid.ofRows
private theorem box8145_3_gram51_run0_eq : (box8145_3_gram50_left.bind (run row8145Orientation.signs 26 0x615251422130321021a6a165a1525142213032104265215465a2514221303210a2654265215465a2a265426565a2a26565a2a265)) = box8145_3_gram51_run0 := by decide +kernel

private theorem box8145_3_gram51_run : box8145_3_gram50_left.bind (run row8145Orientation.signs 26 0x615251422130321021a6a165a1525142213032104265215465a2514221303210a2654265215465a2a265426565a2a26565a2a265) = box8145_3_gram51_run0 :=
  box8145_3_gram51_run0_eq

def box8145_3_gram51 : Tree 12 := .close 26 0x615251422130321021a6a165a1525142213032104265215465a2514221303210a2654265215465a2a265426565a2a26565a2a265
private theorem box8145_3_gram51_checked : box8145_3_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram50_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram51_run (by decide +kernel)

private def box8145_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram50_right.bind (run row8145Orientation.signs 1 0x6052))).map Grid.toRows)
private def box8145_3_gram52_run0 : Option (Grid 12) := box8145_3_gram52_run0Rows.map Grid.ofRows
private theorem box8145_3_gram52_run0_eq : (box8145_3_gram50_right.bind (run row8145Orientation.signs 1 0x6052)) = box8145_3_gram52_run0 := by decide +kernel

private theorem box8145_3_gram52_run : box8145_3_gram50_right.bind (run row8145Orientation.signs 1 0x6052) = box8145_3_gram52_run0 :=
  box8145_3_gram52_run0_eq

private def box8145_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram52_run0 0 0 1 5 (166939691637968) false).map Grid.toRows)
private def box8145_3_gram52_left : Option (Grid 12) := box8145_3_gram52_leftRows.map Grid.ofRows
private theorem box8145_3_gram52_left_eq : splitChild? row8145Orientation.signs box8145_3_gram52_run0 0 0 1 5 (166939691637968) false = box8145_3_gram52_left := by decide +kernel

private def box8145_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram52_run0 0 0 1 5 (166939691637968) true).map Grid.toRows)
private def box8145_3_gram52_right : Option (Grid 12) := box8145_3_gram52_rightRows.map Grid.ofRows
private theorem box8145_3_gram52_right_eq : splitChild? row8145Orientation.signs box8145_3_gram52_run0 0 0 1 5 (166939691637968) true = box8145_3_gram52_right := by decide +kernel

private def box8145_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram52_left.bind (run row8145Orientation.signs 14 0x50426152213032104051213032105042405121303210215450424051))).map Grid.toRows)
private def box8145_3_gram53_run0 : Option (Grid 12) := box8145_3_gram53_run0Rows.map Grid.ofRows
private theorem box8145_3_gram53_run0_eq : (box8145_3_gram52_left.bind (run row8145Orientation.signs 14 0x50426152213032104051213032105042405121303210215450424051)) = box8145_3_gram53_run0 := by decide +kernel

private theorem box8145_3_gram53_run : box8145_3_gram52_left.bind (run row8145Orientation.signs 14 0x50426152213032104051213032105042405121303210215450424051) = box8145_3_gram53_run0 :=
  box8145_3_gram53_run0_eq

private def box8145_3_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram53_run0 0 0 4 5 (87492275760242) false).map Grid.toRows)
private def box8145_3_gram53_left : Option (Grid 12) := box8145_3_gram53_leftRows.map Grid.ofRows
private theorem box8145_3_gram53_left_eq : splitChild? row8145Orientation.signs box8145_3_gram53_run0 0 0 4 5 (87492275760242) false = box8145_3_gram53_left := by decide +kernel

private def box8145_3_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram53_run0 0 0 4 5 (87492275760242) true).map Grid.toRows)
private def box8145_3_gram53_right : Option (Grid 12) := box8145_3_gram53_rightRows.map Grid.ofRows
private theorem box8145_3_gram53_right_eq : splitChild? row8145Orientation.signs box8145_3_gram53_run0 0 0 4 5 (87492275760242) true = box8145_3_gram53_right := by decide +kernel

private def box8145_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram53_left.bind (run row8145Orientation.signs 14 0x60515041652160212130321021546152605240525142504240515041))).map Grid.toRows)
private def box8145_3_gram54_run0 : Option (Grid 12) := box8145_3_gram54_run0Rows.map Grid.ofRows
private theorem box8145_3_gram54_run0_eq : (box8145_3_gram53_left.bind (run row8145Orientation.signs 14 0x60515041652160212130321021546152605240525142504240515041)) = box8145_3_gram54_run0 := by decide +kernel

private theorem box8145_3_gram54_run : box8145_3_gram53_left.bind (run row8145Orientation.signs 14 0x60515041652160212130321021546152605240525142504240515041) = box8145_3_gram54_run0 :=
  box8145_3_gram54_run0_eq

def box8145_3_gram54 : Tree 12 := .close 14 0x60515041652160212130321021546152605240525142504240515041
private theorem box8145_3_gram54_checked : box8145_3_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram53_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram54_run (by decide +kernel)

private def box8145_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram53_right.bind (run row8145Orientation.signs 17 0x63212130631032102165516263526152634165214321213063205310321021652154))).map Grid.toRows)
private def box8145_3_gram55_run0 : Option (Grid 12) := box8145_3_gram55_run0Rows.map Grid.ofRows
private theorem box8145_3_gram55_run0_eq : (box8145_3_gram53_right.bind (run row8145Orientation.signs 17 0x63212130631032102165516263526152634165214321213063205310321021652154)) = box8145_3_gram55_run0 := by decide +kernel

private theorem box8145_3_gram55_run : box8145_3_gram53_right.bind (run row8145Orientation.signs 17 0x63212130631032102165516263526152634165214321213063205310321021652154) = box8145_3_gram55_run0 :=
  box8145_3_gram55_run0_eq

def box8145_3_gram55 : Tree 12 := .close 17 0x63212130631032102165516263526152634165214321213063205310321021652154
private theorem box8145_3_gram55_checked : box8145_3_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram53_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram55_run (by decide +kernel)

def box8145_3_gram53 : Tree 12 := .split 14 0x50426152213032104051213032105042405121303210215450424051 4 5 (87492275760242) box8145_3_gram54 box8145_3_gram55
private theorem box8145_3_gram53_checked : box8145_3_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram52_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram53_run box8145_3_gram53_left_eq box8145_3_gram53_right_eq box8145_3_gram54_checked box8145_3_gram55_checked

private def box8145_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram52_right.bind (run row8145Orientation.signs 16 0x6132326163414321213063103210215461525142213063203210215460525041))).map Grid.toRows)
private def box8145_3_gram56_run0 : Option (Grid 12) := box8145_3_gram56_run0Rows.map Grid.ofRows
private theorem box8145_3_gram56_run0_eq : (box8145_3_gram52_right.bind (run row8145Orientation.signs 16 0x6132326163414321213063103210215461525142213063203210215460525041)) = box8145_3_gram56_run0 := by decide +kernel

private theorem box8145_3_gram56_run : box8145_3_gram52_right.bind (run row8145Orientation.signs 16 0x6132326163414321213063103210215461525142213063203210215460525041) = box8145_3_gram56_run0 :=
  box8145_3_gram56_run0_eq

def box8145_3_gram56 : Tree 12 := .close 16 0x6132326163414321213063103210215461525142213063203210215460525041
private theorem box8145_3_gram56_checked : box8145_3_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram56_run (by decide +kernel)

def box8145_3_gram52 : Tree 12 := .split 1 0x6052 1 5 (166939691637968) box8145_3_gram53 box8145_3_gram56
private theorem box8145_3_gram52_checked : box8145_3_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram50_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram52_run box8145_3_gram52_left_eq box8145_3_gram52_right_eq box8145_3_gram53_checked box8145_3_gram56_checked

def box8145_3_gram50 : Tree 12 := .split 0 0x0 5 6 (63937605559042) box8145_3_gram51 box8145_3_gram52
private theorem box8145_3_gram50_checked : box8145_3_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram50_run box8145_3_gram50_left_eq box8145_3_gram50_right_eq box8145_3_gram51_checked box8145_3_gram52_checked

def box8145_3_gram48 : Tree 12 := .split 1 0x5041 4 5 (63937605559042) box8145_3_gram49 box8145_3_gram50
private theorem box8145_3_gram48_checked : box8145_3_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram48_run box8145_3_gram48_left_eq box8145_3_gram48_right_eq box8145_3_gram49_checked box8145_3_gram50_checked

def box8145_3_gram32 : Tree 12 := .split 0 0x0 1 5 (128613756509692) box8145_3_gram33 box8145_3_gram48
private theorem box8145_3_gram32_checked : box8145_3_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram32_run box8145_3_gram32_left_eq box8145_3_gram32_right_eq box8145_3_gram33_checked box8145_3_gram48_checked

private def box8145_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062))).map Grid.toRows)
private def box8145_3_gram57_run0 : Option (Grid 12) := box8145_3_gram57_run0Rows.map Grid.ofRows
private theorem box8145_3_gram57_run0_eq : (box8145_3_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062)) = box8145_3_gram57_run0 := by decide +kernel

private theorem box8145_3_gram57_run : box8145_3_gram31_right.bind (run row8145Orientation.signs 2 0xb4655062) = box8145_3_gram57_run0 :=
  box8145_3_gram57_run0_eq

private def box8145_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram57_run0 0 0 1 5 (128613756509692) false).map Grid.toRows)
private def box8145_3_gram57_left : Option (Grid 12) := box8145_3_gram57_leftRows.map Grid.ofRows
private theorem box8145_3_gram57_left_eq : splitChild? row8145Orientation.signs box8145_3_gram57_run0 0 0 1 5 (128613756509692) false = box8145_3_gram57_left := by decide +kernel

private def box8145_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram57_run0 0 0 1 5 (128613756509692) true).map Grid.toRows)
private def box8145_3_gram57_right : Option (Grid 12) := box8145_3_gram57_rightRows.map Grid.ofRows
private theorem box8145_3_gram57_right_eq : splitChild? row8145Orientation.signs box8145_3_gram57_run0 0 0 1 5 (128613756509692) true = box8145_3_gram57_right := by decide +kernel

private theorem box8145_3_gram58_run : box8145_3_gram57_left.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram57_left :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram57_left

private def box8145_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram57_left 0 0 5 6 (158156286363844) false).map Grid.toRows)
private def box8145_3_gram58_left : Option (Grid 12) := box8145_3_gram58_leftRows.map Grid.ofRows
private theorem box8145_3_gram58_left_eq : splitChild? row8145Orientation.signs box8145_3_gram57_left 0 0 5 6 (158156286363844) false = box8145_3_gram58_left := by decide +kernel

private def box8145_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram57_left 0 0 5 6 (158156286363844) true).map Grid.toRows)
private def box8145_3_gram58_right : Option (Grid 12) := box8145_3_gram58_rightRows.map Grid.ofRows
private theorem box8145_3_gram58_right_eq : splitChild? row8145Orientation.signs box8145_3_gram57_left 0 0 5 6 (158156286363844) true = box8145_3_gram58_right := by decide +kernel

private def box8145_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram58_left.bind (run row8145Orientation.signs 4 0x21303210a2652165))).map Grid.toRows)
private def box8145_3_gram59_run0 : Option (Grid 12) := box8145_3_gram59_run0Rows.map Grid.ofRows
private theorem box8145_3_gram59_run0_eq : (box8145_3_gram58_left.bind (run row8145Orientation.signs 4 0x21303210a2652165)) = box8145_3_gram59_run0 := by decide +kernel

private theorem box8145_3_gram59_run : box8145_3_gram58_left.bind (run row8145Orientation.signs 4 0x21303210a2652165) = box8145_3_gram59_run0 :=
  box8145_3_gram59_run0_eq

private def box8145_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram59_run0 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box8145_3_gram59_left : Option (Grid 12) := box8145_3_gram59_leftRows.map Grid.ofRows
private theorem box8145_3_gram59_left_eq : splitChild? row8145Orientation.signs box8145_3_gram59_run0 0 0 4 5 (63937605559042) false = box8145_3_gram59_left := by decide +kernel

private def box8145_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram59_run0 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box8145_3_gram59_right : Option (Grid 12) := box8145_3_gram59_rightRows.map Grid.ofRows
private theorem box8145_3_gram59_right_eq : splitChild? row8145Orientation.signs box8145_3_gram59_run0 0 0 4 5 (63937605559042) true = box8145_3_gram59_right := by decide +kernel

private def box8145_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram59_left.bind (run row8145Orientation.signs 10 0x6521213032102154516221303210213032102154))).map Grid.toRows)
private def box8145_3_gram60_run0 : Option (Grid 12) := box8145_3_gram60_run0Rows.map Grid.ofRows
private theorem box8145_3_gram60_run0_eq : (box8145_3_gram59_left.bind (run row8145Orientation.signs 10 0x6521213032102154516221303210213032102154)) = box8145_3_gram60_run0 := by decide +kernel

private theorem box8145_3_gram60_run : box8145_3_gram59_left.bind (run row8145Orientation.signs 10 0x6521213032102154516221303210213032102154) = box8145_3_gram60_run0 :=
  box8145_3_gram60_run0_eq

def box8145_3_gram60 : Tree 12 := .close 10 0x6521213032102154516221303210213032102154
private theorem box8145_3_gram60_checked : box8145_3_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram60_run (by decide +kernel)

private def box8145_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram59_right.bind (run row8145Orientation.signs 23 0x21a6a165a284a184618481648192615282412130321086b9a4b882a68196b465216551649654865492549154a452))).map Grid.toRows)
private def box8145_3_gram61_run0 : Option (Grid 12) := box8145_3_gram61_run0Rows.map Grid.ofRows
private theorem box8145_3_gram61_run0_eq : (box8145_3_gram59_right.bind (run row8145Orientation.signs 23 0x21a6a165a284a184618481648192615282412130321086b9a4b882a68196b465216551649654865492549154a452)) = box8145_3_gram61_run0 := by decide +kernel

private theorem box8145_3_gram61_run : box8145_3_gram59_right.bind (run row8145Orientation.signs 23 0x21a6a165a284a184618481648192615282412130321086b9a4b882a68196b465216551649654865492549154a452) = box8145_3_gram61_run0 :=
  box8145_3_gram61_run0_eq

def box8145_3_gram61 : Tree 12 := .close 23 0x21a6a165a284a184618481648192615282412130321086b9a4b882a68196b465216551649654865492549154a452
private theorem box8145_3_gram61_checked : box8145_3_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram61_run (by decide +kernel)

def box8145_3_gram59 : Tree 12 := .split 4 0x21303210a2652165 4 5 (63937605559042) box8145_3_gram60 box8145_3_gram61
private theorem box8145_3_gram59_checked : box8145_3_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram59_run box8145_3_gram59_left_eq box8145_3_gram59_right_eq box8145_3_gram60_checked box8145_3_gram61_checked

private def box8145_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram58_right.bind (run row8145Orientation.signs 1 0xb465))).map Grid.toRows)
private def box8145_3_gram62_run0 : Option (Grid 12) := box8145_3_gram62_run0Rows.map Grid.ofRows
private theorem box8145_3_gram62_run0_eq : (box8145_3_gram58_right.bind (run row8145Orientation.signs 1 0xb465)) = box8145_3_gram62_run0 := by decide +kernel

private theorem box8145_3_gram62_run : box8145_3_gram58_right.bind (run row8145Orientation.signs 1 0xb465) = box8145_3_gram62_run0 :=
  box8145_3_gram62_run0_eq

def box8145_3_gram62 : Tree 12 := .close 1 0xb465
private theorem box8145_3_gram62_checked : box8145_3_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram62_run (by decide +kernel)

def box8145_3_gram58 : Tree 12 := .split 0 0x0 5 6 (158156286363844) box8145_3_gram59 box8145_3_gram62
private theorem box8145_3_gram58_checked : box8145_3_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram58_run box8145_3_gram58_left_eq box8145_3_gram58_right_eq box8145_3_gram59_checked box8145_3_gram62_checked

private theorem box8145_3_gram63_run : box8145_3_gram57_right.bind (run row8145Orientation.signs 0 0x0) = box8145_3_gram57_right :=
  run_from_zero row8145Orientation.signs 0 box8145_3_gram57_right

private def box8145_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram57_right 0 0 5 6 (158156286363844) false).map Grid.toRows)
private def box8145_3_gram63_left : Option (Grid 12) := box8145_3_gram63_leftRows.map Grid.ofRows
private theorem box8145_3_gram63_left_eq : splitChild? row8145Orientation.signs box8145_3_gram57_right 0 0 5 6 (158156286363844) false = box8145_3_gram63_left := by decide +kernel

private def box8145_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram57_right 0 0 5 6 (158156286363844) true).map Grid.toRows)
private def box8145_3_gram63_right : Option (Grid 12) := box8145_3_gram63_rightRows.map Grid.ofRows
private theorem box8145_3_gram63_right_eq : splitChild? row8145Orientation.signs box8145_3_gram57_right 0 0 5 6 (158156286363844) true = box8145_3_gram63_right := by decide +kernel

private def box8145_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram63_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_3_gram64_run0 : Option (Grid 12) := box8145_3_gram64_run0Rows.map Grid.ofRows
private theorem box8145_3_gram64_run0_eq : (box8145_3_gram63_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_3_gram64_run0 := by decide +kernel

private theorem box8145_3_gram64_run : box8145_3_gram63_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_3_gram64_run0 :=
  box8145_3_gram64_run0_eq

private def box8145_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram64_run0 0 0 4 5 (63937605559042) false).map Grid.toRows)
private def box8145_3_gram64_left : Option (Grid 12) := box8145_3_gram64_leftRows.map Grid.ofRows
private theorem box8145_3_gram64_left_eq : splitChild? row8145Orientation.signs box8145_3_gram64_run0 0 0 4 5 (63937605559042) false = box8145_3_gram64_left := by decide +kernel

private def box8145_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_3_gram64_run0 0 0 4 5 (63937605559042) true).map Grid.toRows)
private def box8145_3_gram64_right : Option (Grid 12) := box8145_3_gram64_rightRows.map Grid.ofRows
private theorem box8145_3_gram64_right_eq : splitChild? row8145Orientation.signs box8145_3_gram64_run0 0 0 4 5 (63937605559042) true = box8145_3_gram64_right := by decide +kernel

private def box8145_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram64_left.bind (run row8145Orientation.signs 4 0x5410405251425041))).map Grid.toRows)
private def box8145_3_gram65_run0 : Option (Grid 12) := box8145_3_gram65_run0Rows.map Grid.ofRows
private theorem box8145_3_gram65_run0_eq : (box8145_3_gram64_left.bind (run row8145Orientation.signs 4 0x5410405251425041)) = box8145_3_gram65_run0 := by decide +kernel

private theorem box8145_3_gram65_run : box8145_3_gram64_left.bind (run row8145Orientation.signs 4 0x5410405251425041) = box8145_3_gram65_run0 :=
  box8145_3_gram65_run0_eq

def box8145_3_gram65 : Tree 12 := .close 4 0x5410405251425041
private theorem box8145_3_gram65_checked : box8145_3_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram64_left = true :=
  Tree.checkToFrom_close_eq box8145_3_gram65_run (by decide +kernel)

private def box8145_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram64_right.bind (run row8145Orientation.signs 32 0x834243618241432121306310431032102184819260528241504121306320321054a682a642a6a254925491542154819260525041a4b854a682a6b864a25486b9a4b8b465b864965486549254))).map Grid.toRows)
private def box8145_3_gram66_run0 : Option (Grid 12) := box8145_3_gram66_run0Rows.map Grid.ofRows
private theorem box8145_3_gram66_run0_eq : (box8145_3_gram64_right.bind (run row8145Orientation.signs 32 0x834243618241432121306310431032102184819260528241504121306320321054a682a642a6a254925491542154819260525041a4b854a682a6b864a25486b9a4b8b465b864965486549254)) = box8145_3_gram66_run0 := by decide +kernel

private def box8145_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram66_run0.bind (run row8145Orientation.signs 6 0x834243618241432121306310))).map Grid.toRows)
private def box8145_3_gram66_run32 : Option (Grid 12) := box8145_3_gram66_run32Rows.map Grid.ofRows
private theorem box8145_3_gram66_run32_eq : (box8145_3_gram66_run0.bind (run row8145Orientation.signs 6 0x834243618241432121306310)) = box8145_3_gram66_run32 := by decide +kernel

private theorem box8145_3_gram66_run : box8145_3_gram64_right.bind (run row8145Orientation.signs 38 0x834243618241432121306310431032102184819260528241504121306320321054a682a642a6a254925491542154819260525041a4b854a682a6b864a25486b9a4b8b465b864965486549254) = box8145_3_gram66_run32 :=
  run_from_eq row8145Orientation.signs 32 6 0x834243618241432121306310431032102184819260528241504121306320321054a682a642a6a254925491542154819260525041a4b854a682a6b864a25486b9a4b8b465b864965486549254 box8145_3_gram66_run0_eq (box8145_3_gram66_run32_eq)

def box8145_3_gram66 : Tree 12 := .close 38 0x834243618241432121306310431032102184819260528241504121306320321054a682a642a6a254925491542154819260525041a4b854a682a6b864a25486b9a4b8b465b864965486549254
private theorem box8145_3_gram66_checked : box8145_3_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram64_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram66_run (by decide +kernel)

def box8145_3_gram64 : Tree 12 := .split 1 0xa265 4 5 (63937605559042) box8145_3_gram65 box8145_3_gram66
private theorem box8145_3_gram64_checked : box8145_3_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram63_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram64_run box8145_3_gram64_left_eq box8145_3_gram64_right_eq box8145_3_gram65_checked box8145_3_gram66_checked

private def box8145_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram63_right.bind (run row8145Orientation.signs 1 0xb465))).map Grid.toRows)
private def box8145_3_gram67_run0 : Option (Grid 12) := box8145_3_gram67_run0Rows.map Grid.ofRows
private theorem box8145_3_gram67_run0_eq : (box8145_3_gram63_right.bind (run row8145Orientation.signs 1 0xb465)) = box8145_3_gram67_run0 := by decide +kernel

private theorem box8145_3_gram67_run : box8145_3_gram63_right.bind (run row8145Orientation.signs 1 0xb465) = box8145_3_gram67_run0 :=
  box8145_3_gram67_run0_eq

def box8145_3_gram67 : Tree 12 := .close 1 0xb465
private theorem box8145_3_gram67_checked : box8145_3_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram67_run (by decide +kernel)

def box8145_3_gram63 : Tree 12 := .split 0 0x0 5 6 (158156286363844) box8145_3_gram64 box8145_3_gram67
private theorem box8145_3_gram63_checked : box8145_3_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram63_run box8145_3_gram63_left_eq box8145_3_gram63_right_eq box8145_3_gram64_checked box8145_3_gram67_checked

def box8145_3_gram57 : Tree 12 := .split 2 0xb4655062 1 5 (128613756509692) box8145_3_gram58 box8145_3_gram63
private theorem box8145_3_gram57_checked : box8145_3_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram31_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram57_run box8145_3_gram57_left_eq box8145_3_gram57_right_eq box8145_3_gram58_checked box8145_3_gram63_checked

def box8145_3_gram31 : Tree 12 := .split 0 0x0 5 6 (111046945961443) box8145_3_gram32 box8145_3_gram57
private theorem box8145_3_gram31_checked : box8145_3_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box8145_3_gram31_run box8145_3_gram31_left_eq box8145_3_gram31_right_eq box8145_3_gram32_checked box8145_3_gram57_checked

private def box8145_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram30_right.bind (run row8145Orientation.signs 32 0x71637143438276427432713282417241632143212130321082a62184718381928642834291426341824143212130321021848192914221303210928521848192854282a6928586a48254915454929142a4b6928572649254825454828542b4a874a882a6a26586a48254a45265424295))).map Grid.toRows)
private def box8145_3_gram68_run0 : Option (Grid 12) := box8145_3_gram68_run0Rows.map Grid.ofRows
private theorem box8145_3_gram68_run0_eq : (box8145_3_gram30_right.bind (run row8145Orientation.signs 32 0x71637143438276427432713282417241632143212130321082a62184718381928642834291426341824143212130321021848192914221303210928521848192854282a6928586a48254915454929142a4b6928572649254825454828542b4a874a882a6a26586a48254a45265424295)) = box8145_3_gram68_run0 := by decide +kernel

private def box8145_3_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_3_gram68_run0.bind (run row8145Orientation.signs 24 0x71637143438276427432713282417241632143212130321082a621847183819286428342914263418241432121303210))).map Grid.toRows)
private def box8145_3_gram68_run32 : Option (Grid 12) := box8145_3_gram68_run32Rows.map Grid.ofRows
private theorem box8145_3_gram68_run32_eq : (box8145_3_gram68_run0.bind (run row8145Orientation.signs 24 0x71637143438276427432713282417241632143212130321082a621847183819286428342914263418241432121303210)) = box8145_3_gram68_run32 := by decide +kernel

private theorem box8145_3_gram68_run : box8145_3_gram30_right.bind (run row8145Orientation.signs 56 0x71637143438276427432713282417241632143212130321082a62184718381928642834291426341824143212130321021848192914221303210928521848192854282a6928586a48254915454929142a4b6928572649254825454828542b4a874a882a6a26586a48254a45265424295) = box8145_3_gram68_run32 :=
  run_from_eq row8145Orientation.signs 32 24 0x71637143438276427432713282417241632143212130321082a62184718381928642834291426341824143212130321021848192914221303210928521848192854282a6928586a48254915454929142a4b6928572649254825454828542b4a874a882a6a26586a48254a45265424295 box8145_3_gram68_run0_eq (box8145_3_gram68_run32_eq)

def box8145_3_gram68 : Tree 12 := .close 56 0x71637143438276427432713282417241632143212130321082a62184718381928642834291426341824143212130321021848192914221303210928521848192854282a6928586a48254915454929142a4b6928572649254825454828542b4a874a882a6a26586a48254a45265424295
private theorem box8145_3_gram68_checked : box8145_3_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box8145_3_gram68_run (by decide +kernel)

def box8145_3_gram30 : Tree 12 := .split 0 0x0 4 5 (111046945961443) box8145_3_gram31 box8145_3_gram68
theorem box8145_3_gram30_checked : box8145_3_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_3_gram30_run box8145_3_gram30_left_eq box8145_3_gram30_right_eq box8145_3_gram31_checked box8145_3_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
