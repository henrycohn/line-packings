module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (200665709920282, 201095574986278)))).map Grid.toRows)
private def box34500_15_start : Option (Grid 11) := box34500_15_startRows.map Grid.ofRows
private theorem box34500_15_start_eq : (some (angleStart row34500Pattern row34500Cuts (200665709920282, 201095574986278))) = box34500_15_start := by decide +kernel

private def box34500_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_start.bind (run row34500Orientation.signs 7 0x3210a16554935093915390435261))).map Grid.toRows)
private def box34500_15_gram0_run0 : Option (Grid 11) := box34500_15_gram0_run0Rows.map Grid.ofRows
private theorem box34500_15_gram0_run0_eq : (box34500_15_start.bind (run row34500Orientation.signs 7 0x3210a16554935093915390435261)) = box34500_15_gram0_run0 := by decide +kernel

private theorem box34500_15_gram0_run : box34500_15_start.bind (run row34500Orientation.signs 7 0x3210a16554935093915390435261) = box34500_15_gram0_run0 :=
  box34500_15_gram0_run0_eq

private def box34500_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram0_run0 0 0 0 7 (102866451440838) false).map Grid.toRows)
private def box34500_15_gram0_left : Option (Grid 11) := box34500_15_gram0_leftRows.map Grid.ofRows
private theorem box34500_15_gram0_left_eq : splitChild? row34500Orientation.signs box34500_15_gram0_run0 0 0 0 7 (102866451440838) false = box34500_15_gram0_left := by decide +kernel

private def box34500_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram0_run0 0 0 0 7 (102866451440838) true).map Grid.toRows)
private def box34500_15_gram0_right : Option (Grid 11) := box34500_15_gram0_rightRows.map Grid.ofRows
private theorem box34500_15_gram0_right_eq : splitChild? row34500Orientation.signs box34500_15_gram0_run0 0 0 0 7 (102866451440838) true = box34500_15_gram0_right := by decide +kernel

private def box34500_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_15_gram1_run0 : Option (Grid 11) := box34500_15_gram1_run0Rows.map Grid.ofRows
private theorem box34500_15_gram1_run0_eq : (box34500_15_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_15_gram1_run0 := by decide +kernel

private theorem box34500_15_gram1_run : box34500_15_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_15_gram1_run0 :=
  box34500_15_gram1_run0_eq

private def box34500_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram1_run0 0 0 4 7 (-102866451440838) false).map Grid.toRows)
private def box34500_15_gram1_left : Option (Grid 11) := box34500_15_gram1_leftRows.map Grid.ofRows
private theorem box34500_15_gram1_left_eq : splitChild? row34500Orientation.signs box34500_15_gram1_run0 0 0 4 7 (-102866451440838) false = box34500_15_gram1_left := by decide +kernel

private def box34500_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram1_run0 0 0 4 7 (-102866451440838) true).map Grid.toRows)
private def box34500_15_gram1_right : Option (Grid 11) := box34500_15_gram1_rightRows.map Grid.ofRows
private theorem box34500_15_gram1_right_eq : splitChild? row34500Orientation.signs box34500_15_gram1_run0 0 0 4 7 (-102866451440838) true = box34500_15_gram1_right := by decide +kernel

private def box34500_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340))).map Grid.toRows)
private def box34500_15_gram2_run0 : Option (Grid 11) := box34500_15_gram2_run0Rows.map Grid.ofRows
private theorem box34500_15_gram2_run0_eq : (box34500_15_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340)) = box34500_15_gram2_run0 := by decide +kernel

private theorem box34500_15_gram2_run : box34500_15_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340) = box34500_15_gram2_run0 :=
  box34500_15_gram2_run0_eq

private def box34500_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram2_run0 0 0 0 7 (53751889668118) false).map Grid.toRows)
private def box34500_15_gram2_left : Option (Grid 11) := box34500_15_gram2_leftRows.map Grid.ofRows
private theorem box34500_15_gram2_left_eq : splitChild? row34500Orientation.signs box34500_15_gram2_run0 0 0 0 7 (53751889668118) false = box34500_15_gram2_left := by decide +kernel

private def box34500_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram2_run0 0 0 0 7 (53751889668118) true).map Grid.toRows)
private def box34500_15_gram2_right : Option (Grid 11) := box34500_15_gram2_rightRows.map Grid.ofRows
private theorem box34500_15_gram2_right_eq : splitChild? row34500Orientation.signs box34500_15_gram2_run0 0 0 0 7 (53751889668118) true = box34500_15_gram2_right := by decide +kernel

private def box34500_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram2_left.bind (run row34500Orientation.signs 7 0x7593754173417531714074307310))).map Grid.toRows)
private def box34500_15_gram3_run0 : Option (Grid 11) := box34500_15_gram3_run0Rows.map Grid.ofRows
private theorem box34500_15_gram3_run0_eq : (box34500_15_gram2_left.bind (run row34500Orientation.signs 7 0x7593754173417531714074307310)) = box34500_15_gram3_run0 := by decide +kernel

private theorem box34500_15_gram3_run : box34500_15_gram2_left.bind (run row34500Orientation.signs 7 0x7593754173417531714074307310) = box34500_15_gram3_run0 :=
  box34500_15_gram3_run0_eq

def box34500_15_gram3 : Tree 11 := .close 7 0x7593754173417531714074307310
private theorem box34500_15_gram3_checked : box34500_15_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram3_run (by decide +kernel)

private def box34500_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram2_right.bind (run row34500Orientation.signs 8 0x709490747430731071a570947593a78173407130))).map Grid.toRows)
private def box34500_15_gram4_run0 : Option (Grid 11) := box34500_15_gram4_run0Rows.map Grid.ofRows
private theorem box34500_15_gram4_run0_eq : (box34500_15_gram2_right.bind (run row34500Orientation.signs 8 0x709490747430731071a570947593a78173407130)) = box34500_15_gram4_run0 := by decide +kernel

private def box34500_15_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram4_run0.bind (run row34500Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box34500_15_gram4_run8 : Option (Grid 11) := box34500_15_gram4_run8Rows.map Grid.ofRows
private theorem box34500_15_gram4_run8_eq : (box34500_15_gram4_run0.bind (run row34500Orientation.signs 2 0x70949074)) = box34500_15_gram4_run8 := by decide +kernel

private theorem box34500_15_gram4_run : box34500_15_gram2_right.bind (run row34500Orientation.signs 10 0x709490747430731071a570947593a78173407130) = box34500_15_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x709490747430731071a570947593a78173407130 box34500_15_gram4_run0_eq (box34500_15_gram4_run8_eq)

def box34500_15_gram4 : Tree 11 := .close 10 0x709490747430731071a570947593a78173407130
private theorem box34500_15_gram4_checked : box34500_15_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram4_run (by decide +kernel)

def box34500_15_gram2 : Tree 11 := .split 3 0x713071947340 0 7 (53751889668118) box34500_15_gram3 box34500_15_gram4
private theorem box34500_15_gram2_checked : box34500_15_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram2_run box34500_15_gram2_left_eq box34500_15_gram2_right_eq box34500_15_gram3_checked box34500_15_gram4_checked

private theorem box34500_15_gram5_run : box34500_15_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram1_right

private def box34500_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram1_right 0 0 0 7 (53751889668118) false).map Grid.toRows)
private def box34500_15_gram5_left : Option (Grid 11) := box34500_15_gram5_leftRows.map Grid.ofRows
private theorem box34500_15_gram5_left_eq : splitChild? row34500Orientation.signs box34500_15_gram1_right 0 0 0 7 (53751889668118) false = box34500_15_gram5_left := by decide +kernel

private def box34500_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram1_right 0 0 0 7 (53751889668118) true).map Grid.toRows)
private def box34500_15_gram5_right : Option (Grid 11) := box34500_15_gram5_rightRows.map Grid.ofRows
private theorem box34500_15_gram5_right_eq : splitChild? row34500Orientation.signs box34500_15_gram1_right 0 0 0 7 (53751889668118) true = box34500_15_gram5_right := by decide +kernel

private def box34500_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram5_left.bind (run row34500Orientation.signs 8 0x407575937320321074902130907232707340))).map Grid.toRows)
private def box34500_15_gram6_run0 : Option (Grid 11) := box34500_15_gram6_run0Rows.map Grid.ofRows
private theorem box34500_15_gram6_run0_eq : (box34500_15_gram5_left.bind (run row34500Orientation.signs 8 0x407575937320321074902130907232707340)) = box34500_15_gram6_run0 := by decide +kernel

private def box34500_15_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram6_run0.bind (run row34500Orientation.signs 1 0x4075))).map Grid.toRows)
private def box34500_15_gram6_run8 : Option (Grid 11) := box34500_15_gram6_run8Rows.map Grid.ofRows
private theorem box34500_15_gram6_run8_eq : (box34500_15_gram6_run0.bind (run row34500Orientation.signs 1 0x4075)) = box34500_15_gram6_run8 := by decide +kernel

private theorem box34500_15_gram6_run : box34500_15_gram5_left.bind (run row34500Orientation.signs 9 0x407575937320321074902130907232707340) = box34500_15_gram6_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x407575937320321074902130907232707340 box34500_15_gram6_run0_eq (box34500_15_gram6_run8_eq)

def box34500_15_gram6 : Tree 11 := .close 9 0x407575937320321074902130907232707340
private theorem box34500_15_gram6_checked : box34500_15_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram6_run (by decide +kernel)

private def box34500_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram5_right.bind (run row34500Orientation.signs 8 0x21303210213032102130327073407130))).map Grid.toRows)
private def box34500_15_gram7_run0 : Option (Grid 11) := box34500_15_gram7_run0Rows.map Grid.ofRows
private theorem box34500_15_gram7_run0_eq : (box34500_15_gram5_right.bind (run row34500Orientation.signs 8 0x21303210213032102130327073407130)) = box34500_15_gram7_run0 := by decide +kernel

private theorem box34500_15_gram7_run : box34500_15_gram5_right.bind (run row34500Orientation.signs 8 0x21303210213032102130327073407130) = box34500_15_gram7_run0 :=
  box34500_15_gram7_run0_eq

private def box34500_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram7_run0 0 0 4 7 (-53751889668118) false).map Grid.toRows)
private def box34500_15_gram7_left : Option (Grid 11) := box34500_15_gram7_leftRows.map Grid.ofRows
private theorem box34500_15_gram7_left_eq : splitChild? row34500Orientation.signs box34500_15_gram7_run0 0 0 4 7 (-53751889668118) false = box34500_15_gram7_left := by decide +kernel

private def box34500_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram7_run0 0 0 4 7 (-53751889668118) true).map Grid.toRows)
private def box34500_15_gram7_right : Option (Grid 11) := box34500_15_gram7_rightRows.map Grid.ofRows
private theorem box34500_15_gram7_right_eq : splitChild? row34500Orientation.signs box34500_15_gram7_run0 0 0 4 7 (-53751889668118) true = box34500_15_gram7_right := by decide +kernel

private def box34500_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram7_left.bind (run row34500Orientation.signs 7 0x9072923132709140731071949074))).map Grid.toRows)
private def box34500_15_gram8_run0 : Option (Grid 11) := box34500_15_gram8_run0Rows.map Grid.ofRows
private theorem box34500_15_gram8_run0_eq : (box34500_15_gram7_left.bind (run row34500Orientation.signs 7 0x9072923132709140731071949074)) = box34500_15_gram8_run0 := by decide +kernel

private theorem box34500_15_gram8_run : box34500_15_gram7_left.bind (run row34500Orientation.signs 7 0x9072923132709140731071949074) = box34500_15_gram8_run0 :=
  box34500_15_gram8_run0_eq

def box34500_15_gram8 : Tree 11 := .close 7 0x9072923132709140731071949074
private theorem box34500_15_gram8_checked : box34500_15_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram8_run (by decide +kernel)

private def box34500_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram7_right.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a06190417490987091409230913021303210607490729841762184702130927480734270327073407140))).map Grid.toRows)
private def box34500_15_gram9_run0 : Option (Grid 11) := box34500_15_gram9_run0Rows.map Grid.ofRows
private theorem box34500_15_gram9_run0_eq : (box34500_15_gram7_right.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a06190417490987091409230913021303210607490729841762184702130927480734270327073407140)) = box34500_15_gram9_run0 := by decide +kernel

private def box34500_15_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run0.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a061904174909870914092309130213032106074907298417621))).map Grid.toRows)
private def box34500_15_gram9_run8 : Option (Grid 11) := box34500_15_gram9_run8Rows.map Grid.ofRows
private theorem box34500_15_gram9_run8_eq : (box34500_15_gram9_run0.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a061904174909870914092309130213032106074907298417621)) = box34500_15_gram9_run8 := by decide +kernel

private def box34500_15_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run8.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a0619041749098709140))).map Grid.toRows)
private def box34500_15_gram9_run16 : Option (Grid 11) := box34500_15_gram9_run16Rows.map Grid.ofRows
private theorem box34500_15_gram9_run16_eq : (box34500_15_gram9_run8.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a0619041749098709140)) = box34500_15_gram9_run16 := by decide +kernel

private def box34500_15_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run16.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140))).map Grid.toRows)
private def box34500_15_gram9_run24 : Option (Grid 11) := box34500_15_gram9_run24Rows.map Grid.ofRows
private theorem box34500_15_gram9_run24_eq : (box34500_15_gram9_run16.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140)) = box34500_15_gram9_run24 := by decide +kernel

private def box34500_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run24.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a9858593809375415041))).map Grid.toRows)
private def box34500_15_gram9_run32 : Option (Grid 11) := box34500_15_gram9_run32Rows.map Grid.ofRows
private theorem box34500_15_gram9_run32_eq : (box34500_15_gram9_run24.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a9858593809375415041)) = box34500_15_gram9_run32 := by decide +kernel

private def box34500_15_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run32.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210))).map Grid.toRows)
private def box34500_15_gram9_run40 : Option (Grid 11) := box34500_15_gram9_run40Rows.map Grid.ofRows
private theorem box34500_15_gram9_run40_eq : (box34500_15_gram9_run32.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210)) = box34500_15_gram9_run40 := by decide +kernel

private def box34500_15_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run40.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a390))).map Grid.toRows)
private def box34500_15_gram9_run48 : Option (Grid 11) := box34500_15_gram9_run48Rows.map Grid.ofRows
private theorem box34500_15_gram9_run48_eq : (box34500_15_gram9_run40.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a390)) = box34500_15_gram9_run48 := by decide +kernel

private def box34500_15_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run48.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a985))).map Grid.toRows)
private def box34500_15_gram9_run56 : Option (Grid 11) := box34500_15_gram9_run56Rows.map Grid.ofRows
private theorem box34500_15_gram9_run56_eq : (box34500_15_gram9_run48.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a985)) = box34500_15_gram9_run56 := by decide +kernel

private def box34500_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run56.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a95376216321602121809870))).map Grid.toRows)
private def box34500_15_gram9_run64 : Option (Grid 11) := box34500_15_gram9_run64Rows.map Grid.ofRows
private theorem box34500_15_gram9_run64_eq : (box34500_15_gram9_run56.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a95376216321602121809870)) = box34500_15_gram9_run64 := by decide +kernel

private def box34500_15_gram9_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run64.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a365938293))).map Grid.toRows)
private def box34500_15_gram9_run72 : Option (Grid 11) := box34500_15_gram9_run72Rows.map Grid.ofRows
private theorem box34500_15_gram9_run72_eq : (box34500_15_gram9_run64.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a365938293)) = box34500_15_gram9_run72 := by decide +kernel

private def box34500_15_gram9_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run72.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398))).map Grid.toRows)
private def box34500_15_gram9_run80 : Option (Grid 11) := box34500_15_gram9_run80Rows.map Grid.ofRows
private theorem box34500_15_gram9_run80_eq : (box34500_15_gram9_run72.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398)) = box34500_15_gram9_run80 := by decide +kernel

private def box34500_15_gram9_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram9_run80.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a2615261))).map Grid.toRows)
private def box34500_15_gram9_run88 : Option (Grid 11) := box34500_15_gram9_run88Rows.map Grid.ofRows
private theorem box34500_15_gram9_run88_eq : (box34500_15_gram9_run80.bind (run row34500Orientation.signs 8 0xa963a953965353a2a3525361a2615261)) = box34500_15_gram9_run88 := by decide +kernel

private theorem box34500_15_gram9_run : box34500_15_gram7_right.bind (run row34500Orientation.signs 96 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a06190417490987091409230913021303210607490729841762184702130927480734270327073407140) = box34500_15_gram9_run88 :=
  run_from_eq row34500Orientation.signs 8 88 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a06190417490987091409230913021303210607490729841762184702130927480734270327073407140 box34500_15_gram9_run0_eq (run_from_eq row34500Orientation.signs 8 80 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a061904174909870914092309130213032106074907298417621 box34500_15_gram9_run8_eq (run_from_eq row34500Orientation.signs 8 72 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a0619041749098709140 box34500_15_gram9_run16_eq (run_from_eq row34500Orientation.signs 8 64 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140 box34500_15_gram9_run24_eq (run_from_eq row34500Orientation.signs 8 56 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a9858593809375415041 box34500_15_gram9_run32_eq (run_from_eq row34500Orientation.signs 8 48 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210 box34500_15_gram9_run40_eq (run_from_eq row34500Orientation.signs 8 40 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a390 box34500_15_gram9_run48_eq (run_from_eq row34500Orientation.signs 8 32 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a985 box34500_15_gram9_run56_eq (run_from_eq row34500Orientation.signs 8 24 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a95376216321602121809870 box34500_15_gram9_run64_eq (run_from_eq row34500Orientation.signs 8 16 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a365938293 box34500_15_gram9_run72_eq (run_from_eq row34500Orientation.signs 8 8 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398 box34500_15_gram9_run80_eq (box34500_15_gram9_run88_eq)))))))))))

def box34500_15_gram9 : Tree 11 := .close 96 0xa963a953965353a2a3525361a261526165212180964063406140a2103210a398a0985297a1959674607465a36593829352938093a953762163216021218098709670634061203210a39832987195a9856074859382938093827176216021a39092809870754071408230213054103210a09850977195a985859380937541504174909870327075409340734091407140809390725491a06190417490987091409230913021303210607490729841762184702130927480734270327073407140
private theorem box34500_15_gram9_checked : box34500_15_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram9_run (by decide +kernel)

def box34500_15_gram7 : Tree 11 := .split 8 0x21303210213032102130327073407130 4 7 (-53751889668118) box34500_15_gram8 box34500_15_gram9
private theorem box34500_15_gram7_checked : box34500_15_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram7_run box34500_15_gram7_left_eq box34500_15_gram7_right_eq box34500_15_gram8_checked box34500_15_gram9_checked

def box34500_15_gram5 : Tree 11 := .split 0 0x0 0 7 (53751889668118) box34500_15_gram6 box34500_15_gram7
private theorem box34500_15_gram5_checked : box34500_15_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram5_run box34500_15_gram5_left_eq box34500_15_gram5_right_eq box34500_15_gram6_checked box34500_15_gram7_checked

def box34500_15_gram1 : Tree 11 := .split 1 0x9072 4 7 (-102866451440838) box34500_15_gram2 box34500_15_gram5
private theorem box34500_15_gram1_checked : box34500_15_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram1_run box34500_15_gram1_left_eq box34500_15_gram1_right_eq box34500_15_gram2_checked box34500_15_gram5_checked

private theorem box34500_15_gram10_run : box34500_15_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram0_right

private def box34500_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram0_right 0 0 4 7 (-102866451440838) false).map Grid.toRows)
private def box34500_15_gram10_left : Option (Grid 11) := box34500_15_gram10_leftRows.map Grid.ofRows
private theorem box34500_15_gram10_left_eq : splitChild? row34500Orientation.signs box34500_15_gram0_right 0 0 4 7 (-102866451440838) false = box34500_15_gram10_left := by decide +kernel

private def box34500_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram0_right 0 0 4 7 (-102866451440838) true).map Grid.toRows)
private def box34500_15_gram10_right : Option (Grid 11) := box34500_15_gram10_rightRows.map Grid.ofRows
private theorem box34500_15_gram10_right_eq : splitChild? row34500Orientation.signs box34500_15_gram0_right 0 0 4 7 (-102866451440838) true = box34500_15_gram10_right := by decide +kernel

private theorem box34500_15_gram11_run : box34500_15_gram10_left.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram10_left :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram10_left

private def box34500_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram10_left 0 0 0 7 (151981013213558) false).map Grid.toRows)
private def box34500_15_gram11_left : Option (Grid 11) := box34500_15_gram11_leftRows.map Grid.ofRows
private theorem box34500_15_gram11_left_eq : splitChild? row34500Orientation.signs box34500_15_gram10_left 0 0 0 7 (151981013213558) false = box34500_15_gram11_left := by decide +kernel

private def box34500_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram10_left 0 0 0 7 (151981013213558) true).map Grid.toRows)
private def box34500_15_gram11_right : Option (Grid 11) := box34500_15_gram11_rightRows.map Grid.ofRows
private theorem box34500_15_gram11_right_eq : splitChild? row34500Orientation.signs box34500_15_gram10_left 0 0 0 7 (151981013213558) true = box34500_15_gram11_right := by decide +kernel

private theorem box34500_15_gram12_run : box34500_15_gram11_left.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram11_left :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram11_left

private def box34500_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram11_left 0 0 4 7 (-151981013213558) false).map Grid.toRows)
private def box34500_15_gram12_left : Option (Grid 11) := box34500_15_gram12_leftRows.map Grid.ofRows
private theorem box34500_15_gram12_left_eq : splitChild? row34500Orientation.signs box34500_15_gram11_left 0 0 4 7 (-151981013213558) false = box34500_15_gram12_left := by decide +kernel

private def box34500_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram11_left 0 0 4 7 (-151981013213558) true).map Grid.toRows)
private def box34500_15_gram12_right : Option (Grid 11) := box34500_15_gram12_rightRows.map Grid.ofRows
private theorem box34500_15_gram12_right_eq : splitChild? row34500Orientation.signs box34500_15_gram11_left 0 0 4 7 (-151981013213558) true = box34500_15_gram12_right := by decide +kernel

private def box34500_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram12_left.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a19598757194915492739253857154105273507380436072854171302130549771a5a97584757694759332707340))).map Grid.toRows)
private def box34500_15_gram13_run0 : Option (Grid 11) := box34500_15_gram13_run0Rows.map Grid.ofRows
private theorem box34500_15_gram13_run0_eq : (box34500_15_gram12_left.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a19598757194915492739253857154105273507380436072854171302130549771a5a97584757694759332707340)) = box34500_15_gram13_run0 := by decide +kernel

private def box34500_15_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram13_run0.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a19598757194915492739253857154105273507380436072854171302130))).map Grid.toRows)
private def box34500_15_gram13_run8 : Option (Grid 11) := box34500_15_gram13_run8Rows.map Grid.ofRows
private theorem box34500_15_gram13_run8_eq : (box34500_15_gram13_run0.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a19598757194915492739253857154105273507380436072854171302130)) = box34500_15_gram13_run8 := by decide +kernel

private def box34500_15_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram13_run8.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a195987571949154927392538571))).map Grid.toRows)
private def box34500_15_gram13_run16 : Option (Grid 11) := box34500_15_gram13_run16Rows.map Grid.ofRows
private theorem box34500_15_gram13_run16_eq : (box34500_15_gram13_run8.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a195987571949154927392538571)) = box34500_15_gram13_run16 := by decide +kernel

private def box34500_15_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram13_run16.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a78184719640))).map Grid.toRows)
private def box34500_15_gram13_run24 : Option (Grid 11) := box34500_15_gram13_run24Rows.map Grid.ofRows
private theorem box34500_15_gram13_run24_eq : (box34500_15_gram13_run16.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a78184719640)) = box34500_15_gram13_run24 := by decide +kernel

private def box34500_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram13_run24.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a1757194))).map Grid.toRows)
private def box34500_15_gram13_run32 : Option (Grid 11) := box34500_15_gram13_run32Rows.map Grid.ofRows
private theorem box34500_15_gram13_run32_eq : (box34500_15_gram13_run24.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a1757194)) = box34500_15_gram13_run32 := by decide +kernel

private def box34500_15_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram13_run32.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781))).map Grid.toRows)
private def box34500_15_gram13_run40 : Option (Grid 11) := box34500_15_gram13_run40Rows.map Grid.ofRows
private theorem box34500_15_gram13_run40_eq : (box34500_15_gram13_run32.bind (run row34500Orientation.signs 8 0x86a1864061408430a17580647593607286a1a781)) = box34500_15_gram13_run40 := by decide +kernel

private def box34500_15_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram13_run40.bind (run row34500Orientation.signs 2 0x86a18640))).map Grid.toRows)
private def box34500_15_gram13_run48 : Option (Grid 11) := box34500_15_gram13_run48Rows.map Grid.ofRows
private theorem box34500_15_gram13_run48_eq : (box34500_15_gram13_run40.bind (run row34500Orientation.signs 2 0x86a18640)) = box34500_15_gram13_run48 := by decide +kernel

private theorem box34500_15_gram13_run : box34500_15_gram12_left.bind (run row34500Orientation.signs 50 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a19598757194915492739253857154105273507380436072854171302130549771a5a97584757694759332707340) = box34500_15_gram13_run48 :=
  run_from_eq row34500Orientation.signs 8 42 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a19598757194915492739253857154105273507380436072854171302130549771a5a97584757694759332707340 box34500_15_gram13_run0_eq (run_from_eq row34500Orientation.signs 8 34 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a19598757194915492739253857154105273507380436072854171302130 box34500_15_gram13_run8_eq (run_from_eq row34500Orientation.signs 8 26 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a195987571949154927392538571 box34500_15_gram13_run16_eq (run_from_eq row34500Orientation.signs 8 18 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a78184719640 box34500_15_gram13_run24_eq (run_from_eq row34500Orientation.signs 8 10 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a1757194 box34500_15_gram13_run32_eq (run_from_eq row34500Orientation.signs 8 2 0x86a1864061408430a17580647593607286a1a781 box34500_15_gram13_run40_eq (box34500_15_gram13_run48_eq))))))

def box34500_15_gram13 : Tree 11 := .close 50 0x86a1864061408430a17580647593607286a1a781768176909640864073407130a175719470948043609290729132a781847196409087a19598757194915492739253857154105273507380436072854171302130549771a5a97584757694759332707340
private theorem box34500_15_gram13_checked : box34500_15_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram13_run (by decide +kernel)

private theorem box34500_15_gram14_run : box34500_15_gram12_right.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram12_right :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram12_right

private def box34500_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram12_right 0 0 0 7 (127423732327198) false).map Grid.toRows)
private def box34500_15_gram14_left : Option (Grid 11) := box34500_15_gram14_leftRows.map Grid.ofRows
private theorem box34500_15_gram14_left_eq : splitChild? row34500Orientation.signs box34500_15_gram12_right 0 0 0 7 (127423732327198) false = box34500_15_gram14_left := by decide +kernel

private def box34500_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram12_right 0 0 0 7 (127423732327198) true).map Grid.toRows)
private def box34500_15_gram14_right : Option (Grid 11) := box34500_15_gram14_rightRows.map Grid.ofRows
private theorem box34500_15_gram14_right_eq : splitChild? row34500Orientation.signs box34500_15_gram12_right 0 0 0 7 (127423732327198) true = box34500_15_gram14_right := by decide +kernel

private def box34500_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box34500_15_gram15_run0 : Option (Grid 11) := box34500_15_gram15_run0Rows.map Grid.ofRows
private theorem box34500_15_gram15_run0_eq : (box34500_15_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072)) = box34500_15_gram15_run0 := by decide +kernel

private theorem box34500_15_gram15_run : box34500_15_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072) = box34500_15_gram15_run0 :=
  box34500_15_gram15_run0_eq

def box34500_15_gram15 : Tree 11 := .close 3 0x709490749072
private theorem box34500_15_gram15_checked : box34500_15_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram15_run (by decide +kernel)

private def box34500_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram14_right.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_15_gram16_run0 : Option (Grid 11) := box34500_15_gram16_run0Rows.map Grid.ofRows
private theorem box34500_15_gram16_run0_eq : (box34500_15_gram14_right.bind (run row34500Orientation.signs 1 0x9072)) = box34500_15_gram16_run0 := by decide +kernel

private theorem box34500_15_gram16_run : box34500_15_gram14_right.bind (run row34500Orientation.signs 1 0x9072) = box34500_15_gram16_run0 :=
  box34500_15_gram16_run0_eq

private def box34500_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram16_run0 0 0 4 7 (-127423732327198) false).map Grid.toRows)
private def box34500_15_gram16_left : Option (Grid 11) := box34500_15_gram16_leftRows.map Grid.ofRows
private theorem box34500_15_gram16_left_eq : splitChild? row34500Orientation.signs box34500_15_gram16_run0 0 0 4 7 (-127423732327198) false = box34500_15_gram16_left := by decide +kernel

private def box34500_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram16_run0 0 0 4 7 (-127423732327198) true).map Grid.toRows)
private def box34500_15_gram16_right : Option (Grid 11) := box34500_15_gram16_rightRows.map Grid.ofRows
private theorem box34500_15_gram16_right_eq : splitChild? row34500Orientation.signs box34500_15_gram16_run0 0 0 4 7 (-127423732327198) true = box34500_15_gram16_right := by decide +kernel

private def box34500_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram16_left.bind (run row34500Orientation.signs 6 0x209490749273427032707340))).map Grid.toRows)
private def box34500_15_gram17_run0 : Option (Grid 11) := box34500_15_gram17_run0Rows.map Grid.ofRows
private theorem box34500_15_gram17_run0_eq : (box34500_15_gram16_left.bind (run row34500Orientation.signs 6 0x209490749273427032707340)) = box34500_15_gram17_run0 := by decide +kernel

private theorem box34500_15_gram17_run : box34500_15_gram16_left.bind (run row34500Orientation.signs 6 0x209490749273427032707340) = box34500_15_gram17_run0 :=
  box34500_15_gram17_run0_eq

def box34500_15_gram17 : Tree 11 := .close 6 0x209490749273427032707340
private theorem box34500_15_gram17_checked : box34500_15_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram17_run (by decide +kernel)

private def box34500_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram16_right.bind (run row34500Orientation.signs 6 0x907660949674907476424270))).map Grid.toRows)
private def box34500_15_gram18_run0 : Option (Grid 11) := box34500_15_gram18_run0Rows.map Grid.ofRows
private theorem box34500_15_gram18_run0_eq : (box34500_15_gram16_right.bind (run row34500Orientation.signs 6 0x907660949674907476424270)) = box34500_15_gram18_run0 := by decide +kernel

private theorem box34500_15_gram18_run : box34500_15_gram16_right.bind (run row34500Orientation.signs 6 0x907660949674907476424270) = box34500_15_gram18_run0 :=
  box34500_15_gram18_run0_eq

def box34500_15_gram18 : Tree 11 := .close 6 0x907660949674907476424270
private theorem box34500_15_gram18_checked : box34500_15_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram18_run (by decide +kernel)

def box34500_15_gram16 : Tree 11 := .split 1 0x9072 4 7 (-127423732327198) box34500_15_gram17 box34500_15_gram18
private theorem box34500_15_gram16_checked : box34500_15_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram16_run box34500_15_gram16_left_eq box34500_15_gram16_right_eq box34500_15_gram17_checked box34500_15_gram18_checked

def box34500_15_gram14 : Tree 11 := .split 0 0x0 0 7 (127423732327198) box34500_15_gram15 box34500_15_gram16
private theorem box34500_15_gram14_checked : box34500_15_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram14_run box34500_15_gram14_left_eq box34500_15_gram14_right_eq box34500_15_gram15_checked box34500_15_gram16_checked

def box34500_15_gram12 : Tree 11 := .split 0 0x0 4 7 (-151981013213558) box34500_15_gram13 box34500_15_gram14
private theorem box34500_15_gram12_checked : box34500_15_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram12_run box34500_15_gram12_left_eq box34500_15_gram12_right_eq box34500_15_gram13_checked box34500_15_gram14_checked

private def box34500_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram11_right.bind (run row34500Orientation.signs 1 0x7320))).map Grid.toRows)
private def box34500_15_gram19_run0 : Option (Grid 11) := box34500_15_gram19_run0Rows.map Grid.ofRows
private theorem box34500_15_gram19_run0_eq : (box34500_15_gram11_right.bind (run row34500Orientation.signs 1 0x7320)) = box34500_15_gram19_run0 := by decide +kernel

private theorem box34500_15_gram19_run : box34500_15_gram11_right.bind (run row34500Orientation.signs 1 0x7320) = box34500_15_gram19_run0 :=
  box34500_15_gram19_run0_eq

private def box34500_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram19_run0 0 0 4 7 (-151981013213558) false).map Grid.toRows)
private def box34500_15_gram19_left : Option (Grid 11) := box34500_15_gram19_leftRows.map Grid.ofRows
private theorem box34500_15_gram19_left_eq : splitChild? row34500Orientation.signs box34500_15_gram19_run0 0 0 4 7 (-151981013213558) false = box34500_15_gram19_left := by decide +kernel

private def box34500_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram19_run0 0 0 4 7 (-151981013213558) true).map Grid.toRows)
private def box34500_15_gram19_right : Option (Grid 11) := box34500_15_gram19_rightRows.map Grid.ofRows
private theorem box34500_15_gram19_right_eq : splitChild? row34500Orientation.signs box34500_15_gram19_run0 0 0 4 7 (-151981013213558) true = box34500_15_gram19_right := by decide +kernel

private def box34500_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram19_left.bind (run row34500Orientation.signs 8 0x927392535273213052877593607282703270769473948074))).map Grid.toRows)
private def box34500_15_gram20_run0 : Option (Grid 11) := box34500_15_gram20_run0Rows.map Grid.ofRows
private theorem box34500_15_gram20_run0_eq : (box34500_15_gram19_left.bind (run row34500Orientation.signs 8 0x927392535273213052877593607282703270769473948074)) = box34500_15_gram20_run0 := by decide +kernel

private def box34500_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram20_run0.bind (run row34500Orientation.signs 4 0x9273925352732130))).map Grid.toRows)
private def box34500_15_gram20_run8 : Option (Grid 11) := box34500_15_gram20_run8Rows.map Grid.ofRows
private theorem box34500_15_gram20_run8_eq : (box34500_15_gram20_run0.bind (run row34500Orientation.signs 4 0x9273925352732130)) = box34500_15_gram20_run8 := by decide +kernel

private theorem box34500_15_gram20_run : box34500_15_gram19_left.bind (run row34500Orientation.signs 12 0x927392535273213052877593607282703270769473948074) = box34500_15_gram20_run8 :=
  run_from_eq row34500Orientation.signs 8 4 0x927392535273213052877593607282703270769473948074 box34500_15_gram20_run0_eq (box34500_15_gram20_run8_eq)

private def box34500_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram20_run8 0 0 0 7 (176538294099918) false).map Grid.toRows)
private def box34500_15_gram20_left : Option (Grid 11) := box34500_15_gram20_leftRows.map Grid.ofRows
private theorem box34500_15_gram20_left_eq : splitChild? row34500Orientation.signs box34500_15_gram20_run8 0 0 0 7 (176538294099918) false = box34500_15_gram20_left := by decide +kernel

private def box34500_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram20_run8 0 0 0 7 (176538294099918) true).map Grid.toRows)
private def box34500_15_gram20_right : Option (Grid 11) := box34500_15_gram20_rightRows.map Grid.ofRows
private theorem box34500_15_gram20_right_eq : splitChild? row34500Orientation.signs box34500_15_gram20_run8 0 0 0 7 (176538294099918) true = box34500_15_gram20_right := by decide +kernel

private def box34500_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram20_left.bind (run row34500Orientation.signs 8 0x61a881a6a175618486a1a781864061408497a17560929832a78196409087a195a97571947593927360729832913282703270734071307620))).map Grid.toRows)
private def box34500_15_gram21_run0 : Option (Grid 11) := box34500_15_gram21_run0Rows.map Grid.ofRows
private theorem box34500_15_gram21_run0_eq : (box34500_15_gram20_left.bind (run row34500Orientation.signs 8 0x61a881a6a175618486a1a781864061408497a17560929832a78196409087a195a97571947593927360729832913282703270734071307620)) = box34500_15_gram21_run0 := by decide +kernel

private def box34500_15_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram21_run0.bind (run row34500Orientation.signs 8 0x61a881a6a175618486a1a781864061408497a17560929832a78196409087a195a975719475939273))).map Grid.toRows)
private def box34500_15_gram21_run8 : Option (Grid 11) := box34500_15_gram21_run8Rows.map Grid.ofRows
private theorem box34500_15_gram21_run8_eq : (box34500_15_gram21_run0.bind (run row34500Orientation.signs 8 0x61a881a6a175618486a1a781864061408497a17560929832a78196409087a195a975719475939273)) = box34500_15_gram21_run8 := by decide +kernel

private def box34500_15_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram21_run8.bind (run row34500Orientation.signs 8 0x61a881a6a175618486a1a781864061408497a17560929832))).map Grid.toRows)
private def box34500_15_gram21_run16 : Option (Grid 11) := box34500_15_gram21_run16Rows.map Grid.ofRows
private theorem box34500_15_gram21_run16_eq : (box34500_15_gram21_run8.bind (run row34500Orientation.signs 8 0x61a881a6a175618486a1a781864061408497a17560929832)) = box34500_15_gram21_run16 := by decide +kernel

private def box34500_15_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram21_run16.bind (run row34500Orientation.signs 4 0x61a881a6a1756184))).map Grid.toRows)
private def box34500_15_gram21_run24 : Option (Grid 11) := box34500_15_gram21_run24Rows.map Grid.ofRows
private theorem box34500_15_gram21_run24_eq : (box34500_15_gram21_run16.bind (run row34500Orientation.signs 4 0x61a881a6a1756184)) = box34500_15_gram21_run24 := by decide +kernel

private theorem box34500_15_gram21_run : box34500_15_gram20_left.bind (run row34500Orientation.signs 28 0x61a881a6a175618486a1a781864061408497a17560929832a78196409087a195a97571947593927360729832913282703270734071307620) = box34500_15_gram21_run24 :=
  run_from_eq row34500Orientation.signs 8 20 0x61a881a6a175618486a1a781864061408497a17560929832a78196409087a195a97571947593927360729832913282703270734071307620 box34500_15_gram21_run0_eq (run_from_eq row34500Orientation.signs 8 12 0x61a881a6a175618486a1a781864061408497a17560929832a78196409087a195a975719475939273 box34500_15_gram21_run8_eq (run_from_eq row34500Orientation.signs 8 4 0x61a881a6a175618486a1a781864061408497a17560929832 box34500_15_gram21_run16_eq (box34500_15_gram21_run24_eq)))

def box34500_15_gram21 : Tree 11 := .close 28 0x61a881a6a175618486a1a781864061408497a17560929832a78196409087a195a97571947593927360729832913282703270734071307620
private theorem box34500_15_gram21_checked : box34500_15_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram21_run (by decide +kernel)

private def box34500_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram20_right.bind (run row34500Orientation.signs 8 0x81a6a17571847593a781537186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320))).map Grid.toRows)
private def box34500_15_gram22_run0 : Option (Grid 11) := box34500_15_gram22_run0Rows.map Grid.ofRows
private theorem box34500_15_gram22_run0_eq : (box34500_15_gram20_right.bind (run row34500Orientation.signs 8 0x81a6a17571847593a781537186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320)) = box34500_15_gram22_run0 := by decide +kernel

private def box34500_15_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram22_run0.bind (run row34500Orientation.signs 8 0x81a6a17571847593a781537186407340614071308497a195a975759398739173714360729832))).map Grid.toRows)
private def box34500_15_gram22_run8 : Option (Grid 11) := box34500_15_gram22_run8Rows.map Grid.ofRows
private theorem box34500_15_gram22_run8_eq : (box34500_15_gram22_run0.bind (run row34500Orientation.signs 8 0x81a6a17571847593a781537186407340614071308497a195a975759398739173714360729832)) = box34500_15_gram22_run8 := by decide +kernel

private def box34500_15_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram22_run8.bind (run row34500Orientation.signs 8 0x81a6a17571847593a781537186407340614071308497))).map Grid.toRows)
private def box34500_15_gram22_run16 : Option (Grid 11) := box34500_15_gram22_run16Rows.map Grid.ofRows
private theorem box34500_15_gram22_run16_eq : (box34500_15_gram22_run8.bind (run row34500Orientation.signs 8 0x81a6a17571847593a781537186407340614071308497)) = box34500_15_gram22_run16 := by decide +kernel

private def box34500_15_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram22_run16.bind (run row34500Orientation.signs 3 0x81a6a1757184))).map Grid.toRows)
private def box34500_15_gram22_run24 : Option (Grid 11) := box34500_15_gram22_run24Rows.map Grid.ofRows
private theorem box34500_15_gram22_run24_eq : (box34500_15_gram22_run16.bind (run row34500Orientation.signs 3 0x81a6a1757184)) = box34500_15_gram22_run24 := by decide +kernel

private theorem box34500_15_gram22_run : box34500_15_gram20_right.bind (run row34500Orientation.signs 27 0x81a6a17571847593a781537186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320) = box34500_15_gram22_run24 :=
  run_from_eq row34500Orientation.signs 8 19 0x81a6a17571847593a781537186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320 box34500_15_gram22_run0_eq (run_from_eq row34500Orientation.signs 8 11 0x81a6a17571847593a781537186407340614071308497a195a975759398739173714360729832 box34500_15_gram22_run8_eq (run_from_eq row34500Orientation.signs 8 3 0x81a6a17571847593a781537186407340614071308497 box34500_15_gram22_run16_eq (box34500_15_gram22_run24_eq)))

def box34500_15_gram22 : Tree 11 := .close 27 0x81a6a17571847593a781537186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320
private theorem box34500_15_gram22_checked : box34500_15_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram22_run (by decide +kernel)

def box34500_15_gram20 : Tree 11 := .split 12 0x927392535273213052877593607282703270769473948074 0 7 (176538294099918) box34500_15_gram21 box34500_15_gram22
private theorem box34500_15_gram20_checked : box34500_15_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram20_run box34500_15_gram20_left_eq box34500_15_gram20_right_eq box34500_15_gram21_checked box34500_15_gram22_checked

private theorem box34500_15_gram23_run : box34500_15_gram19_right.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram19_right :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram19_right

private def box34500_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram19_right 0 0 0 7 (176538294099918) false).map Grid.toRows)
private def box34500_15_gram23_left : Option (Grid 11) := box34500_15_gram23_leftRows.map Grid.ofRows
private theorem box34500_15_gram23_left_eq : splitChild? row34500Orientation.signs box34500_15_gram19_right 0 0 0 7 (176538294099918) false = box34500_15_gram23_left := by decide +kernel

private def box34500_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram19_right 0 0 0 7 (176538294099918) true).map Grid.toRows)
private def box34500_15_gram23_right : Option (Grid 11) := box34500_15_gram23_rightRows.map Grid.ofRows
private theorem box34500_15_gram23_right_eq : splitChild? row34500Orientation.signs box34500_15_gram19_right 0 0 0 7 (176538294099918) true = box34500_15_gram23_right := by decide +kernel

private def box34500_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram23_left.bind (run row34500Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box34500_15_gram24_run0 : Option (Grid 11) := box34500_15_gram24_run0Rows.map Grid.ofRows
private theorem box34500_15_gram24_run0_eq : (box34500_15_gram23_left.bind (run row34500Orientation.signs 2 0x92744270)) = box34500_15_gram24_run0 := by decide +kernel

private theorem box34500_15_gram24_run : box34500_15_gram23_left.bind (run row34500Orientation.signs 2 0x92744270) = box34500_15_gram24_run0 :=
  box34500_15_gram24_run0_eq

private def box34500_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram24_run0 0 0 4 7 (-127423732327198) false).map Grid.toRows)
private def box34500_15_gram24_left : Option (Grid 11) := box34500_15_gram24_leftRows.map Grid.ofRows
private theorem box34500_15_gram24_left_eq : splitChild? row34500Orientation.signs box34500_15_gram24_run0 0 0 4 7 (-127423732327198) false = box34500_15_gram24_left := by decide +kernel

private def box34500_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram24_run0 0 0 4 7 (-127423732327198) true).map Grid.toRows)
private def box34500_15_gram24_right : Option (Grid 11) := box34500_15_gram24_rightRows.map Grid.ofRows
private theorem box34500_15_gram24_right_eq : splitChild? row34500Orientation.signs box34500_15_gram24_run0 0 0 4 7 (-127423732327198) true = box34500_15_gram24_right := by decide +kernel

private def box34500_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram24_left.bind (run row34500Orientation.signs 8 0x9470709490749087983292738273807332707340))).map Grid.toRows)
private def box34500_15_gram25_run0 : Option (Grid 11) := box34500_15_gram25_run0Rows.map Grid.ofRows
private theorem box34500_15_gram25_run0_eq : (box34500_15_gram24_left.bind (run row34500Orientation.signs 8 0x9470709490749087983292738273807332707340)) = box34500_15_gram25_run0 := by decide +kernel

private def box34500_15_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram25_run0.bind (run row34500Orientation.signs 2 0x94707094))).map Grid.toRows)
private def box34500_15_gram25_run8 : Option (Grid 11) := box34500_15_gram25_run8Rows.map Grid.ofRows
private theorem box34500_15_gram25_run8_eq : (box34500_15_gram25_run0.bind (run row34500Orientation.signs 2 0x94707094)) = box34500_15_gram25_run8 := by decide +kernel

private theorem box34500_15_gram25_run : box34500_15_gram24_left.bind (run row34500Orientation.signs 10 0x9470709490749087983292738273807332707340) = box34500_15_gram25_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x9470709490749087983292738273807332707340 box34500_15_gram25_run0_eq (box34500_15_gram25_run8_eq)

def box34500_15_gram25 : Tree 11 := .close 10 0x9470709490749087983292738273807332707340
private theorem box34500_15_gram25_checked : box34500_15_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram25_run (by decide +kernel)

private def box34500_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram24_right.bind (run row34500Orientation.signs 8 0x409790749087983292748273807332707340))).map Grid.toRows)
private def box34500_15_gram26_run0 : Option (Grid 11) := box34500_15_gram26_run0Rows.map Grid.ofRows
private theorem box34500_15_gram26_run0_eq : (box34500_15_gram24_right.bind (run row34500Orientation.signs 8 0x409790749087983292748273807332707340)) = box34500_15_gram26_run0 := by decide +kernel

private def box34500_15_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram26_run0.bind (run row34500Orientation.signs 1 0x4097))).map Grid.toRows)
private def box34500_15_gram26_run8 : Option (Grid 11) := box34500_15_gram26_run8Rows.map Grid.ofRows
private theorem box34500_15_gram26_run8_eq : (box34500_15_gram26_run0.bind (run row34500Orientation.signs 1 0x4097)) = box34500_15_gram26_run8 := by decide +kernel

private theorem box34500_15_gram26_run : box34500_15_gram24_right.bind (run row34500Orientation.signs 9 0x409790749087983292748273807332707340) = box34500_15_gram26_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x409790749087983292748273807332707340 box34500_15_gram26_run0_eq (box34500_15_gram26_run8_eq)

def box34500_15_gram26 : Tree 11 := .close 9 0x409790749087983292748273807332707340
private theorem box34500_15_gram26_checked : box34500_15_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram26_run (by decide +kernel)

def box34500_15_gram24 : Tree 11 := .split 2 0x92744270 4 7 (-127423732327198) box34500_15_gram25 box34500_15_gram26
private theorem box34500_15_gram24_checked : box34500_15_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram24_run box34500_15_gram24_left_eq box34500_15_gram24_right_eq box34500_15_gram25_checked box34500_15_gram26_checked

private def box34500_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram23_right.bind (run row34500Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box34500_15_gram27_run0 : Option (Grid 11) := box34500_15_gram27_run0Rows.map Grid.ofRows
private theorem box34500_15_gram27_run0_eq : (box34500_15_gram23_right.bind (run row34500Orientation.signs 3 0x713073407320)) = box34500_15_gram27_run0 := by decide +kernel

private theorem box34500_15_gram27_run : box34500_15_gram23_right.bind (run row34500Orientation.signs 3 0x713073407320) = box34500_15_gram27_run0 :=
  box34500_15_gram27_run0_eq

private def box34500_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram27_run0 0 0 4 7 (-127423732327198) false).map Grid.toRows)
private def box34500_15_gram27_left : Option (Grid 11) := box34500_15_gram27_leftRows.map Grid.ofRows
private theorem box34500_15_gram27_left_eq : splitChild? row34500Orientation.signs box34500_15_gram27_run0 0 0 4 7 (-127423732327198) false = box34500_15_gram27_left := by decide +kernel

private def box34500_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram27_run0 0 0 4 7 (-127423732327198) true).map Grid.toRows)
private def box34500_15_gram27_right : Option (Grid 11) := box34500_15_gram27_rightRows.map Grid.ofRows
private theorem box34500_15_gram27_right_eq : splitChild? row34500Orientation.signs box34500_15_gram27_run0 0 0 4 7 (-127423732327198) true = box34500_15_gram27_right := by decide +kernel

private def box34500_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram27_left.bind (run row34500Orientation.signs 7 0x7194913292732130927432707340))).map Grid.toRows)
private def box34500_15_gram28_run0 : Option (Grid 11) := box34500_15_gram28_run0Rows.map Grid.ofRows
private theorem box34500_15_gram28_run0_eq : (box34500_15_gram27_left.bind (run row34500Orientation.signs 7 0x7194913292732130927432707340)) = box34500_15_gram28_run0 := by decide +kernel

private theorem box34500_15_gram28_run : box34500_15_gram27_left.bind (run row34500Orientation.signs 7 0x7194913292732130927432707340) = box34500_15_gram28_run0 :=
  box34500_15_gram28_run0_eq

private def box34500_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram28_run0 0 0 0 7 (188816934543098) false).map Grid.toRows)
private def box34500_15_gram28_left : Option (Grid 11) := box34500_15_gram28_leftRows.map Grid.ofRows
private theorem box34500_15_gram28_left_eq : splitChild? row34500Orientation.signs box34500_15_gram28_run0 0 0 0 7 (188816934543098) false = box34500_15_gram28_left := by decide +kernel

private def box34500_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram28_run0 0 0 0 7 (188816934543098) true).map Grid.toRows)
private def box34500_15_gram28_right : Option (Grid 11) := box34500_15_gram28_rightRows.map Grid.ofRows
private theorem box34500_15_gram28_right_eq : splitChild? row34500Orientation.signs box34500_15_gram28_run0 0 0 0 7 (188816934543098) true = box34500_15_gram28_right := by decide +kernel

private def box34500_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram28_left.bind (run row34500Orientation.signs 8 0x81a6a175a781867176212130a195a975917475933270734071407130))).map Grid.toRows)
private def box34500_15_gram29_run0 : Option (Grid 11) := box34500_15_gram29_run0Rows.map Grid.ofRows
private theorem box34500_15_gram29_run0_eq : (box34500_15_gram28_left.bind (run row34500Orientation.signs 8 0x81a6a175a781867176212130a195a975917475933270734071407130)) = box34500_15_gram29_run0 := by decide +kernel

private def box34500_15_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram29_run0.bind (run row34500Orientation.signs 6 0x81a6a175a781867176212130))).map Grid.toRows)
private def box34500_15_gram29_run8 : Option (Grid 11) := box34500_15_gram29_run8Rows.map Grid.ofRows
private theorem box34500_15_gram29_run8_eq : (box34500_15_gram29_run0.bind (run row34500Orientation.signs 6 0x81a6a175a781867176212130)) = box34500_15_gram29_run8 := by decide +kernel

private theorem box34500_15_gram29_run : box34500_15_gram28_left.bind (run row34500Orientation.signs 14 0x81a6a175a781867176212130a195a975917475933270734071407130) = box34500_15_gram29_run8 :=
  run_from_eq row34500Orientation.signs 8 6 0x81a6a175a781867176212130a195a975917475933270734071407130 box34500_15_gram29_run0_eq (box34500_15_gram29_run8_eq)

def box34500_15_gram29 : Tree 11 := .close 14 0x81a6a175a781867176212130a195a975917475933270734071407130
private theorem box34500_15_gram29_checked : box34500_15_gram29.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram29_run (by decide +kernel)

private def box34500_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram28_right.bind (run row34500Orientation.signs 8 0x81a6a1757593a78186715371a761762171302130a195a97575933270764073407320))).map Grid.toRows)
private def box34500_15_gram30_run0 : Option (Grid 11) := box34500_15_gram30_run0Rows.map Grid.ofRows
private theorem box34500_15_gram30_run0_eq : (box34500_15_gram28_right.bind (run row34500Orientation.signs 8 0x81a6a1757593a78186715371a761762171302130a195a97575933270764073407320)) = box34500_15_gram30_run0 := by decide +kernel

private def box34500_15_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram30_run0.bind (run row34500Orientation.signs 8 0x81a6a1757593a78186715371a76176217130))).map Grid.toRows)
private def box34500_15_gram30_run8 : Option (Grid 11) := box34500_15_gram30_run8Rows.map Grid.ofRows
private theorem box34500_15_gram30_run8_eq : (box34500_15_gram30_run0.bind (run row34500Orientation.signs 8 0x81a6a1757593a78186715371a76176217130)) = box34500_15_gram30_run8 := by decide +kernel

private def box34500_15_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram30_run8.bind (run row34500Orientation.signs 1 0x81a6))).map Grid.toRows)
private def box34500_15_gram30_run16 : Option (Grid 11) := box34500_15_gram30_run16Rows.map Grid.ofRows
private theorem box34500_15_gram30_run16_eq : (box34500_15_gram30_run8.bind (run row34500Orientation.signs 1 0x81a6)) = box34500_15_gram30_run16 := by decide +kernel

private theorem box34500_15_gram30_run : box34500_15_gram28_right.bind (run row34500Orientation.signs 17 0x81a6a1757593a78186715371a761762171302130a195a97575933270764073407320) = box34500_15_gram30_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x81a6a1757593a78186715371a761762171302130a195a97575933270764073407320 box34500_15_gram30_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x81a6a1757593a78186715371a76176217130 box34500_15_gram30_run8_eq (box34500_15_gram30_run16_eq))

def box34500_15_gram30 : Tree 11 := .close 17 0x81a6a1757593a78186715371a761762171302130a195a97575933270764073407320
private theorem box34500_15_gram30_checked : box34500_15_gram30.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram30_run (by decide +kernel)

def box34500_15_gram28 : Tree 11 := .split 7 0x7194913292732130927432707340 0 7 (188816934543098) box34500_15_gram29 box34500_15_gram30
private theorem box34500_15_gram28_checked : box34500_15_gram28.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram28_run box34500_15_gram28_left_eq box34500_15_gram28_right_eq box34500_15_gram29_checked box34500_15_gram30_checked

private def box34500_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram27_right.bind (run row34500Orientation.signs 8 0x96747621759354937681862193409074827190417194917491545471759321307594327073407140))).map Grid.toRows)
private def box34500_15_gram31_run0 : Option (Grid 11) := box34500_15_gram31_run0Rows.map Grid.ofRows
private theorem box34500_15_gram31_run0_eq : (box34500_15_gram27_right.bind (run row34500Orientation.signs 8 0x96747621759354937681862193409074827190417194917491545471759321307594327073407140)) = box34500_15_gram31_run0 := by decide +kernel

private def box34500_15_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram31_run0.bind (run row34500Orientation.signs 8 0x967476217593549376818621934090748271904171949174))).map Grid.toRows)
private def box34500_15_gram31_run8 : Option (Grid 11) := box34500_15_gram31_run8Rows.map Grid.ofRows
private theorem box34500_15_gram31_run8_eq : (box34500_15_gram31_run0.bind (run row34500Orientation.signs 8 0x967476217593549376818621934090748271904171949174)) = box34500_15_gram31_run8 := by decide +kernel

private def box34500_15_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram31_run8.bind (run row34500Orientation.signs 4 0x9674762175935493))).map Grid.toRows)
private def box34500_15_gram31_run16 : Option (Grid 11) := box34500_15_gram31_run16Rows.map Grid.ofRows
private theorem box34500_15_gram31_run16_eq : (box34500_15_gram31_run8.bind (run row34500Orientation.signs 4 0x9674762175935493)) = box34500_15_gram31_run16 := by decide +kernel

private theorem box34500_15_gram31_run : box34500_15_gram27_right.bind (run row34500Orientation.signs 20 0x96747621759354937681862193409074827190417194917491545471759321307594327073407140) = box34500_15_gram31_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x96747621759354937681862193409074827190417194917491545471759321307594327073407140 box34500_15_gram31_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x967476217593549376818621934090748271904171949174 box34500_15_gram31_run8_eq (box34500_15_gram31_run16_eq))

private def box34500_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram31_run16 0 0 0 7 (188816934543098) false).map Grid.toRows)
private def box34500_15_gram31_left : Option (Grid 11) := box34500_15_gram31_leftRows.map Grid.ofRows
private theorem box34500_15_gram31_left_eq : splitChild? row34500Orientation.signs box34500_15_gram31_run16 0 0 0 7 (188816934543098) false = box34500_15_gram31_left := by decide +kernel

private def box34500_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram31_run16 0 0 0 7 (188816934543098) true).map Grid.toRows)
private def box34500_15_gram31_right : Option (Grid 11) := box34500_15_gram31_rightRows.map Grid.ofRows
private theorem box34500_15_gram31_right_eq : splitChild? row34500Orientation.signs box34500_15_gram31_run16 0 0 0 7 (188816934543098) true = box34500_15_gram31_right := by decide +kernel

private def box34500_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram31_left.bind (run row34500Orientation.signs 8 0xa871a761764161a8a175a781a1656543639286716571534176212130759392735471327073407140))).map Grid.toRows)
private def box34500_15_gram32_run0 : Option (Grid 11) := box34500_15_gram32_run0Rows.map Grid.ofRows
private theorem box34500_15_gram32_run0_eq : (box34500_15_gram31_left.bind (run row34500Orientation.signs 8 0xa871a761764161a8a175a781a1656543639286716571534176212130759392735471327073407140)) = box34500_15_gram32_run0 := by decide +kernel

private def box34500_15_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram32_run0.bind (run row34500Orientation.signs 8 0xa871a761764161a8a175a781a16565436392867165715341))).map Grid.toRows)
private def box34500_15_gram32_run8 : Option (Grid 11) := box34500_15_gram32_run8Rows.map Grid.ofRows
private theorem box34500_15_gram32_run8_eq : (box34500_15_gram32_run0.bind (run row34500Orientation.signs 8 0xa871a761764161a8a175a781a16565436392867165715341)) = box34500_15_gram32_run8 := by decide +kernel

private def box34500_15_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram32_run8.bind (run row34500Orientation.signs 4 0xa871a761764161a8))).map Grid.toRows)
private def box34500_15_gram32_run16 : Option (Grid 11) := box34500_15_gram32_run16Rows.map Grid.ofRows
private theorem box34500_15_gram32_run16_eq : (box34500_15_gram32_run8.bind (run row34500Orientation.signs 4 0xa871a761764161a8)) = box34500_15_gram32_run16 := by decide +kernel

private theorem box34500_15_gram32_run : box34500_15_gram31_left.bind (run row34500Orientation.signs 20 0xa871a761764161a8a175a781a1656543639286716571534176212130759392735471327073407140) = box34500_15_gram32_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0xa871a761764161a8a175a781a1656543639286716571534176212130759392735471327073407140 box34500_15_gram32_run0_eq (run_from_eq row34500Orientation.signs 8 4 0xa871a761764161a8a175a781a16565436392867165715341 box34500_15_gram32_run8_eq (box34500_15_gram32_run16_eq))

def box34500_15_gram32 : Tree 11 := .close 20 0xa871a761764161a8a175a781a1656543639286716571534176212130759392735471327073407140
private theorem box34500_15_gram32_checked : box34500_15_gram32.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram32_run (by decide +kernel)

private def box34500_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram31_right.bind (run row34500Orientation.signs 4 0x2130759332707340))).map Grid.toRows)
private def box34500_15_gram33_run0 : Option (Grid 11) := box34500_15_gram33_run0Rows.map Grid.ofRows
private theorem box34500_15_gram33_run0_eq : (box34500_15_gram31_right.bind (run row34500Orientation.signs 4 0x2130759332707340)) = box34500_15_gram33_run0 := by decide +kernel

private theorem box34500_15_gram33_run : box34500_15_gram31_right.bind (run row34500Orientation.signs 4 0x2130759332707340) = box34500_15_gram33_run0 :=
  box34500_15_gram33_run0_eq

private def box34500_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram33_run0 0 0 4 7 (-115145091884018) false).map Grid.toRows)
private def box34500_15_gram33_left : Option (Grid 11) := box34500_15_gram33_leftRows.map Grid.ofRows
private theorem box34500_15_gram33_left_eq : splitChild? row34500Orientation.signs box34500_15_gram33_run0 0 0 4 7 (-115145091884018) false = box34500_15_gram33_left := by decide +kernel

private def box34500_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram33_run0 0 0 4 7 (-115145091884018) true).map Grid.toRows)
private def box34500_15_gram33_right : Option (Grid 11) := box34500_15_gram33_rightRows.map Grid.ofRows
private theorem box34500_15_gram33_right_eq : splitChild? row34500Orientation.signs box34500_15_gram33_run0 0 0 4 7 (-115145091884018) true = box34500_15_gram33_right := by decide +kernel

private def box34500_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram33_left.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a67194967492749074759352939273867185716571762142703270764073407140))).map Grid.toRows)
private def box34500_15_gram34_run0 : Option (Grid 11) := box34500_15_gram34_run0Rows.map Grid.ofRows
private theorem box34500_15_gram34_run0_eq : (box34500_15_gram33_left.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a67194967492749074759352939273867185716571762142703270764073407140)) = box34500_15_gram34_run0 := by decide +kernel

private def box34500_15_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram34_run0.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a671949674927490747593529392738671))).map Grid.toRows)
private def box34500_15_gram34_run8 : Option (Grid 11) := box34500_15_gram34_run8Rows.map Grid.ofRows
private theorem box34500_15_gram34_run8_eq : (box34500_15_gram34_run0.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a671949674927490747593529392738671)) = box34500_15_gram34_run8 := by decide +kernel

private def box34500_15_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram34_run8.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a6))).map Grid.toRows)
private def box34500_15_gram34_run16 : Option (Grid 11) := box34500_15_gram34_run16Rows.map Grid.ofRows
private theorem box34500_15_gram34_run16_eq : (box34500_15_gram34_run8.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a6)) = box34500_15_gram34_run16 := by decide +kernel

private def box34500_15_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram34_run16.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640213065a885a686a57593609286718571))).map Grid.toRows)
private def box34500_15_gram34_run24 : Option (Grid 11) := box34500_15_gram34_run24Rows.map Grid.ofRows
private theorem box34500_15_gram34_run24_eq : (box34500_15_gram34_run16.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640213065a885a686a57593609286718571)) = box34500_15_gram34_run24 := by decide +kernel

private def box34500_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram34_run24.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640))).map Grid.toRows)
private def box34500_15_gram34_run32 : Option (Grid 11) := box34500_15_gram34_run32Rows.map Grid.ofRows
private theorem box34500_15_gram34_run32_eq : (box34500_15_gram34_run24.bind (run row34500Orientation.signs 8 0x817686a56195916585326571537182717561526176219640)) = box34500_15_gram34_run32 := by decide +kernel

private def box34500_15_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram34_run32.bind (run row34500Orientation.signs 4 0x817686a561959165))).map Grid.toRows)
private def box34500_15_gram34_run40 : Option (Grid 11) := box34500_15_gram34_run40Rows.map Grid.ofRows
private theorem box34500_15_gram34_run40_eq : (box34500_15_gram34_run32.bind (run row34500Orientation.signs 4 0x817686a561959165)) = box34500_15_gram34_run40 := by decide +kernel

private theorem box34500_15_gram34_run : box34500_15_gram33_left.bind (run row34500Orientation.signs 44 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a67194967492749074759352939273867185716571762142703270764073407140) = box34500_15_gram34_run40 :=
  run_from_eq row34500Orientation.signs 8 36 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a67194967492749074759352939273867185716571762142703270764073407140 box34500_15_gram34_run0_eq (run_from_eq row34500Orientation.signs 8 28 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a671949674927490747593529392738671 box34500_15_gram34_run8_eq (run_from_eq row34500Orientation.signs 8 20 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a6 box34500_15_gram34_run16_eq (run_from_eq row34500Orientation.signs 8 12 0x817686a56195916585326571537182717561526176219640213065a885a686a57593609286718571 box34500_15_gram34_run24_eq (run_from_eq row34500Orientation.signs 8 4 0x817686a56195916585326571537182717561526176219640 box34500_15_gram34_run32_eq (box34500_15_gram34_run40_eq)))))

def box34500_15_gram34 : Tree 11 := .close 44 0x817686a56195916585326571537182717561526176219640213065a885a686a5759360928671857165717621329093409140213065a885a67194967492749074759352939273867185716571762142703270764073407140
private theorem box34500_15_gram34_checked : box34500_15_gram34.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram34_run (by decide +kernel)

private def box34500_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram33_right.bind (run row34500Orientation.signs 8 0x5031538785a686a56571504165a885a686a575938671657153417621213065a885a686718571657154717621327073407140))).map Grid.toRows)
private def box34500_15_gram35_run0 : Option (Grid 11) := box34500_15_gram35_run0Rows.map Grid.ofRows
private theorem box34500_15_gram35_run0_eq : (box34500_15_gram33_right.bind (run row34500Orientation.signs 8 0x5031538785a686a56571504165a885a686a575938671657153417621213065a885a686718571657154717621327073407140)) = box34500_15_gram35_run0 := by decide +kernel

private def box34500_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram35_run0.bind (run row34500Orientation.signs 8 0x5031538785a686a56571504165a885a686a575938671657153417621213065a885a6))).map Grid.toRows)
private def box34500_15_gram35_run8 : Option (Grid 11) := box34500_15_gram35_run8Rows.map Grid.ofRows
private theorem box34500_15_gram35_run8_eq : (box34500_15_gram35_run0.bind (run row34500Orientation.signs 8 0x5031538785a686a56571504165a885a686a575938671657153417621213065a885a6)) = box34500_15_gram35_run8 := by decide +kernel

private def box34500_15_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram35_run8.bind (run row34500Orientation.signs 8 0x5031538785a686a56571504165a885a686a5))).map Grid.toRows)
private def box34500_15_gram35_run16 : Option (Grid 11) := box34500_15_gram35_run16Rows.map Grid.ofRows
private theorem box34500_15_gram35_run16_eq : (box34500_15_gram35_run8.bind (run row34500Orientation.signs 8 0x5031538785a686a56571504165a885a686a5)) = box34500_15_gram35_run16 := by decide +kernel

private def box34500_15_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram35_run16.bind (run row34500Orientation.signs 1 0x5031))).map Grid.toRows)
private def box34500_15_gram35_run24 : Option (Grid 11) := box34500_15_gram35_run24Rows.map Grid.ofRows
private theorem box34500_15_gram35_run24_eq : (box34500_15_gram35_run16.bind (run row34500Orientation.signs 1 0x5031)) = box34500_15_gram35_run24 := by decide +kernel

private theorem box34500_15_gram35_run : box34500_15_gram33_right.bind (run row34500Orientation.signs 25 0x5031538785a686a56571504165a885a686a575938671657153417621213065a885a686718571657154717621327073407140) = box34500_15_gram35_run24 :=
  run_from_eq row34500Orientation.signs 8 17 0x5031538785a686a56571504165a885a686a575938671657153417621213065a885a686718571657154717621327073407140 box34500_15_gram35_run0_eq (run_from_eq row34500Orientation.signs 8 9 0x5031538785a686a56571504165a885a686a575938671657153417621213065a885a6 box34500_15_gram35_run8_eq (run_from_eq row34500Orientation.signs 8 1 0x5031538785a686a56571504165a885a686a5 box34500_15_gram35_run16_eq (box34500_15_gram35_run24_eq)))

def box34500_15_gram35 : Tree 11 := .close 25 0x5031538785a686a56571504165a885a686a575938671657153417621213065a885a686718571657154717621327073407140
private theorem box34500_15_gram35_checked : box34500_15_gram35.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram35_run (by decide +kernel)

def box34500_15_gram33 : Tree 11 := .split 4 0x2130759332707340 4 7 (-115145091884018) box34500_15_gram34 box34500_15_gram35
private theorem box34500_15_gram33_checked : box34500_15_gram33.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram33_run box34500_15_gram33_left_eq box34500_15_gram33_right_eq box34500_15_gram34_checked box34500_15_gram35_checked

def box34500_15_gram31 : Tree 11 := .split 20 0x96747621759354937681862193409074827190417194917491545471759321307594327073407140 0 7 (188816934543098) box34500_15_gram32 box34500_15_gram33
private theorem box34500_15_gram31_checked : box34500_15_gram31.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram31_run box34500_15_gram31_left_eq box34500_15_gram31_right_eq box34500_15_gram32_checked box34500_15_gram33_checked

def box34500_15_gram27 : Tree 11 := .split 3 0x713073407320 4 7 (-127423732327198) box34500_15_gram28 box34500_15_gram31
private theorem box34500_15_gram27_checked : box34500_15_gram27.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram27_run box34500_15_gram27_left_eq box34500_15_gram27_right_eq box34500_15_gram28_checked box34500_15_gram31_checked

def box34500_15_gram23 : Tree 11 := .split 0 0x0 0 7 (176538294099918) box34500_15_gram24 box34500_15_gram27
private theorem box34500_15_gram23_checked : box34500_15_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram23_run box34500_15_gram23_left_eq box34500_15_gram23_right_eq box34500_15_gram24_checked box34500_15_gram27_checked

def box34500_15_gram19 : Tree 11 := .split 1 0x7320 4 7 (-151981013213558) box34500_15_gram20 box34500_15_gram23
private theorem box34500_15_gram19_checked : box34500_15_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram19_run box34500_15_gram19_left_eq box34500_15_gram19_right_eq box34500_15_gram20_checked box34500_15_gram23_checked

def box34500_15_gram11 : Tree 11 := .split 0 0x0 0 7 (151981013213558) box34500_15_gram12 box34500_15_gram19
private theorem box34500_15_gram11_checked : box34500_15_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram11_run box34500_15_gram11_left_eq box34500_15_gram11_right_eq box34500_15_gram12_checked box34500_15_gram19_checked

private theorem box34500_15_gram36_run : box34500_15_gram10_right.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram10_right :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram10_right

private def box34500_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram10_right 0 0 0 7 (151981013213558) false).map Grid.toRows)
private def box34500_15_gram36_left : Option (Grid 11) := box34500_15_gram36_leftRows.map Grid.ofRows
private theorem box34500_15_gram36_left_eq : splitChild? row34500Orientation.signs box34500_15_gram10_right 0 0 0 7 (151981013213558) false = box34500_15_gram36_left := by decide +kernel

private def box34500_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram10_right 0 0 0 7 (151981013213558) true).map Grid.toRows)
private def box34500_15_gram36_right : Option (Grid 11) := box34500_15_gram36_rightRows.map Grid.ofRows
private theorem box34500_15_gram36_right_eq : splitChild? row34500Orientation.signs box34500_15_gram10_right 0 0 0 7 (151981013213558) true = box34500_15_gram36_right := by decide +kernel

private def box34500_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram36_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_15_gram37_run0 : Option (Grid 11) := box34500_15_gram37_run0Rows.map Grid.ofRows
private theorem box34500_15_gram37_run0_eq : (box34500_15_gram36_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_15_gram37_run0 := by decide +kernel

private theorem box34500_15_gram37_run : box34500_15_gram36_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_15_gram37_run0 :=
  box34500_15_gram37_run0_eq

private def box34500_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram37_run0 0 0 4 7 (-53751889668118) false).map Grid.toRows)
private def box34500_15_gram37_left : Option (Grid 11) := box34500_15_gram37_leftRows.map Grid.ofRows
private theorem box34500_15_gram37_left_eq : splitChild? row34500Orientation.signs box34500_15_gram37_run0 0 0 4 7 (-53751889668118) false = box34500_15_gram37_left := by decide +kernel

private def box34500_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram37_run0 0 0 4 7 (-53751889668118) true).map Grid.toRows)
private def box34500_15_gram37_right : Option (Grid 11) := box34500_15_gram37_rightRows.map Grid.ofRows
private theorem box34500_15_gram37_right_eq : splitChild? row34500Orientation.signs box34500_15_gram37_run0 0 0 4 7 (-53751889668118) true = box34500_15_gram37_right := by decide +kernel

private theorem box34500_15_gram38_run : box34500_15_gram37_left.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram37_left :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram37_left

private def box34500_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram37_left 0 0 0 7 (127423732327198) false).map Grid.toRows)
private def box34500_15_gram38_left : Option (Grid 11) := box34500_15_gram38_leftRows.map Grid.ofRows
private theorem box34500_15_gram38_left_eq : splitChild? row34500Orientation.signs box34500_15_gram37_left 0 0 0 7 (127423732327198) false = box34500_15_gram38_left := by decide +kernel

private def box34500_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram37_left 0 0 0 7 (127423732327198) true).map Grid.toRows)
private def box34500_15_gram38_right : Option (Grid 11) := box34500_15_gram38_rightRows.map Grid.ofRows
private theorem box34500_15_gram38_right_eq : splitChild? row34500Orientation.signs box34500_15_gram37_left 0 0 0 7 (127423732327198) true = box34500_15_gram38_right := by decide +kernel

private def box34500_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram38_left.bind (run row34500Orientation.signs 5 0x70949074907292744270))).map Grid.toRows)
private def box34500_15_gram39_run0 : Option (Grid 11) := box34500_15_gram39_run0Rows.map Grid.ofRows
private theorem box34500_15_gram39_run0_eq : (box34500_15_gram38_left.bind (run row34500Orientation.signs 5 0x70949074907292744270)) = box34500_15_gram39_run0 := by decide +kernel

private theorem box34500_15_gram39_run : box34500_15_gram38_left.bind (run row34500Orientation.signs 5 0x70949074907292744270) = box34500_15_gram39_run0 :=
  box34500_15_gram39_run0_eq

def box34500_15_gram39 : Tree 11 := .close 5 0x70949074907292744270
private theorem box34500_15_gram39_checked : box34500_15_gram39.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram39_run (by decide +kernel)

private def box34500_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram38_right.bind (run row34500Orientation.signs 3 0x907292744270))).map Grid.toRows)
private def box34500_15_gram40_run0 : Option (Grid 11) := box34500_15_gram40_run0Rows.map Grid.ofRows
private theorem box34500_15_gram40_run0_eq : (box34500_15_gram38_right.bind (run row34500Orientation.signs 3 0x907292744270)) = box34500_15_gram40_run0 := by decide +kernel

private theorem box34500_15_gram40_run : box34500_15_gram38_right.bind (run row34500Orientation.signs 3 0x907292744270) = box34500_15_gram40_run0 :=
  box34500_15_gram40_run0_eq

private def box34500_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram40_run0 0 0 4 7 (-78309170554478) false).map Grid.toRows)
private def box34500_15_gram40_left : Option (Grid 11) := box34500_15_gram40_leftRows.map Grid.ofRows
private theorem box34500_15_gram40_left_eq : splitChild? row34500Orientation.signs box34500_15_gram40_run0 0 0 4 7 (-78309170554478) false = box34500_15_gram40_left := by decide +kernel

private def box34500_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram40_run0 0 0 4 7 (-78309170554478) true).map Grid.toRows)
private def box34500_15_gram40_right : Option (Grid 11) := box34500_15_gram40_rightRows.map Grid.ofRows
private theorem box34500_15_gram40_right_eq : splitChild? row34500Orientation.signs box34500_15_gram40_run0 0 0 4 7 (-78309170554478) true = box34500_15_gram40_right := by decide +kernel

private def box34500_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram40_left.bind (run row34500Orientation.signs 1 0x9074))).map Grid.toRows)
private def box34500_15_gram41_run0 : Option (Grid 11) := box34500_15_gram41_run0Rows.map Grid.ofRows
private theorem box34500_15_gram41_run0_eq : (box34500_15_gram40_left.bind (run row34500Orientation.signs 1 0x9074)) = box34500_15_gram41_run0 := by decide +kernel

private theorem box34500_15_gram41_run : box34500_15_gram40_left.bind (run row34500Orientation.signs 1 0x9074) = box34500_15_gram41_run0 :=
  box34500_15_gram41_run0_eq

def box34500_15_gram41 : Tree 11 := .close 1 0x9074
private theorem box34500_15_gram41_checked : box34500_15_gram41.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram41_run (by decide +kernel)

private def box34500_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram40_right.bind (run row34500Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box34500_15_gram42_run0 : Option (Grid 11) := box34500_15_gram42_run0Rows.map Grid.ofRows
private theorem box34500_15_gram42_run0_eq : (box34500_15_gram40_right.bind (run row34500Orientation.signs 2 0x70949074)) = box34500_15_gram42_run0 := by decide +kernel

private theorem box34500_15_gram42_run : box34500_15_gram40_right.bind (run row34500Orientation.signs 2 0x70949074) = box34500_15_gram42_run0 :=
  box34500_15_gram42_run0_eq

def box34500_15_gram42 : Tree 11 := .close 2 0x70949074
private theorem box34500_15_gram42_checked : box34500_15_gram42.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram42_run (by decide +kernel)

def box34500_15_gram40 : Tree 11 := .split 3 0x907292744270 4 7 (-78309170554478) box34500_15_gram41 box34500_15_gram42
private theorem box34500_15_gram40_checked : box34500_15_gram40.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram40_run box34500_15_gram40_left_eq box34500_15_gram40_right_eq box34500_15_gram41_checked box34500_15_gram42_checked

def box34500_15_gram38 : Tree 11 := .split 0 0x0 0 7 (127423732327198) box34500_15_gram39 box34500_15_gram40
private theorem box34500_15_gram38_checked : box34500_15_gram38.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram38_run box34500_15_gram38_left_eq box34500_15_gram38_right_eq box34500_15_gram39_checked box34500_15_gram40_checked

private def box34500_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram37_right.bind (run row34500Orientation.signs 8 0x549190419140913080439072804192748471734142707140))).map Grid.toRows)
private def box34500_15_gram43_run0 : Option (Grid 11) := box34500_15_gram43_run0Rows.map Grid.ofRows
private theorem box34500_15_gram43_run0_eq : (box34500_15_gram37_right.bind (run row34500Orientation.signs 8 0x549190419140913080439072804192748471734142707140)) = box34500_15_gram43_run0 := by decide +kernel

private def box34500_15_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram43_run0.bind (run row34500Orientation.signs 4 0x5491904191409130))).map Grid.toRows)
private def box34500_15_gram43_run8 : Option (Grid 11) := box34500_15_gram43_run8Rows.map Grid.ofRows
private theorem box34500_15_gram43_run8_eq : (box34500_15_gram43_run0.bind (run row34500Orientation.signs 4 0x5491904191409130)) = box34500_15_gram43_run8 := by decide +kernel

private theorem box34500_15_gram43_run : box34500_15_gram37_right.bind (run row34500Orientation.signs 12 0x549190419140913080439072804192748471734142707140) = box34500_15_gram43_run8 :=
  run_from_eq row34500Orientation.signs 8 4 0x549190419140913080439072804192748471734142707140 box34500_15_gram43_run0_eq (box34500_15_gram43_run8_eq)

private def box34500_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram43_run8 0 0 0 7 (127423732327198) false).map Grid.toRows)
private def box34500_15_gram43_left : Option (Grid 11) := box34500_15_gram43_leftRows.map Grid.ofRows
private theorem box34500_15_gram43_left_eq : splitChild? row34500Orientation.signs box34500_15_gram43_run8 0 0 0 7 (127423732327198) false = box34500_15_gram43_left := by decide +kernel

private def box34500_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram43_run8 0 0 0 7 (127423732327198) true).map Grid.toRows)
private def box34500_15_gram43_right : Option (Grid 11) := box34500_15_gram43_rightRows.map Grid.ofRows
private theorem box34500_15_gram43_right_eq : splitChild? row34500Orientation.signs box34500_15_gram43_run8 0 0 0 7 (127423732327198) true = box34500_15_gram43_right := by decide +kernel

private def box34500_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram43_left.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a1659674657461746074549380935093827150416021749021809870927082709340914071407620617460748093907276216021749021809870827093409230804390728470327073407140))).map Grid.toRows)
private def box34500_15_gram44_run0 : Option (Grid 11) := box34500_15_gram44_run0Rows.map Grid.ofRows
private theorem box34500_15_gram44_run0_eq : (box34500_15_gram43_left.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a1659674657461746074549380935093827150416021749021809870927082709340914071407620617460748093907276216021749021809870827093409230804390728470327073407140)) = box34500_15_gram44_run0 := by decide +kernel

private def box34500_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run0.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a16596746574617460745493809350938271504160217490218098709270827093409140714076206174607480939072762160217490218098708270))).map Grid.toRows)
private def box34500_15_gram44_run8 : Option (Grid 11) := box34500_15_gram44_run8Rows.map Grid.ofRows
private theorem box34500_15_gram44_run8_eq : (box34500_15_gram44_run0.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a16596746574617460745493809350938271504160217490218098709270827093409140714076206174607480939072762160217490218098708270)) = box34500_15_gram44_run8 := by decide +kernel

private def box34500_15_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run8.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a165967465746174607454938093509382715041602174902180987092708270934091407140762061746074))).map Grid.toRows)
private def box34500_15_gram44_run16 : Option (Grid 11) := box34500_15_gram44_run16Rows.map Grid.ofRows
private theorem box34500_15_gram44_run16_eq : (box34500_15_gram44_run8.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a165967465746174607454938093509382715041602174902180987092708270934091407140762061746074)) = box34500_15_gram44_run16 := by decide +kernel

private def box34500_15_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run16.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a1659674657461746074549380935093827150416021749021809870))).map Grid.toRows)
private def box34500_15_gram44_run24 : Option (Grid 11) := box34500_15_gram44_run24Rows.map Grid.ofRows
private theorem box34500_15_gram44_run24_eq : (box34500_15_gram44_run16.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a1659674657461746074549380935093827150416021749021809870)) = box34500_15_gram44_run24 := by decide +kernel

private def box34500_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run24.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a16596746574617460745493))).map Grid.toRows)
private def box34500_15_gram44_run32 : Option (Grid 11) := box34500_15_gram44_run32Rows.map Grid.ofRows
private theorem box34500_15_gram44_run32_eq : (box34500_15_gram44_run24.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a16596746574617460745493)) = box34500_15_gram44_run32 := by decide +kernel

private def box34500_15_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run32.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a7615341504176216321602121809870327096407540734063407140))).map Grid.toRows)
private def box34500_15_gram44_run40 : Option (Grid 11) := box34500_15_gram44_run40Rows.map Grid.ofRows
private theorem box34500_15_gram44_run40_eq : (box34500_15_gram44_run32.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a7615341504176216321602121809870327096407540734063407140)) = box34500_15_gram44_run40 := by decide +kernel

private def box34500_15_gram44_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run40.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a76153415041762163216021))).map Grid.toRows)
private def box34500_15_gram44_run48 : Option (Grid 11) := box34500_15_gram44_run48Rows.map Grid.ofRows
private theorem box34500_15_gram44_run48_eq : (box34500_15_gram44_run40.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a76153415041762163216021)) = box34500_15_gram44_run48 := by decide +kernel

private def box34500_15_gram44_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run48.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a16561746074659354935293))).map Grid.toRows)
private def box34500_15_gram44_run56 : Option (Grid 11) := box34500_15_gram44_run56Rows.map Grid.ofRows
private theorem box34500_15_gram44_run56_eq : (box34500_15_gram44_run48.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a16561746074659354935293)) = box34500_15_gram44_run56 := by decide +kernel

private def box34500_15_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run56.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a261534121809640634054103210))).map Grid.toRows)
private def box34500_15_gram44_run64 : Option (Grid 11) := box34500_15_gram44_run64Rows.map Grid.ofRows
private theorem box34500_15_gram44_run64_eq : (box34500_15_gram44_run56.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a2818271a261534121809640634054103210)) = box34500_15_gram44_run64 := by decide +kernel

private def box34500_15_gram44_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram44_run64.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a281))).map Grid.toRows)
private def box34500_15_gram44_run72 : Option (Grid 11) := box34500_15_gram44_run72Rows.map Grid.ofRows
private theorem box34500_15_gram44_run72_eq : (box34500_15_gram44_run64.bind (run row34500Orientation.signs 8 0xa195a963a953a382a182a3528132a281)) = box34500_15_gram44_run72 := by decide +kernel

private theorem box34500_15_gram44_run : box34500_15_gram43_left.bind (run row34500Orientation.signs 80 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a1659674657461746074549380935093827150416021749021809870927082709340914071407620617460748093907276216021749021809870827093409230804390728470327073407140) = box34500_15_gram44_run72 :=
  run_from_eq row34500Orientation.signs 8 72 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a1659674657461746074549380935093827150416021749021809870927082709340914071407620617460748093907276216021749021809870827093409230804390728470327073407140 box34500_15_gram44_run0_eq (run_from_eq row34500Orientation.signs 8 64 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a16596746574617460745493809350938271504160217490218098709270827093409140714076206174607480939072762160217490218098708270 box34500_15_gram44_run8_eq (run_from_eq row34500Orientation.signs 8 56 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a165967465746174607454938093509382715041602174902180987092708270934091407140762061746074 box34500_15_gram44_run16_eq (run_from_eq row34500Orientation.signs 8 48 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a1659674657461746074549380935093827150416021749021809870 box34500_15_gram44_run24_eq (run_from_eq row34500Orientation.signs 8 40 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a16596746574617460745493 box34500_15_gram44_run32_eq (run_from_eq row34500Orientation.signs 8 32 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a7615341504176216321602121809870327096407540734063407140 box34500_15_gram44_run40_eq (run_from_eq row34500Orientation.signs 8 24 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a76153415041762163216021 box34500_15_gram44_run48_eq (run_from_eq row34500Orientation.signs 8 16 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a16561746074659354935293 box34500_15_gram44_run56_eq (run_from_eq row34500Orientation.signs 8 8 0xa195a963a953a382a182a3528132a2818271a261534121809640634054103210 box34500_15_gram44_run64_eq (box34500_15_gram44_run72_eq)))))))))

def box34500_15_gram44 : Tree 11 := .close 80 0xa195a963a953a382a182a3528132a2818271a2615341218096406340541032105297a387a1656174607465935493529380938271a761534150417621632160212180987032709640754073406340714054103210a1659674657461746074549380935093827150416021749021809870927082709340914071407620617460748093907276216021749021809870827093409230804390728470327073407140
private theorem box34500_15_gram44_checked : box34500_15_gram44.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram44_run (by decide +kernel)

private def box34500_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram43_right.bind (run row34500Orientation.signs 8 0x65a861745493509386715341504176218521218093405410321061745493529350939072827150417621218092709340907282712180927092748043847182704270327073407140))).map Grid.toRows)
private def box34500_15_gram45_run0 : Option (Grid 11) := box34500_15_gram45_run0Rows.map Grid.ofRows
private theorem box34500_15_gram45_run0_eq : (box34500_15_gram43_right.bind (run row34500Orientation.signs 8 0x65a861745493509386715341504176218521218093405410321061745493529350939072827150417621218092709340907282712180927092748043847182704270327073407140)) = box34500_15_gram45_run0 := by decide +kernel

private def box34500_15_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram45_run0.bind (run row34500Orientation.signs 8 0x65a8617454935093867153415041762185212180934054103210617454935293509390728271504176212180927093409072827121809270))).map Grid.toRows)
private def box34500_15_gram45_run8 : Option (Grid 11) := box34500_15_gram45_run8Rows.map Grid.ofRows
private theorem box34500_15_gram45_run8_eq : (box34500_15_gram45_run0.bind (run row34500Orientation.signs 8 0x65a8617454935093867153415041762185212180934054103210617454935293509390728271504176212180927093409072827121809270)) = box34500_15_gram45_run8 := by decide +kernel

private def box34500_15_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram45_run8.bind (run row34500Orientation.signs 8 0x65a86174549350938671534150417621852121809340541032106174549352935093907282715041))).map Grid.toRows)
private def box34500_15_gram45_run16 : Option (Grid 11) := box34500_15_gram45_run16Rows.map Grid.ofRows
private theorem box34500_15_gram45_run16_eq : (box34500_15_gram45_run8.bind (run row34500Orientation.signs 8 0x65a86174549350938671534150417621852121809340541032106174549352935093907282715041)) = box34500_15_gram45_run16 := by decide +kernel

private def box34500_15_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram45_run16.bind (run row34500Orientation.signs 8 0x65a861745493509386715341504176218521218093405410))).map Grid.toRows)
private def box34500_15_gram45_run24 : Option (Grid 11) := box34500_15_gram45_run24Rows.map Grid.ofRows
private theorem box34500_15_gram45_run24_eq : (box34500_15_gram45_run16.bind (run row34500Orientation.signs 8 0x65a861745493509386715341504176218521218093405410)) = box34500_15_gram45_run24 := by decide +kernel

private def box34500_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram45_run24.bind (run row34500Orientation.signs 4 0x65a8617454935093))).map Grid.toRows)
private def box34500_15_gram45_run32 : Option (Grid 11) := box34500_15_gram45_run32Rows.map Grid.ofRows
private theorem box34500_15_gram45_run32_eq : (box34500_15_gram45_run24.bind (run row34500Orientation.signs 4 0x65a8617454935093)) = box34500_15_gram45_run32 := by decide +kernel

private theorem box34500_15_gram45_run : box34500_15_gram43_right.bind (run row34500Orientation.signs 36 0x65a861745493509386715341504176218521218093405410321061745493529350939072827150417621218092709340907282712180927092748043847182704270327073407140) = box34500_15_gram45_run32 :=
  run_from_eq row34500Orientation.signs 8 28 0x65a861745493509386715341504176218521218093405410321061745493529350939072827150417621218092709340907282712180927092748043847182704270327073407140 box34500_15_gram45_run0_eq (run_from_eq row34500Orientation.signs 8 20 0x65a8617454935093867153415041762185212180934054103210617454935293509390728271504176212180927093409072827121809270 box34500_15_gram45_run8_eq (run_from_eq row34500Orientation.signs 8 12 0x65a86174549350938671534150417621852121809340541032106174549352935093907282715041 box34500_15_gram45_run16_eq (run_from_eq row34500Orientation.signs 8 4 0x65a861745493509386715341504176218521218093405410 box34500_15_gram45_run24_eq (box34500_15_gram45_run32_eq))))

private def box34500_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram45_run32 0 0 4 7 (-29194608781758) false).map Grid.toRows)
private def box34500_15_gram45_left : Option (Grid 11) := box34500_15_gram45_leftRows.map Grid.ofRows
private theorem box34500_15_gram45_left_eq : splitChild? row34500Orientation.signs box34500_15_gram45_run32 0 0 4 7 (-29194608781758) false = box34500_15_gram45_left := by decide +kernel

private def box34500_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram45_run32 0 0 4 7 (-29194608781758) true).map Grid.toRows)
private def box34500_15_gram45_right : Option (Grid 11) := box34500_15_gram45_rightRows.map Grid.ofRows
private theorem box34500_15_gram45_right_eq : splitChild? row34500Orientation.signs box34500_15_gram45_run32 0 0 4 7 (-29194608781758) true = box34500_15_gram45_right := by decide +kernel

private def box34500_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram45_left.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074854381438043867184718271a761534150417621632160213270734071405410))).map Grid.toRows)
private def box34500_15_gram46_run0 : Option (Grid 11) := box34500_15_gram46_run0Rows.map Grid.ofRows
private theorem box34500_15_gram46_run0_eq : (box34500_15_gram45_left.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074854381438043867184718271a761534150417621632160213270734071405410)) = box34500_15_gram46_run0 := by decide +kernel

private def box34500_15_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram46_run0.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074854381438043867184718271a7615341))).map Grid.toRows)
private def box34500_15_gram46_run8 : Option (Grid 11) := box34500_15_gram46_run8Rows.map Grid.ofRows
private theorem box34500_15_gram46_run8_eq : (box34500_15_gram46_run0.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074854381438043867184718271a7615341)) = box34500_15_gram46_run8 := by decide +kernel

private def box34500_15_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram46_run8.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074))).map Grid.toRows)
private def box34500_15_gram46_run16 : Option (Grid 11) := box34500_15_gram46_run16Rows.map Grid.ofRows
private theorem box34500_15_gram46_run16_eq : (box34500_15_gram46_run8.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074)) = box34500_15_gram46_run16 := by decide +kernel

private def box34500_15_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram46_run16.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340))).map Grid.toRows)
private def box34500_15_gram46_run24 : Option (Grid 11) := box34500_15_gram46_run24Rows.map Grid.ofRows
private theorem box34500_15_gram46_run24_eq : (box34500_15_gram46_run16.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340)) = box34500_15_gram46_run24 := by decide +kernel

private def box34500_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram46_run24.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491))).map Grid.toRows)
private def box34500_15_gram46_run32 : Option (Grid 11) := box34500_15_gram46_run32Rows.map Grid.ofRows
private theorem box34500_15_gram46_run32_eq : (box34500_15_gram46_run24.bind (run row34500Orientation.signs 8 0x91656594967496a365a3a953a3825491)) = box34500_15_gram46_run32 := by decide +kernel

private theorem box34500_15_gram46_run : box34500_15_gram45_left.bind (run row34500Orientation.signs 40 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074854381438043867184718271a761534150417621632160213270734071405410) = box34500_15_gram46_run32 :=
  run_from_eq row34500Orientation.signs 8 32 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074854381438043867184718271a761534150417621632160213270734071405410 box34500_15_gram46_run0_eq (run_from_eq row34500Orientation.signs 8 24 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074854381438043867184718271a7615341 box34500_15_gram46_run8_eq (run_from_eq row34500Orientation.signs 8 16 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074 box34500_15_gram46_run16_eq (run_from_eq row34500Orientation.signs 8 8 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340 box34500_15_gram46_run24_eq (box34500_15_gram46_run32_eq))))

def box34500_15_gram46 : Tree 11 := .close 40 0x91656594967496a365a3a953a3825491a2818271a26153417621549021806340914065a8a387a1657194617490746074854381438043867184718271a761534150417621632160213270734071405410
private theorem box34500_15_gram46_checked : box34500_15_gram46.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram46_run (by decide +kernel)

private def box34500_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram45_right.bind (run row34500Orientation.signs 8 0xa165617465a3a382a182a2818271a26176216521632121806340a387a1656174607452938143804384718271a76153417621327073407140))).map Grid.toRows)
private def box34500_15_gram47_run0 : Option (Grid 11) := box34500_15_gram47_run0Rows.map Grid.ofRows
private theorem box34500_15_gram47_run0_eq : (box34500_15_gram45_right.bind (run row34500Orientation.signs 8 0xa165617465a3a382a182a2818271a26176216521632121806340a387a1656174607452938143804384718271a76153417621327073407140)) = box34500_15_gram47_run0 := by decide +kernel

private def box34500_15_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram47_run0.bind (run row34500Orientation.signs 8 0xa165617465a3a382a182a2818271a26176216521632121806340a387a16561746074529381438043))).map Grid.toRows)
private def box34500_15_gram47_run8 : Option (Grid 11) := box34500_15_gram47_run8Rows.map Grid.ofRows
private theorem box34500_15_gram47_run8_eq : (box34500_15_gram47_run0.bind (run row34500Orientation.signs 8 0xa165617465a3a382a182a2818271a26176216521632121806340a387a16561746074529381438043)) = box34500_15_gram47_run8 := by decide +kernel

private def box34500_15_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram47_run8.bind (run row34500Orientation.signs 8 0xa165617465a3a382a182a2818271a2617621652163212180))).map Grid.toRows)
private def box34500_15_gram47_run16 : Option (Grid 11) := box34500_15_gram47_run16Rows.map Grid.ofRows
private theorem box34500_15_gram47_run16_eq : (box34500_15_gram47_run8.bind (run row34500Orientation.signs 8 0xa165617465a3a382a182a2818271a2617621652163212180)) = box34500_15_gram47_run16 := by decide +kernel

private def box34500_15_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram47_run16.bind (run row34500Orientation.signs 4 0xa165617465a3a382))).map Grid.toRows)
private def box34500_15_gram47_run24 : Option (Grid 11) := box34500_15_gram47_run24Rows.map Grid.ofRows
private theorem box34500_15_gram47_run24_eq : (box34500_15_gram47_run16.bind (run row34500Orientation.signs 4 0xa165617465a3a382)) = box34500_15_gram47_run24 := by decide +kernel

private theorem box34500_15_gram47_run : box34500_15_gram45_right.bind (run row34500Orientation.signs 28 0xa165617465a3a382a182a2818271a26176216521632121806340a387a1656174607452938143804384718271a76153417621327073407140) = box34500_15_gram47_run24 :=
  run_from_eq row34500Orientation.signs 8 20 0xa165617465a3a382a182a2818271a26176216521632121806340a387a1656174607452938143804384718271a76153417621327073407140 box34500_15_gram47_run0_eq (run_from_eq row34500Orientation.signs 8 12 0xa165617465a3a382a182a2818271a26176216521632121806340a387a16561746074529381438043 box34500_15_gram47_run8_eq (run_from_eq row34500Orientation.signs 8 4 0xa165617465a3a382a182a2818271a2617621652163212180 box34500_15_gram47_run16_eq (box34500_15_gram47_run24_eq)))

def box34500_15_gram47 : Tree 11 := .close 28 0xa165617465a3a382a182a2818271a26176216521632121806340a387a1656174607452938143804384718271a76153417621327073407140
private theorem box34500_15_gram47_checked : box34500_15_gram47.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram47_run (by decide +kernel)

def box34500_15_gram45 : Tree 11 := .split 36 0x65a861745493509386715341504176218521218093405410321061745493529350939072827150417621218092709340907282712180927092748043847182704270327073407140 4 7 (-29194608781758) box34500_15_gram46 box34500_15_gram47
private theorem box34500_15_gram45_checked : box34500_15_gram45.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram45_run box34500_15_gram45_left_eq box34500_15_gram45_right_eq box34500_15_gram46_checked box34500_15_gram47_checked

def box34500_15_gram43 : Tree 11 := .split 12 0x549190419140913080439072804192748471734142707140 0 7 (127423732327198) box34500_15_gram44 box34500_15_gram45
private theorem box34500_15_gram43_checked : box34500_15_gram43.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram43_run box34500_15_gram43_left_eq box34500_15_gram43_right_eq box34500_15_gram44_checked box34500_15_gram45_checked

def box34500_15_gram37 : Tree 11 := .split 1 0x7130 4 7 (-53751889668118) box34500_15_gram38 box34500_15_gram43
private theorem box34500_15_gram37_checked : box34500_15_gram37.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram37_run box34500_15_gram37_left_eq box34500_15_gram37_right_eq box34500_15_gram38_checked box34500_15_gram43_checked

private def box34500_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram36_right.bind (run row34500Orientation.signs 1 0x7320))).map Grid.toRows)
private def box34500_15_gram48_run0 : Option (Grid 11) := box34500_15_gram48_run0Rows.map Grid.ofRows
private theorem box34500_15_gram48_run0_eq : (box34500_15_gram36_right.bind (run row34500Orientation.signs 1 0x7320)) = box34500_15_gram48_run0 := by decide +kernel

private theorem box34500_15_gram48_run : box34500_15_gram36_right.bind (run row34500Orientation.signs 1 0x7320) = box34500_15_gram48_run0 :=
  box34500_15_gram48_run0_eq

private def box34500_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram48_run0 0 0 4 7 (-53751889668118) false).map Grid.toRows)
private def box34500_15_gram48_left : Option (Grid 11) := box34500_15_gram48_leftRows.map Grid.ofRows
private theorem box34500_15_gram48_left_eq : splitChild? row34500Orientation.signs box34500_15_gram48_run0 0 0 4 7 (-53751889668118) false = box34500_15_gram48_left := by decide +kernel

private def box34500_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram48_run0 0 0 4 7 (-53751889668118) true).map Grid.toRows)
private def box34500_15_gram48_right : Option (Grid 11) := box34500_15_gram48_rightRows.map Grid.ofRows
private theorem box34500_15_gram48_right_eq : splitChild? row34500Orientation.signs box34500_15_gram48_run0 0 0 4 7 (-53751889668118) true = box34500_15_gram48_right := by decide +kernel

private theorem box34500_15_gram49_run : box34500_15_gram48_left.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram48_left :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram48_left

private def box34500_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram48_left 0 0 0 7 (176538294099918) false).map Grid.toRows)
private def box34500_15_gram49_left : Option (Grid 11) := box34500_15_gram49_leftRows.map Grid.ofRows
private theorem box34500_15_gram49_left_eq : splitChild? row34500Orientation.signs box34500_15_gram48_left 0 0 0 7 (176538294099918) false = box34500_15_gram49_left := by decide +kernel

private def box34500_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram48_left 0 0 0 7 (176538294099918) true).map Grid.toRows)
private def box34500_15_gram49_right : Option (Grid 11) := box34500_15_gram49_rightRows.map Grid.ofRows
private theorem box34500_15_gram49_right_eq : splitChild? row34500Orientation.signs box34500_15_gram48_left 0 0 0 7 (176538294099918) true = box34500_15_gram49_right := by decide +kernel

private def box34500_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram49_left.bind (run row34500Orientation.signs 4 0x2130327073407130))).map Grid.toRows)
private def box34500_15_gram50_run0 : Option (Grid 11) := box34500_15_gram50_run0Rows.map Grid.ofRows
private theorem box34500_15_gram50_run0_eq : (box34500_15_gram49_left.bind (run row34500Orientation.signs 4 0x2130327073407130)) = box34500_15_gram50_run0 := by decide +kernel

private theorem box34500_15_gram50_run : box34500_15_gram49_left.bind (run row34500Orientation.signs 4 0x2130327073407130) = box34500_15_gram50_run0 :=
  box34500_15_gram50_run0_eq

private def box34500_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram50_run0 0 0 4 7 (-78309170554478) false).map Grid.toRows)
private def box34500_15_gram50_left : Option (Grid 11) := box34500_15_gram50_leftRows.map Grid.ofRows
private theorem box34500_15_gram50_left_eq : splitChild? row34500Orientation.signs box34500_15_gram50_run0 0 0 4 7 (-78309170554478) false = box34500_15_gram50_left := by decide +kernel

private def box34500_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram50_run0 0 0 4 7 (-78309170554478) true).map Grid.toRows)
private def box34500_15_gram50_right : Option (Grid 11) := box34500_15_gram50_rightRows.map Grid.ofRows
private theorem box34500_15_gram50_right_eq : splitChild? row34500Orientation.signs box34500_15_gram50_run0 0 0 4 7 (-78309170554478) true = box34500_15_gram50_right := by decide +kernel

private def box34500_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram50_left.bind (run row34500Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box34500_15_gram51_run0 : Option (Grid 11) := box34500_15_gram51_run0Rows.map Grid.ofRows
private theorem box34500_15_gram51_run0_eq : (box34500_15_gram50_left.bind (run row34500Orientation.signs 5 0x40979074907292744270)) = box34500_15_gram51_run0 := by decide +kernel

private theorem box34500_15_gram51_run : box34500_15_gram50_left.bind (run row34500Orientation.signs 5 0x40979074907292744270) = box34500_15_gram51_run0 :=
  box34500_15_gram51_run0_eq

def box34500_15_gram51 : Tree 11 := .close 5 0x40979074907292744270
private theorem box34500_15_gram51_checked : box34500_15_gram51.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram51_run (by decide +kernel)

private def box34500_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram50_right.bind (run row34500Orientation.signs 8 0x965165a885a686a596746574854386718471754153417621218065a87594617454938543814380435491867184717621218093409140719461749074907282719041762121809176967492746174804376428471827142707140))).map Grid.toRows)
private def box34500_15_gram52_run0 : Option (Grid 11) := box34500_15_gram52_run0Rows.map Grid.ofRows
private theorem box34500_15_gram52_run0_eq : (box34500_15_gram50_right.bind (run row34500Orientation.signs 8 0x965165a885a686a596746574854386718471754153417621218065a87594617454938543814380435491867184717621218093409140719461749074907282719041762121809176967492746174804376428471827142707140)) = box34500_15_gram52_run0 := by decide +kernel

private def box34500_15_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram52_run0.bind (run row34500Orientation.signs 8 0x965165a885a686a596746574854386718471754153417621218065a875946174549385438143804354918671847176212180934091407194617490749072827190417621218091769674))).map Grid.toRows)
private def box34500_15_gram52_run8 : Option (Grid 11) := box34500_15_gram52_run8Rows.map Grid.ofRows
private theorem box34500_15_gram52_run8_eq : (box34500_15_gram52_run0.bind (run row34500Orientation.signs 8 0x965165a885a686a596746574854386718471754153417621218065a875946174549385438143804354918671847176212180934091407194617490749072827190417621218091769674)) = box34500_15_gram52_run8 := by decide +kernel

private def box34500_15_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram52_run8.bind (run row34500Orientation.signs 8 0x965165a885a686a596746574854386718471754153417621218065a8759461745493854381438043549186718471762121809340914071946174))).map Grid.toRows)
private def box34500_15_gram52_run16 : Option (Grid 11) := box34500_15_gram52_run16Rows.map Grid.ofRows
private theorem box34500_15_gram52_run16_eq : (box34500_15_gram52_run8.bind (run row34500Orientation.signs 8 0x965165a885a686a596746574854386718471754153417621218065a8759461745493854381438043549186718471762121809340914071946174)) = box34500_15_gram52_run16 := by decide +kernel

private def box34500_15_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram52_run16.bind (run row34500Orientation.signs 8 0x965165a885a686a596746574854386718471754153417621218065a87594617454938543814380435491))).map Grid.toRows)
private def box34500_15_gram52_run24 : Option (Grid 11) := box34500_15_gram52_run24Rows.map Grid.ofRows
private theorem box34500_15_gram52_run24_eq : (box34500_15_gram52_run16.bind (run row34500Orientation.signs 8 0x965165a885a686a596746574854386718471754153417621218065a87594617454938543814380435491)) = box34500_15_gram52_run24 := by decide +kernel

private def box34500_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram52_run24.bind (run row34500Orientation.signs 8 0x965165a885a686a5967465748543867184717541534176212180))).map Grid.toRows)
private def box34500_15_gram52_run32 : Option (Grid 11) := box34500_15_gram52_run32Rows.map Grid.ofRows
private theorem box34500_15_gram52_run32_eq : (box34500_15_gram52_run24.bind (run row34500Orientation.signs 8 0x965165a885a686a5967465748543867184717541534176212180)) = box34500_15_gram52_run32 := by decide +kernel

private def box34500_15_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram52_run32.bind (run row34500Orientation.signs 5 0x965165a885a686a59674))).map Grid.toRows)
private def box34500_15_gram52_run40 : Option (Grid 11) := box34500_15_gram52_run40Rows.map Grid.ofRows
private theorem box34500_15_gram52_run40_eq : (box34500_15_gram52_run32.bind (run row34500Orientation.signs 5 0x965165a885a686a59674)) = box34500_15_gram52_run40 := by decide +kernel

private theorem box34500_15_gram52_run : box34500_15_gram50_right.bind (run row34500Orientation.signs 45 0x965165a885a686a596746574854386718471754153417621218065a87594617454938543814380435491867184717621218093409140719461749074907282719041762121809176967492746174804376428471827142707140) = box34500_15_gram52_run40 :=
  run_from_eq row34500Orientation.signs 8 37 0x965165a885a686a596746574854386718471754153417621218065a87594617454938543814380435491867184717621218093409140719461749074907282719041762121809176967492746174804376428471827142707140 box34500_15_gram52_run0_eq (run_from_eq row34500Orientation.signs 8 29 0x965165a885a686a596746574854386718471754153417621218065a875946174549385438143804354918671847176212180934091407194617490749072827190417621218091769674 box34500_15_gram52_run8_eq (run_from_eq row34500Orientation.signs 8 21 0x965165a885a686a596746574854386718471754153417621218065a8759461745493854381438043549186718471762121809340914071946174 box34500_15_gram52_run16_eq (run_from_eq row34500Orientation.signs 8 13 0x965165a885a686a596746574854386718471754153417621218065a87594617454938543814380435491 box34500_15_gram52_run24_eq (run_from_eq row34500Orientation.signs 8 5 0x965165a885a686a5967465748543867184717541534176212180 box34500_15_gram52_run32_eq (box34500_15_gram52_run40_eq)))))

def box34500_15_gram52 : Tree 11 := .close 45 0x965165a885a686a596746574854386718471754153417621218065a87594617454938543814380435491867184717621218093409140719461749074907282719041762121809176967492746174804376428471827142707140
private theorem box34500_15_gram52_checked : box34500_15_gram52.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram52_run (by decide +kernel)

def box34500_15_gram50 : Tree 11 := .split 4 0x2130327073407130 4 7 (-78309170554478) box34500_15_gram51 box34500_15_gram52
private theorem box34500_15_gram50_checked : box34500_15_gram50.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram50_run box34500_15_gram50_left_eq box34500_15_gram50_right_eq box34500_15_gram51_checked box34500_15_gram52_checked

private def box34500_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram49_right.bind (run row34500Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box34500_15_gram53_run0 : Option (Grid 11) := box34500_15_gram53_run0Rows.map Grid.ofRows
private theorem box34500_15_gram53_run0_eq : (box34500_15_gram49_right.bind (run row34500Orientation.signs 2 0x71307320)) = box34500_15_gram53_run0 := by decide +kernel

private theorem box34500_15_gram53_run : box34500_15_gram49_right.bind (run row34500Orientation.signs 2 0x71307320) = box34500_15_gram53_run0 :=
  box34500_15_gram53_run0_eq

private def box34500_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram53_run0 0 0 4 7 (-78309170554478) false).map Grid.toRows)
private def box34500_15_gram53_left : Option (Grid 11) := box34500_15_gram53_leftRows.map Grid.ofRows
private theorem box34500_15_gram53_left_eq : splitChild? row34500Orientation.signs box34500_15_gram53_run0 0 0 4 7 (-78309170554478) false = box34500_15_gram53_left := by decide +kernel

private def box34500_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram53_run0 0 0 4 7 (-78309170554478) true).map Grid.toRows)
private def box34500_15_gram53_right : Option (Grid 11) := box34500_15_gram53_rightRows.map Grid.ofRows
private theorem box34500_15_gram53_right_eq : splitChild? row34500Orientation.signs box34500_15_gram53_run0 0 0 4 7 (-78309170554478) true = box34500_15_gram53_right := by decide +kernel

private def box34500_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram53_left.bind (run row34500Orientation.signs 8 0x759450415493549193409074904171949174917696747621213076424270327073407140))).map Grid.toRows)
private def box34500_15_gram54_run0 : Option (Grid 11) := box34500_15_gram54_run0Rows.map Grid.ofRows
private theorem box34500_15_gram54_run0_eq : (box34500_15_gram53_left.bind (run row34500Orientation.signs 8 0x759450415493549193409074904171949174917696747621213076424270327073407140)) = box34500_15_gram54_run0 := by decide +kernel

private def box34500_15_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram54_run0.bind (run row34500Orientation.signs 8 0x7594504154935491934090749041719491749176))).map Grid.toRows)
private def box34500_15_gram54_run8 : Option (Grid 11) := box34500_15_gram54_run8Rows.map Grid.ofRows
private theorem box34500_15_gram54_run8_eq : (box34500_15_gram54_run0.bind (run row34500Orientation.signs 8 0x7594504154935491934090749041719491749176)) = box34500_15_gram54_run8 := by decide +kernel

private def box34500_15_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram54_run8.bind (run row34500Orientation.signs 2 0x75945041))).map Grid.toRows)
private def box34500_15_gram54_run16 : Option (Grid 11) := box34500_15_gram54_run16Rows.map Grid.ofRows
private theorem box34500_15_gram54_run16_eq : (box34500_15_gram54_run8.bind (run row34500Orientation.signs 2 0x75945041)) = box34500_15_gram54_run16 := by decide +kernel

private theorem box34500_15_gram54_run : box34500_15_gram53_left.bind (run row34500Orientation.signs 18 0x759450415493549193409074904171949174917696747621213076424270327073407140) = box34500_15_gram54_run16 :=
  run_from_eq row34500Orientation.signs 8 10 0x759450415493549193409074904171949174917696747621213076424270327073407140 box34500_15_gram54_run0_eq (run_from_eq row34500Orientation.signs 8 2 0x7594504154935491934090749041719491749176 box34500_15_gram54_run8_eq (box34500_15_gram54_run16_eq))

private def box34500_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram54_run16 0 0 0 7 (188816934543098) false).map Grid.toRows)
private def box34500_15_gram54_left : Option (Grid 11) := box34500_15_gram54_leftRows.map Grid.ofRows
private theorem box34500_15_gram54_left_eq : splitChild? row34500Orientation.signs box34500_15_gram54_run16 0 0 0 7 (188816934543098) false = box34500_15_gram54_left := by decide +kernel

private def box34500_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram54_run16 0 0 0 7 (188816934543098) true).map Grid.toRows)
private def box34500_15_gram54_right : Option (Grid 11) := box34500_15_gram54_rightRows.map Grid.ofRows
private theorem box34500_15_gram54_right_eq : splitChild? row34500Orientation.signs box34500_15_gram54_run16 0 0 0 7 (188816934543098) true = box34500_15_gram54_right := by decide +kernel

private def box34500_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram54_left.bind (run row34500Orientation.signs 8 0x541065435341504154105493534150415410549353415041541063949674759354935093762193402140907442707340))).map Grid.toRows)
private def box34500_15_gram55_run0 : Option (Grid 11) := box34500_15_gram55_run0Rows.map Grid.ofRows
private theorem box34500_15_gram55_run0_eq : (box34500_15_gram54_left.bind (run row34500Orientation.signs 8 0x541065435341504154105493534150415410549353415041541063949674759354935093762193402140907442707340)) = box34500_15_gram55_run0 := by decide +kernel

private def box34500_15_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram55_run0.bind (run row34500Orientation.signs 8 0x5410654353415041541054935341504154105493534150415410639496747593))).map Grid.toRows)
private def box34500_15_gram55_run8 : Option (Grid 11) := box34500_15_gram55_run8Rows.map Grid.ofRows
private theorem box34500_15_gram55_run8_eq : (box34500_15_gram55_run0.bind (run row34500Orientation.signs 8 0x5410654353415041541054935341504154105493534150415410639496747593)) = box34500_15_gram55_run8 := by decide +kernel

private def box34500_15_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram55_run8.bind (run row34500Orientation.signs 8 0x54106543534150415410549353415041))).map Grid.toRows)
private def box34500_15_gram55_run16 : Option (Grid 11) := box34500_15_gram55_run16Rows.map Grid.ofRows
private theorem box34500_15_gram55_run16_eq : (box34500_15_gram55_run8.bind (run row34500Orientation.signs 8 0x54106543534150415410549353415041)) = box34500_15_gram55_run16 := by decide +kernel

private theorem box34500_15_gram55_run : box34500_15_gram54_left.bind (run row34500Orientation.signs 24 0x541065435341504154105493534150415410549353415041541063949674759354935093762193402140907442707340) = box34500_15_gram55_run16 :=
  run_from_eq row34500Orientation.signs 8 16 0x541065435341504154105493534150415410549353415041541063949674759354935093762193402140907442707340 box34500_15_gram55_run0_eq (run_from_eq row34500Orientation.signs 8 8 0x5410654353415041541054935341504154105493534150415410639496747593 box34500_15_gram55_run8_eq (box34500_15_gram55_run16_eq))

private def box34500_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram55_run16 0 0 4 7 (-90587810997658) false).map Grid.toRows)
private def box34500_15_gram55_left : Option (Grid 11) := box34500_15_gram55_leftRows.map Grid.ofRows
private theorem box34500_15_gram55_left_eq : splitChild? row34500Orientation.signs box34500_15_gram55_run16 0 0 4 7 (-90587810997658) false = box34500_15_gram55_left := by decide +kernel

private def box34500_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram55_run16 0 0 4 7 (-90587810997658) true).map Grid.toRows)
private def box34500_15_gram55_right : Option (Grid 11) := box34500_15_gram55_rightRows.map Grid.ofRows
private theorem box34500_15_gram55_right_eq : splitChild? row34500Orientation.signs box34500_15_gram55_run16 0 0 4 7 (-90587810997658) true = box34500_15_gram55_right := by decide +kernel

private def box34500_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram55_left.bind (run row34500Orientation.signs 8 0x7186817686a56574759354938573813254918671827153417621549093409140214065a885a686a571946574617490747593857381737642867142703270754073407140))).map Grid.toRows)
private def box34500_15_gram56_run0 : Option (Grid 11) := box34500_15_gram56_run0Rows.map Grid.ofRows
private theorem box34500_15_gram56_run0_eq : (box34500_15_gram55_left.bind (run row34500Orientation.signs 8 0x7186817686a56574759354938573813254918671827153417621549093409140214065a885a686a571946574617490747593857381737642867142703270754073407140)) = box34500_15_gram56_run0 := by decide +kernel

private def box34500_15_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram56_run0.bind (run row34500Orientation.signs 8 0x7186817686a56574759354938573813254918671827153417621549093409140214065a885a686a5719465746174907475938573))).map Grid.toRows)
private def box34500_15_gram56_run8 : Option (Grid 11) := box34500_15_gram56_run8Rows.map Grid.ofRows
private theorem box34500_15_gram56_run8_eq : (box34500_15_gram56_run0.bind (run row34500Orientation.signs 8 0x7186817686a56574759354938573813254918671827153417621549093409140214065a885a686a5719465746174907475938573)) = box34500_15_gram56_run8 := by decide +kernel

private def box34500_15_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram56_run8.bind (run row34500Orientation.signs 8 0x7186817686a56574759354938573813254918671827153417621549093409140214065a8))).map Grid.toRows)
private def box34500_15_gram56_run16 : Option (Grid 11) := box34500_15_gram56_run16Rows.map Grid.ofRows
private theorem box34500_15_gram56_run16_eq : (box34500_15_gram56_run8.bind (run row34500Orientation.signs 8 0x7186817686a56574759354938573813254918671827153417621549093409140214065a8)) = box34500_15_gram56_run16 := by decide +kernel

private def box34500_15_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram56_run16.bind (run row34500Orientation.signs 8 0x7186817686a56574759354938573813254918671))).map Grid.toRows)
private def box34500_15_gram56_run24 : Option (Grid 11) := box34500_15_gram56_run24Rows.map Grid.ofRows
private theorem box34500_15_gram56_run24_eq : (box34500_15_gram56_run16.bind (run row34500Orientation.signs 8 0x7186817686a56574759354938573813254918671)) = box34500_15_gram56_run24 := by decide +kernel

private def box34500_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram56_run24.bind (run row34500Orientation.signs 2 0x71868176))).map Grid.toRows)
private def box34500_15_gram56_run32 : Option (Grid 11) := box34500_15_gram56_run32Rows.map Grid.ofRows
private theorem box34500_15_gram56_run32_eq : (box34500_15_gram56_run24.bind (run row34500Orientation.signs 2 0x71868176)) = box34500_15_gram56_run32 := by decide +kernel

private theorem box34500_15_gram56_run : box34500_15_gram55_left.bind (run row34500Orientation.signs 34 0x7186817686a56574759354938573813254918671827153417621549093409140214065a885a686a571946574617490747593857381737642867142703270754073407140) = box34500_15_gram56_run32 :=
  run_from_eq row34500Orientation.signs 8 26 0x7186817686a56574759354938573813254918671827153417621549093409140214065a885a686a571946574617490747593857381737642867142703270754073407140 box34500_15_gram56_run0_eq (run_from_eq row34500Orientation.signs 8 18 0x7186817686a56574759354938573813254918671827153417621549093409140214065a885a686a5719465746174907475938573 box34500_15_gram56_run8_eq (run_from_eq row34500Orientation.signs 8 10 0x7186817686a56574759354938573813254918671827153417621549093409140214065a8 box34500_15_gram56_run16_eq (run_from_eq row34500Orientation.signs 8 2 0x7186817686a56574759354938573813254918671 box34500_15_gram56_run24_eq (box34500_15_gram56_run32_eq))))

def box34500_15_gram56 : Tree 11 := .close 34 0x7186817686a56574759354938573813254918671827153417621549093409140214065a885a686a571946574617490747593857381737642867142703270754073407140
private theorem box34500_15_gram56_checked : box34500_15_gram56.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram56_run (by decide +kernel)

private def box34500_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram55_right.bind (run row34500Orientation.signs 8 0x50646054607254917651914065a885a686a565746174907485437642867184715471762142707140))).map Grid.toRows)
private def box34500_15_gram57_run0 : Option (Grid 11) := box34500_15_gram57_run0Rows.map Grid.ofRows
private theorem box34500_15_gram57_run0_eq : (box34500_15_gram55_right.bind (run row34500Orientation.signs 8 0x50646054607254917651914065a885a686a565746174907485437642867184715471762142707140)) = box34500_15_gram57_run0 := by decide +kernel

private def box34500_15_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram57_run0.bind (run row34500Orientation.signs 8 0x50646054607254917651914065a885a686a5657461749074))).map Grid.toRows)
private def box34500_15_gram57_run8 : Option (Grid 11) := box34500_15_gram57_run8Rows.map Grid.ofRows
private theorem box34500_15_gram57_run8_eq : (box34500_15_gram57_run0.bind (run row34500Orientation.signs 8 0x50646054607254917651914065a885a686a5657461749074)) = box34500_15_gram57_run8 := by decide +kernel

private def box34500_15_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram57_run8.bind (run row34500Orientation.signs 4 0x5064605460725491))).map Grid.toRows)
private def box34500_15_gram57_run16 : Option (Grid 11) := box34500_15_gram57_run16Rows.map Grid.ofRows
private theorem box34500_15_gram57_run16_eq : (box34500_15_gram57_run8.bind (run row34500Orientation.signs 4 0x5064605460725491)) = box34500_15_gram57_run16 := by decide +kernel

private theorem box34500_15_gram57_run : box34500_15_gram55_right.bind (run row34500Orientation.signs 20 0x50646054607254917651914065a885a686a565746174907485437642867184715471762142707140) = box34500_15_gram57_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x50646054607254917651914065a885a686a565746174907485437642867184715471762142707140 box34500_15_gram57_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x50646054607254917651914065a885a686a5657461749074 box34500_15_gram57_run8_eq (box34500_15_gram57_run16_eq))

def box34500_15_gram57 : Tree 11 := .close 20 0x50646054607254917651914065a885a686a565746174907485437642867184715471762142707140
private theorem box34500_15_gram57_checked : box34500_15_gram57.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram57_run (by decide +kernel)

def box34500_15_gram55 : Tree 11 := .split 24 0x541065435341504154105493534150415410549353415041541063949674759354935093762193402140907442707340 4 7 (-90587810997658) box34500_15_gram56 box34500_15_gram57
private theorem box34500_15_gram55_checked : box34500_15_gram55.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram55_run box34500_15_gram55_left_eq box34500_15_gram55_right_eq box34500_15_gram56_checked box34500_15_gram57_checked

private def box34500_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram54_right.bind (run row34500Orientation.signs 2 0x75937340))).map Grid.toRows)
private def box34500_15_gram58_run0 : Option (Grid 11) := box34500_15_gram58_run0Rows.map Grid.ofRows
private theorem box34500_15_gram58_run0_eq : (box34500_15_gram54_right.bind (run row34500Orientation.signs 2 0x75937340)) = box34500_15_gram58_run0 := by decide +kernel

private theorem box34500_15_gram58_run : box34500_15_gram54_right.bind (run row34500Orientation.signs 2 0x75937340) = box34500_15_gram58_run0 :=
  box34500_15_gram58_run0_eq

private def box34500_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram58_run0 0 0 4 7 (-90587810997658) false).map Grid.toRows)
private def box34500_15_gram58_left : Option (Grid 11) := box34500_15_gram58_leftRows.map Grid.ofRows
private theorem box34500_15_gram58_left_eq : splitChild? row34500Orientation.signs box34500_15_gram58_run0 0 0 4 7 (-90587810997658) false = box34500_15_gram58_left := by decide +kernel

private def box34500_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram58_run0 0 0 4 7 (-90587810997658) true).map Grid.toRows)
private def box34500_15_gram58_right : Option (Grid 11) := box34500_15_gram58_rightRows.map Grid.ofRows
private theorem box34500_15_gram58_right_eq : splitChild? row34500Orientation.signs box34500_15_gram58_run0 0 0 4 7 (-90587810997658) true = box34500_15_gram58_right := by decide +kernel

private def box34500_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram58_left.bind (run row34500Orientation.signs 8 0x865165a885a686a565a885a686a5657485735341541065a885a66574759354935093867185716571547176219340213090747593327073407140))).map Grid.toRows)
private def box34500_15_gram59_run0 : Option (Grid 11) := box34500_15_gram59_run0Rows.map Grid.ofRows
private theorem box34500_15_gram59_run0_eq : (box34500_15_gram58_left.bind (run row34500Orientation.signs 8 0x865165a885a686a565a885a686a5657485735341541065a885a66574759354935093867185716571547176219340213090747593327073407140)) = box34500_15_gram59_run0 := by decide +kernel

private def box34500_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram59_run0.bind (run row34500Orientation.signs 8 0x865165a885a686a565a885a686a5657485735341541065a885a665747593549350938671857165715471))).map Grid.toRows)
private def box34500_15_gram59_run8 : Option (Grid 11) := box34500_15_gram59_run8Rows.map Grid.ofRows
private theorem box34500_15_gram59_run8_eq : (box34500_15_gram59_run0.bind (run row34500Orientation.signs 8 0x865165a885a686a565a885a686a5657485735341541065a885a665747593549350938671857165715471)) = box34500_15_gram59_run8 := by decide +kernel

private def box34500_15_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram59_run8.bind (run row34500Orientation.signs 8 0x865165a885a686a565a885a686a5657485735341541065a885a6))).map Grid.toRows)
private def box34500_15_gram59_run16 : Option (Grid 11) := box34500_15_gram59_run16Rows.map Grid.ofRows
private theorem box34500_15_gram59_run16_eq : (box34500_15_gram59_run8.bind (run row34500Orientation.signs 8 0x865165a885a686a565a885a686a5657485735341541065a885a6)) = box34500_15_gram59_run16 := by decide +kernel

private def box34500_15_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram59_run16.bind (run row34500Orientation.signs 5 0x865165a885a686a565a8))).map Grid.toRows)
private def box34500_15_gram59_run24 : Option (Grid 11) := box34500_15_gram59_run24Rows.map Grid.ofRows
private theorem box34500_15_gram59_run24_eq : (box34500_15_gram59_run16.bind (run row34500Orientation.signs 5 0x865165a885a686a565a8)) = box34500_15_gram59_run24 := by decide +kernel

private theorem box34500_15_gram59_run : box34500_15_gram58_left.bind (run row34500Orientation.signs 29 0x865165a885a686a565a885a686a5657485735341541065a885a66574759354935093867185716571547176219340213090747593327073407140) = box34500_15_gram59_run24 :=
  run_from_eq row34500Orientation.signs 8 21 0x865165a885a686a565a885a686a5657485735341541065a885a66574759354935093867185716571547176219340213090747593327073407140 box34500_15_gram59_run0_eq (run_from_eq row34500Orientation.signs 8 13 0x865165a885a686a565a885a686a5657485735341541065a885a665747593549350938671857165715471 box34500_15_gram59_run8_eq (run_from_eq row34500Orientation.signs 8 5 0x865165a885a686a565a885a686a5657485735341541065a885a6 box34500_15_gram59_run16_eq (box34500_15_gram59_run24_eq)))

def box34500_15_gram59 : Tree 11 := .close 29 0x865165a885a686a565a885a686a5657485735341541065a885a66574759354935093867185716571547176219340213090747593327073407140
private theorem box34500_15_gram59_checked : box34500_15_gram59.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram59_run (by decide +kernel)

private def box34500_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram58_right.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132867182715341541065a885a665747593549352935093854381325491867182715341762193409140214092746174907465718471547176214270327073407140))).map Grid.toRows)
private def box34500_15_gram60_run0 : Option (Grid 11) := box34500_15_gram60_run0Rows.map Grid.ofRows
private theorem box34500_15_gram60_run0_eq : (box34500_15_gram58_right.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132867182715341541065a885a665747593549352935093854381325491867182715341762193409140214092746174907465718471547176214270327073407140)) = box34500_15_gram60_run0 := by decide +kernel

private def box34500_15_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram60_run0.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132867182715341541065a885a6657475935493529350938543813254918671827153417621934091402140927461749074))).map Grid.toRows)
private def box34500_15_gram60_run8 : Option (Grid 11) := box34500_15_gram60_run8Rows.map Grid.ofRows
private theorem box34500_15_gram60_run8_eq : (box34500_15_gram60_run0.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132867182715341541065a885a6657475935493529350938543813254918671827153417621934091402140927461749074)) = box34500_15_gram60_run8 := by decide +kernel

private def box34500_15_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram60_run8.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132867182715341541065a885a66574759354935293509385438132549186718271))).map Grid.toRows)
private def box34500_15_gram60_run16 : Option (Grid 11) := box34500_15_gram60_run16Rows.map Grid.ofRows
private theorem box34500_15_gram60_run16_eq : (box34500_15_gram60_run8.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132867182715341541065a885a66574759354935293509385438132549186718271)) = box34500_15_gram60_run16 := by decide +kernel

private def box34500_15_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram60_run16.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132867182715341541065a885a665747593))).map Grid.toRows)
private def box34500_15_gram60_run24 : Option (Grid 11) := box34500_15_gram60_run24Rows.map Grid.ofRows
private theorem box34500_15_gram60_run24_eq : (box34500_15_gram60_run16.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132867182715341541065a885a665747593)) = box34500_15_gram60_run24 := by decide +kernel

private def box34500_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram60_run24.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132))).map Grid.toRows)
private def box34500_15_gram60_run32 : Option (Grid 11) := box34500_15_gram60_run32Rows.map Grid.ofRows
private theorem box34500_15_gram60_run32_eq : (box34500_15_gram60_run24.bind (run row34500Orientation.signs 8 0x75818571756165a885a686a56574549385328132)) = box34500_15_gram60_run32 := by decide +kernel

private def box34500_15_gram60_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram60_run32.bind (run row34500Orientation.signs 2 0x75818571))).map Grid.toRows)
private def box34500_15_gram60_run40 : Option (Grid 11) := box34500_15_gram60_run40Rows.map Grid.ofRows
private theorem box34500_15_gram60_run40_eq : (box34500_15_gram60_run32.bind (run row34500Orientation.signs 2 0x75818571)) = box34500_15_gram60_run40 := by decide +kernel

private theorem box34500_15_gram60_run : box34500_15_gram58_right.bind (run row34500Orientation.signs 42 0x75818571756165a885a686a56574549385328132867182715341541065a885a665747593549352935093854381325491867182715341762193409140214092746174907465718471547176214270327073407140) = box34500_15_gram60_run40 :=
  run_from_eq row34500Orientation.signs 8 34 0x75818571756165a885a686a56574549385328132867182715341541065a885a665747593549352935093854381325491867182715341762193409140214092746174907465718471547176214270327073407140 box34500_15_gram60_run0_eq (run_from_eq row34500Orientation.signs 8 26 0x75818571756165a885a686a56574549385328132867182715341541065a885a6657475935493529350938543813254918671827153417621934091402140927461749074 box34500_15_gram60_run8_eq (run_from_eq row34500Orientation.signs 8 18 0x75818571756165a885a686a56574549385328132867182715341541065a885a66574759354935293509385438132549186718271 box34500_15_gram60_run16_eq (run_from_eq row34500Orientation.signs 8 10 0x75818571756165a885a686a56574549385328132867182715341541065a885a665747593 box34500_15_gram60_run24_eq (run_from_eq row34500Orientation.signs 8 2 0x75818571756165a885a686a56574549385328132 box34500_15_gram60_run32_eq (box34500_15_gram60_run40_eq)))))

def box34500_15_gram60 : Tree 11 := .close 42 0x75818571756165a885a686a56574549385328132867182715341541065a885a665747593549352935093854381325491867182715341762193409140214092746174907465718471547176214270327073407140
private theorem box34500_15_gram60_checked : box34500_15_gram60.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram60_run (by decide +kernel)

def box34500_15_gram58 : Tree 11 := .split 2 0x75937340 4 7 (-90587810997658) box34500_15_gram59 box34500_15_gram60
private theorem box34500_15_gram58_checked : box34500_15_gram58.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram58_run box34500_15_gram58_left_eq box34500_15_gram58_right_eq box34500_15_gram59_checked box34500_15_gram60_checked

def box34500_15_gram54 : Tree 11 := .split 18 0x759450415493549193409074904171949174917696747621213076424270327073407140 0 7 (188816934543098) box34500_15_gram55 box34500_15_gram58
private theorem box34500_15_gram54_checked : box34500_15_gram54.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram54_run box34500_15_gram54_left_eq box34500_15_gram54_right_eq box34500_15_gram55_checked box34500_15_gram58_checked

private def box34500_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram53_right.bind (run row34500Orientation.signs 8 0x98412130927484714270327073407140))).map Grid.toRows)
private def box34500_15_gram61_run0 : Option (Grid 11) := box34500_15_gram61_run0Rows.map Grid.ofRows
private theorem box34500_15_gram61_run0_eq : (box34500_15_gram53_right.bind (run row34500Orientation.signs 8 0x98412130927484714270327073407140)) = box34500_15_gram61_run0 := by decide +kernel

private theorem box34500_15_gram61_run : box34500_15_gram53_right.bind (run row34500Orientation.signs 8 0x98412130927484714270327073407140) = box34500_15_gram61_run0 :=
  box34500_15_gram61_run0_eq

private def box34500_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram61_run0 0 0 0 7 (188816934543098) false).map Grid.toRows)
private def box34500_15_gram61_left : Option (Grid 11) := box34500_15_gram61_leftRows.map Grid.ofRows
private theorem box34500_15_gram61_left_eq : splitChild? row34500Orientation.signs box34500_15_gram61_run0 0 0 0 7 (188816934543098) false = box34500_15_gram61_left := by decide +kernel

private def box34500_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram61_run0 0 0 0 7 (188816934543098) true).map Grid.toRows)
private def box34500_15_gram61_right : Option (Grid 11) := box34500_15_gram61_rightRows.map Grid.ofRows
private theorem box34500_15_gram61_right_eq : splitChild? row34500Orientation.signs box34500_15_gram61_run0 0 0 0 7 (188816934543098) true = box34500_15_gram61_right := by decide +kernel

private def box34500_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram61_left.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a896746174549385438132549186718271904176212180934091409130617490748043907276428471827180714270327073407140))).map Grid.toRows)
private def box34500_15_gram62_run0 : Option (Grid 11) := box34500_15_gram62_run0Rows.map Grid.ofRows
private theorem box34500_15_gram62_run0_eq : (box34500_15_gram61_left.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a896746174549385438132549186718271904176212180934091409130617490748043907276428471827180714270327073407140)) = box34500_15_gram62_run0 := by decide +kernel

private def box34500_15_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run0.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a8967461745493854381325491867182719041762121809340914091306174907480439072))).map Grid.toRows)
private def box34500_15_gram62_run8 : Option (Grid 11) := box34500_15_gram62_run8Rows.map Grid.ofRows
private theorem box34500_15_gram62_run8_eq : (box34500_15_gram62_run0.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a8967461745493854381325491867182719041762121809340914091306174907480439072)) = box34500_15_gram62_run8 := by decide +kernel

private def box34500_15_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run8.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a89674617454938543813254918671827190417621))).map Grid.toRows)
private def box34500_15_gram62_run16 : Option (Grid 11) := box34500_15_gram62_run16Rows.map Grid.ofRows
private theorem box34500_15_gram62_run16_eq : (box34500_15_gram62_run8.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a89674617454938543813254918671827190417621)) = box34500_15_gram62_run16 := by decide +kernel

private def box34500_15_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run16.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a896746174))).map Grid.toRows)
private def box34500_15_gram62_run24 : Option (Grid 11) := box34500_15_gram62_run24Rows.map Grid.ofRows
private theorem box34500_15_gram62_run24_eq : (box34500_15_gram62_run16.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a896746174)) = box34500_15_gram62_run24 := by decide +kernel

private def box34500_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run24.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a6967454935093854380438072813265915491867184718271))).map Grid.toRows)
private def box34500_15_gram62_run32 : Option (Grid 11) := box34500_15_gram62_run32Rows.map Grid.ofRows
private theorem box34500_15_gram62_run32_eq : (box34500_15_gram62_run24.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a6967454935093854380438072813265915491867184718271)) = box34500_15_gram62_run32 := by decide +kernel

private def box34500_15_gram62_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run32.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543))).map Grid.toRows)
private def box34500_15_gram62_run40 : Option (Grid 11) := box34500_15_gram62_run40Rows.map Grid.ofRows
private theorem box34500_15_gram62_run40_eq : (box34500_15_gram62_run32.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543)) = box34500_15_gram62_run40 := by decide +kernel

private def box34500_15_gram62_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run40.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a6967454935293509385438132659186718471827153417621))).map Grid.toRows)
private def box34500_15_gram62_run48 : Option (Grid 11) := box34500_15_gram62_run48Rows.map Grid.ofRows
private theorem box34500_15_gram62_run48_eq : (box34500_15_gram62_run40.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a6967454935293509385438132659186718471827153417621)) = box34500_15_gram62_run48 := by decide +kernel

private def box34500_15_gram62_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run48.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093))).map Grid.toRows)
private def box34500_15_gram62_run56 : Option (Grid 11) := box34500_15_gram62_run56Rows.map Grid.ofRows
private theorem box34500_15_gram62_run56_eq : (box34500_15_gram62_run48.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093)) = box34500_15_gram62_run56 := by decide +kernel

private def box34500_15_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run56.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a585326591867182715261))).map Grid.toRows)
private def box34500_15_gram62_run64 : Option (Grid 11) := box34500_15_gram62_run64Rows.map Grid.ofRows
private theorem box34500_15_gram62_run64_eq : (box34500_15_gram62_run56.bind (run row34500Orientation.signs 8 0x916565946194965165a885a686a585326591867182715261)) = box34500_15_gram62_run64 := by decide +kernel

private def box34500_15_gram62_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram62_run64.bind (run row34500Orientation.signs 4 0x9165659461949651))).map Grid.toRows)
private def box34500_15_gram62_run72 : Option (Grid 11) := box34500_15_gram62_run72Rows.map Grid.ofRows
private theorem box34500_15_gram62_run72_eq : (box34500_15_gram62_run64.bind (run row34500Orientation.signs 4 0x9165659461949651)) = box34500_15_gram62_run72 := by decide +kernel

private theorem box34500_15_gram62_run : box34500_15_gram61_left.bind (run row34500Orientation.signs 76 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a896746174549385438132549186718271904176212180934091409130617490748043907276428471827180714270327073407140) = box34500_15_gram62_run72 :=
  run_from_eq row34500Orientation.signs 8 68 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a896746174549385438132549186718271904176212180934091409130617490748043907276428471827180714270327073407140 box34500_15_gram62_run0_eq (run_from_eq row34500Orientation.signs 8 60 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a8967461745493854381325491867182719041762121809340914091306174907480439072 box34500_15_gram62_run8_eq (run_from_eq row34500Orientation.signs 8 52 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a89674617454938543813254918671827190417621 box34500_15_gram62_run16_eq (run_from_eq row34500Orientation.signs 8 44 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a896746174 box34500_15_gram62_run24_eq (run_from_eq row34500Orientation.signs 8 36 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a6967454935093854380438072813265915491867184718271 box34500_15_gram62_run32_eq (run_from_eq row34500Orientation.signs 8 28 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543 box34500_15_gram62_run40_eq (run_from_eq row34500Orientation.signs 8 20 0x916565946194965165a885a686a5853265918671827152615341541065a885a6967454935293509385438132659186718471827153417621 box34500_15_gram62_run48_eq (run_from_eq row34500Orientation.signs 8 12 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093 box34500_15_gram62_run56_eq (run_from_eq row34500Orientation.signs 8 4 0x916565946194965165a885a686a585326591867182715261 box34500_15_gram62_run64_eq (box34500_15_gram62_run72_eq)))))))))

def box34500_15_gram62 : Tree 11 := .close 76 0x916565946194965165a885a686a5853265918671827152615341541065a885a69674549352935093854381326591867184718271534176212180541065a885a69674549350938543804380728132659154918671847182715341504176219340914065a896746174549385438132549186718271904176212180934091409130617490748043907276428471827180714270327073407140
private theorem box34500_15_gram62_checked : box34500_15_gram62.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram62_run (by decide +kernel)

private def box34500_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram61_right.bind (run row34500Orientation.signs 8 0x6174529390417621214091879274983282714270327073407140))).map Grid.toRows)
private def box34500_15_gram63_run0 : Option (Grid 11) := box34500_15_gram63_run0Rows.map Grid.ofRows
private theorem box34500_15_gram63_run0_eq : (box34500_15_gram61_right.bind (run row34500Orientation.signs 8 0x6174529390417621214091879274983282714270327073407140)) = box34500_15_gram63_run0 := by decide +kernel

private def box34500_15_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram63_run0.bind (run row34500Orientation.signs 5 0x61745293904176212140))).map Grid.toRows)
private def box34500_15_gram63_run8 : Option (Grid 11) := box34500_15_gram63_run8Rows.map Grid.ofRows
private theorem box34500_15_gram63_run8_eq : (box34500_15_gram63_run0.bind (run row34500Orientation.signs 5 0x61745293904176212140)) = box34500_15_gram63_run8 := by decide +kernel

private theorem box34500_15_gram63_run : box34500_15_gram61_right.bind (run row34500Orientation.signs 13 0x6174529390417621214091879274983282714270327073407140) = box34500_15_gram63_run8 :=
  run_from_eq row34500Orientation.signs 8 5 0x6174529390417621214091879274983282714270327073407140 box34500_15_gram63_run0_eq (box34500_15_gram63_run8_eq)

private def box34500_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram63_run8 0 0 4 7 (-66030530111298) false).map Grid.toRows)
private def box34500_15_gram63_left : Option (Grid 11) := box34500_15_gram63_leftRows.map Grid.ofRows
private theorem box34500_15_gram63_left_eq : splitChild? row34500Orientation.signs box34500_15_gram63_run8 0 0 4 7 (-66030530111298) false = box34500_15_gram63_left := by decide +kernel

private def box34500_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram63_run8 0 0 4 7 (-66030530111298) true).map Grid.toRows)
private def box34500_15_gram63_right : Option (Grid 11) := box34500_15_gram63_rightRows.map Grid.ofRows
private theorem box34500_15_gram63_right_eq : splitChild? row34500Orientation.signs box34500_15_gram63_run8 0 0 4 7 (-66030530111298) true = box34500_15_gram63_right := by decide +kernel

private def box34500_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram63_left.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a896749274617490745293807381438043853286718471827176214270327073407140))).map Grid.toRows)
private def box34500_15_gram64_run0 : Option (Grid 11) := box34500_15_gram64_run0Rows.map Grid.ofRows
private theorem box34500_15_gram64_run0_eq : (box34500_15_gram63_left.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a896749274617490745293807381438043853286718471827176214270327073407140)) = box34500_15_gram64_run0 := by decide +kernel

private def box34500_15_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram64_run0.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a8967492746174907452938073814380438532))).map Grid.toRows)
private def box34500_15_gram64_run8 : Option (Grid 11) := box34500_15_gram64_run8Rows.map Grid.ofRows
private theorem box34500_15_gram64_run8_eq : (box34500_15_gram64_run0.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a8967492746174907452938073814380438532)) = box34500_15_gram64_run8 := by decide +kernel

private def box34500_15_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram64_run8.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a89674))).map Grid.toRows)
private def box34500_15_gram64_run16 : Option (Grid 11) := box34500_15_gram64_run16Rows.map Grid.ofRows
private theorem box34500_15_gram64_run16_eq : (box34500_15_gram64_run8.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a89674)) = box34500_15_gram64_run16 := by decide +kernel

private def box34500_15_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram64_run16.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a6759454935293804385328132659154918671))).map Grid.toRows)
private def box34500_15_gram64_run24 : Option (Grid 11) := box34500_15_gram64_run24Rows.map Grid.ofRows
private theorem box34500_15_gram64_run24_eq : (box34500_15_gram64_run16.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a6759454935293804385328132659154918671)) = box34500_15_gram64_run24 := by decide +kernel

private def box34500_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram64_run24.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a67594))).map Grid.toRows)
private def box34500_15_gram64_run32 : Option (Grid 11) := box34500_15_gram64_run32Rows.map Grid.ofRows
private theorem box34500_15_gram64_run32_eq : (box34500_15_gram64_run24.bind (run row34500Orientation.signs 8 0x86a56574853286718271756152617621218065a885a67594)) = box34500_15_gram64_run32 := by decide +kernel

private def box34500_15_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram64_run32.bind (run row34500Orientation.signs 4 0x86a5657485328671))).map Grid.toRows)
private def box34500_15_gram64_run40 : Option (Grid 11) := box34500_15_gram64_run40Rows.map Grid.ofRows
private theorem box34500_15_gram64_run40_eq : (box34500_15_gram64_run32.bind (run row34500Orientation.signs 4 0x86a5657485328671)) = box34500_15_gram64_run40 := by decide +kernel

private theorem box34500_15_gram64_run : box34500_15_gram63_left.bind (run row34500Orientation.signs 44 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a896749274617490745293807381438043853286718471827176214270327073407140) = box34500_15_gram64_run40 :=
  run_from_eq row34500Orientation.signs 8 36 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a896749274617490745293807381438043853286718471827176214270327073407140 box34500_15_gram64_run0_eq (run_from_eq row34500Orientation.signs 8 28 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a8967492746174907452938073814380438532 box34500_15_gram64_run8_eq (run_from_eq row34500Orientation.signs 8 20 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a89674 box34500_15_gram64_run16_eq (run_from_eq row34500Orientation.signs 8 12 0x86a56574853286718271756152617621218065a885a6759454935293804385328132659154918671 box34500_15_gram64_run24_eq (run_from_eq row34500Orientation.signs 8 4 0x86a56574853286718271756152617621218065a885a67594 box34500_15_gram64_run32_eq (box34500_15_gram64_run40_eq)))))

def box34500_15_gram64 : Tree 11 := .close 44 0x86a56574853286718271756152617621218065a885a675945493529380438532813265915491867184718271762121809340914065a896749274617490745293807381438043853286718471827176214270327073407140
private theorem box34500_15_gram64_checked : box34500_15_gram64.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram64_run (by decide +kernel)

private def box34500_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram63_right.bind (run row34500Orientation.signs 8 0x61a56574a18281325491a2818271a261762121809140759461749074814380438072847182717140))).map Grid.toRows)
private def box34500_15_gram65_run0 : Option (Grid 11) := box34500_15_gram65_run0Rows.map Grid.ofRows
private theorem box34500_15_gram65_run0_eq : (box34500_15_gram63_right.bind (run row34500Orientation.signs 8 0x61a56574a18281325491a2818271a261762121809140759461749074814380438072847182717140)) = box34500_15_gram65_run0 := by decide +kernel

private def box34500_15_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram65_run0.bind (run row34500Orientation.signs 8 0x61a56574a18281325491a2818271a2617621218091407594))).map Grid.toRows)
private def box34500_15_gram65_run8 : Option (Grid 11) := box34500_15_gram65_run8Rows.map Grid.ofRows
private theorem box34500_15_gram65_run8_eq : (box34500_15_gram65_run0.bind (run row34500Orientation.signs 8 0x61a56574a18281325491a2818271a2617621218091407594)) = box34500_15_gram65_run8 := by decide +kernel

private def box34500_15_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram65_run8.bind (run row34500Orientation.signs 4 0x61a56574a1828132))).map Grid.toRows)
private def box34500_15_gram65_run16 : Option (Grid 11) := box34500_15_gram65_run16Rows.map Grid.ofRows
private theorem box34500_15_gram65_run16_eq : (box34500_15_gram65_run8.bind (run row34500Orientation.signs 4 0x61a56574a1828132)) = box34500_15_gram65_run16 := by decide +kernel

private theorem box34500_15_gram65_run : box34500_15_gram63_right.bind (run row34500Orientation.signs 20 0x61a56574a18281325491a2818271a261762121809140759461749074814380438072847182717140) = box34500_15_gram65_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x61a56574a18281325491a2818271a261762121809140759461749074814380438072847182717140 box34500_15_gram65_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x61a56574a18281325491a2818271a2617621218091407594 box34500_15_gram65_run8_eq (box34500_15_gram65_run16_eq))

def box34500_15_gram65 : Tree 11 := .close 20 0x61a56574a18281325491a2818271a261762121809140759461749074814380438072847182717140
private theorem box34500_15_gram65_checked : box34500_15_gram65.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram65_run (by decide +kernel)

def box34500_15_gram63 : Tree 11 := .split 13 0x6174529390417621214091879274983282714270327073407140 4 7 (-66030530111298) box34500_15_gram64 box34500_15_gram65
private theorem box34500_15_gram63_checked : box34500_15_gram63.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram63_run box34500_15_gram63_left_eq box34500_15_gram63_right_eq box34500_15_gram64_checked box34500_15_gram65_checked

def box34500_15_gram61 : Tree 11 := .split 8 0x98412130927484714270327073407140 0 7 (188816934543098) box34500_15_gram62 box34500_15_gram63
private theorem box34500_15_gram61_checked : box34500_15_gram61.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram61_run box34500_15_gram61_left_eq box34500_15_gram61_right_eq box34500_15_gram62_checked box34500_15_gram63_checked

def box34500_15_gram53 : Tree 11 := .split 2 0x71307320 4 7 (-78309170554478) box34500_15_gram54 box34500_15_gram61
private theorem box34500_15_gram53_checked : box34500_15_gram53.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram49_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram53_run box34500_15_gram53_left_eq box34500_15_gram53_right_eq box34500_15_gram54_checked box34500_15_gram61_checked

def box34500_15_gram49 : Tree 11 := .split 0 0x0 0 7 (176538294099918) box34500_15_gram50 box34500_15_gram53
private theorem box34500_15_gram49_checked : box34500_15_gram49.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram49_run box34500_15_gram49_left_eq box34500_15_gram49_right_eq box34500_15_gram50_checked box34500_15_gram53_checked

private theorem box34500_15_gram66_run : box34500_15_gram48_right.bind (run row34500Orientation.signs 0 0x0) = box34500_15_gram48_right :=
  run_from_zero row34500Orientation.signs 0 box34500_15_gram48_right

private def box34500_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram48_right 0 0 0 7 (176538294099918) false).map Grid.toRows)
private def box34500_15_gram66_left : Option (Grid 11) := box34500_15_gram66_leftRows.map Grid.ofRows
private theorem box34500_15_gram66_left_eq : splitChild? row34500Orientation.signs box34500_15_gram48_right 0 0 0 7 (176538294099918) false = box34500_15_gram66_left := by decide +kernel

private def box34500_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram48_right 0 0 0 7 (176538294099918) true).map Grid.toRows)
private def box34500_15_gram66_right : Option (Grid 11) := box34500_15_gram66_rightRows.map Grid.ofRows
private theorem box34500_15_gram66_right_eq : splitChild? row34500Orientation.signs box34500_15_gram48_right 0 0 0 7 (176538294099918) true = box34500_15_gram66_right := by decide +kernel

private def box34500_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram66_left.bind (run row34500Orientation.signs 8 0xa16561746571762121807540617450938072827150417621218061745491827190417621218091409130804390728271927421748073847173414270734071407130))).map Grid.toRows)
private def box34500_15_gram67_run0 : Option (Grid 11) := box34500_15_gram67_run0Rows.map Grid.ofRows
private theorem box34500_15_gram67_run0_eq : (box34500_15_gram66_left.bind (run row34500Orientation.signs 8 0xa16561746571762121807540617450938072827150417621218061745491827190417621218091409130804390728271927421748073847173414270734071407130)) = box34500_15_gram67_run0 := by decide +kernel

private def box34500_15_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram67_run0.bind (run row34500Orientation.signs 8 0xa165617465717621218075406174509380728271504176212180617454918271904176212180914091308043907282719274))).map Grid.toRows)
private def box34500_15_gram67_run8 : Option (Grid 11) := box34500_15_gram67_run8Rows.map Grid.ofRows
private theorem box34500_15_gram67_run8_eq : (box34500_15_gram67_run0.bind (run row34500Orientation.signs 8 0xa165617465717621218075406174509380728271504176212180617454918271904176212180914091308043907282719274)) = box34500_15_gram67_run8 := by decide +kernel

private def box34500_15_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram67_run8.bind (run row34500Orientation.signs 8 0xa1656174657176212180754061745093807282715041762121806174549182719041))).map Grid.toRows)
private def box34500_15_gram67_run16 : Option (Grid 11) := box34500_15_gram67_run16Rows.map Grid.ofRows
private theorem box34500_15_gram67_run16_eq : (box34500_15_gram67_run8.bind (run row34500Orientation.signs 8 0xa1656174657176212180754061745093807282715041762121806174549182719041)) = box34500_15_gram67_run16 := by decide +kernel

private def box34500_15_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram67_run16.bind (run row34500Orientation.signs 8 0xa16561746571762121807540617450938072))).map Grid.toRows)
private def box34500_15_gram67_run24 : Option (Grid 11) := box34500_15_gram67_run24Rows.map Grid.ofRows
private theorem box34500_15_gram67_run24_eq : (box34500_15_gram67_run16.bind (run row34500Orientation.signs 8 0xa16561746571762121807540617450938072)) = box34500_15_gram67_run24 := by decide +kernel

private def box34500_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram67_run24.bind (run row34500Orientation.signs 1 0xa165))).map Grid.toRows)
private def box34500_15_gram67_run32 : Option (Grid 11) := box34500_15_gram67_run32Rows.map Grid.ofRows
private theorem box34500_15_gram67_run32_eq : (box34500_15_gram67_run24.bind (run row34500Orientation.signs 1 0xa165)) = box34500_15_gram67_run32 := by decide +kernel

private theorem box34500_15_gram67_run : box34500_15_gram66_left.bind (run row34500Orientation.signs 33 0xa16561746571762121807540617450938072827150417621218061745491827190417621218091409130804390728271927421748073847173414270734071407130) = box34500_15_gram67_run32 :=
  run_from_eq row34500Orientation.signs 8 25 0xa16561746571762121807540617450938072827150417621218061745491827190417621218091409130804390728271927421748073847173414270734071407130 box34500_15_gram67_run0_eq (run_from_eq row34500Orientation.signs 8 17 0xa165617465717621218075406174509380728271504176212180617454918271904176212180914091308043907282719274 box34500_15_gram67_run8_eq (run_from_eq row34500Orientation.signs 8 9 0xa1656174657176212180754061745093807282715041762121806174549182719041 box34500_15_gram67_run16_eq (run_from_eq row34500Orientation.signs 8 1 0xa16561746571762121807540617450938072 box34500_15_gram67_run24_eq (box34500_15_gram67_run32_eq))))

private def box34500_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram67_run32 0 0 4 7 (-29194608781758) false).map Grid.toRows)
private def box34500_15_gram67_left : Option (Grid 11) := box34500_15_gram67_leftRows.map Grid.ofRows
private theorem box34500_15_gram67_left_eq : splitChild? row34500Orientation.signs box34500_15_gram67_run32 0 0 4 7 (-29194608781758) false = box34500_15_gram67_left := by decide +kernel

private def box34500_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram67_run32 0 0 4 7 (-29194608781758) true).map Grid.toRows)
private def box34500_15_gram67_right : Option (Grid 11) := box34500_15_gram67_rightRows.map Grid.ofRows
private theorem box34500_15_gram67_right_eq : splitChild? row34500Orientation.signs box34500_15_gram67_run32 0 0 4 7 (-29194608781758) true = box34500_15_gram67_right := by decide +kernel

private def box34500_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram67_left.bind (run row34500Orientation.signs 8 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a2617621218093406340a18663949674617490746074814380436072867184717621327073407140))).map Grid.toRows)
private def box34500_15_gram68_run0 : Option (Grid 11) := box34500_15_gram68_run0Rows.map Grid.ofRows
private theorem box34500_15_gram68_run0_eq : (box34500_15_gram67_left.bind (run row34500Orientation.signs 8 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a2617621218093406340a18663949674617490746074814380436072867184717621327073407140)) = box34500_15_gram68_run0 := by decide +kernel

private def box34500_15_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram68_run0.bind (run row34500Orientation.signs 8 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a2617621218093406340a186639496746174907460748143))).map Grid.toRows)
private def box34500_15_gram68_run8 : Option (Grid 11) := box34500_15_gram68_run8Rows.map Grid.ofRows
private theorem box34500_15_gram68_run8_eq : (box34500_15_gram68_run0.bind (run row34500Orientation.signs 8 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a2617621218093406340a186639496746174907460748143)) = box34500_15_gram68_run8 := by decide +kernel

private def box34500_15_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram68_run8.bind (run row34500Orientation.signs 8 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a261762121809340))).map Grid.toRows)
private def box34500_15_gram68_run16 : Option (Grid 11) := box34500_15_gram68_run16Rows.map Grid.ofRows
private theorem box34500_15_gram68_run16_eq : (box34500_15_gram68_run8.bind (run row34500Orientation.signs 8 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a261762121809340)) = box34500_15_gram68_run16 := by decide +kernel

private def box34500_15_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram68_run16.bind (run row34500Orientation.signs 8 0x86a186717621218081a661a5a165659381438043a182813265a1))).map Grid.toRows)
private def box34500_15_gram68_run24 : Option (Grid 11) := box34500_15_gram68_run24Rows.map Grid.ofRows
private theorem box34500_15_gram68_run24_eq : (box34500_15_gram68_run16.bind (run row34500Orientation.signs 8 0x86a186717621218081a661a5a165659381438043a182813265a1)) = box34500_15_gram68_run24 := by decide +kernel

private def box34500_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram68_run24.bind (run row34500Orientation.signs 5 0x86a186717621218081a6))).map Grid.toRows)
private def box34500_15_gram68_run32 : Option (Grid 11) := box34500_15_gram68_run32Rows.map Grid.ofRows
private theorem box34500_15_gram68_run32_eq : (box34500_15_gram68_run24.bind (run row34500Orientation.signs 5 0x86a186717621218081a6)) = box34500_15_gram68_run32 := by decide +kernel

private theorem box34500_15_gram68_run : box34500_15_gram67_left.bind (run row34500Orientation.signs 37 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a2617621218093406340a18663949674617490746074814380436072867184717621327073407140) = box34500_15_gram68_run32 :=
  run_from_eq row34500Orientation.signs 8 29 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a2617621218093406340a18663949674617490746074814380436072867184717621327073407140 box34500_15_gram68_run0_eq (run_from_eq row34500Orientation.signs 8 21 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a2617621218093406340a186639496746174907460748143 box34500_15_gram68_run8_eq (run_from_eq row34500Orientation.signs 8 13 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a261762121809340 box34500_15_gram68_run16_eq (run_from_eq row34500Orientation.signs 8 5 0x86a186717621218081a661a5a165659381438043a182813265a1 box34500_15_gram68_run24_eq (box34500_15_gram68_run32_eq))))

def box34500_15_gram68 : Tree 11 := .close 37 0x86a186717621218081a661a5a165659381438043a182813265a1a281867184718271a2617621218093406340a18663949674617490746074814380436072867184717621327073407140
private theorem box34500_15_gram68_checked : box34500_15_gram68.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram68_run (by decide +kernel)

private def box34500_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram67_right.bind (run row34500Orientation.signs 8 0x21a55293a1828271a261218092746174814380438471762132707140))).map Grid.toRows)
private def box34500_15_gram69_run0 : Option (Grid 11) := box34500_15_gram69_run0Rows.map Grid.ofRows
private theorem box34500_15_gram69_run0_eq : (box34500_15_gram67_right.bind (run row34500Orientation.signs 8 0x21a55293a1828271a261218092746174814380438471762132707140)) = box34500_15_gram69_run0 := by decide +kernel

private def box34500_15_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram69_run0.bind (run row34500Orientation.signs 6 0x21a55293a1828271a2612180))).map Grid.toRows)
private def box34500_15_gram69_run8 : Option (Grid 11) := box34500_15_gram69_run8Rows.map Grid.ofRows
private theorem box34500_15_gram69_run8_eq : (box34500_15_gram69_run0.bind (run row34500Orientation.signs 6 0x21a55293a1828271a2612180)) = box34500_15_gram69_run8 := by decide +kernel

private theorem box34500_15_gram69_run : box34500_15_gram67_right.bind (run row34500Orientation.signs 14 0x21a55293a1828271a261218092746174814380438471762132707140) = box34500_15_gram69_run8 :=
  run_from_eq row34500Orientation.signs 8 6 0x21a55293a1828271a261218092746174814380438471762132707140 box34500_15_gram69_run0_eq (box34500_15_gram69_run8_eq)

def box34500_15_gram69 : Tree 11 := .close 14 0x21a55293a1828271a261218092746174814380438471762132707140
private theorem box34500_15_gram69_checked : box34500_15_gram69.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram69_run (by decide +kernel)

def box34500_15_gram67 : Tree 11 := .split 33 0xa16561746571762121807540617450938072827150417621218061745491827190417621218091409130804390728271927421748073847173414270734071407130 4 7 (-29194608781758) box34500_15_gram68 box34500_15_gram69
private theorem box34500_15_gram67_checked : box34500_15_gram67.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box34500_15_gram67_run box34500_15_gram67_left_eq box34500_15_gram67_right_eq box34500_15_gram68_checked box34500_15_gram69_checked

private def box34500_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram66_right.bind (run row34500Orientation.signs 8 0x21808043907282718041327021409274764284717341427071407130))).map Grid.toRows)
private def box34500_15_gram70_run0 : Option (Grid 11) := box34500_15_gram70_run0Rows.map Grid.ofRows
private theorem box34500_15_gram70_run0_eq : (box34500_15_gram66_right.bind (run row34500Orientation.signs 8 0x21808043907282718041327021409274764284717341427071407130)) = box34500_15_gram70_run0 := by decide +kernel

private def box34500_15_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram70_run0.bind (run row34500Orientation.signs 6 0x218080439072827180413270))).map Grid.toRows)
private def box34500_15_gram70_run8 : Option (Grid 11) := box34500_15_gram70_run8Rows.map Grid.ofRows
private theorem box34500_15_gram70_run8_eq : (box34500_15_gram70_run0.bind (run row34500Orientation.signs 6 0x218080439072827180413270)) = box34500_15_gram70_run8 := by decide +kernel

private theorem box34500_15_gram70_run : box34500_15_gram66_right.bind (run row34500Orientation.signs 14 0x21808043907282718041327021409274764284717341427071407130) = box34500_15_gram70_run8 :=
  run_from_eq row34500Orientation.signs 8 6 0x21808043907282718041327021409274764284717341427071407130 box34500_15_gram70_run0_eq (box34500_15_gram70_run8_eq)

private def box34500_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram70_run8 0 0 4 7 (-29194608781758) false).map Grid.toRows)
private def box34500_15_gram70_left : Option (Grid 11) := box34500_15_gram70_leftRows.map Grid.ofRows
private theorem box34500_15_gram70_left_eq : splitChild? row34500Orientation.signs box34500_15_gram70_run8 0 0 4 7 (-29194608781758) false = box34500_15_gram70_left := by decide +kernel

private def box34500_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_15_gram70_run8 0 0 4 7 (-29194608781758) true).map Grid.toRows)
private def box34500_15_gram70_right : Option (Grid 11) := box34500_15_gram70_rightRows.map Grid.ofRows
private theorem box34500_15_gram70_right_eq : splitChild? row34500Orientation.signs box34500_15_gram70_run8 0 0 4 7 (-29194608781758) true = box34500_15_gram70_right := by decide +kernel

private def box34500_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram70_left.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a8617460748072853281325491867182719041762121809140913061749074529380438072847182717621327073407140))).map Grid.toRows)
private def box34500_15_gram71_run0 : Option (Grid 11) := box34500_15_gram71_run0Rows.map Grid.ofRows
private theorem box34500_15_gram71_run0_eq : (box34500_15_gram70_left.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a8617460748072853281325491867182719041762121809140913061749074529380438072847182717621327073407140)) = box34500_15_gram71_run0 := by decide +kernel

private def box34500_15_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run0.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a86174607480728532813254918671827190417621218091409130617490745293))).map Grid.toRows)
private def box34500_15_gram71_run8 : Option (Grid 11) := box34500_15_gram71_run8Rows.map Grid.ofRows
private theorem box34500_15_gram71_run8_eq : (box34500_15_gram71_run0.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a86174607480728532813254918671827190417621218091409130617490745293)) = box34500_15_gram71_run8 := by decide +kernel

private def box34500_15_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run8.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a861746074807285328132549186718271))).map Grid.toRows)
private def box34500_15_gram71_run16 : Option (Grid 11) := box34500_15_gram71_run16Rows.map Grid.ofRows
private theorem box34500_15_gram71_run16_eq : (box34500_15_gram71_run8.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a861746074807285328132549186718271)) = box34500_15_gram71_run16 := by decide +kernel

private def box34500_15_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run16.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a8))).map Grid.toRows)
private def box34500_15_gram71_run24 : Option (Grid 11) := box34500_15_gram71_run24Rows.map Grid.ofRows
private theorem box34500_15_gram71_run24_eq : (box34500_15_gram71_run16.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a8)) = box34500_15_gram71_run24 := by decide +kernel

private def box34500_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run24.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132))).map Grid.toRows)
private def box34500_15_gram71_run32 : Option (Grid 11) := box34500_15_gram71_run32Rows.map Grid.ofRows
private theorem box34500_15_gram71_run32_eq : (box34500_15_gram71_run24.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132)) = box34500_15_gram71_run32 := by decide +kernel

private def box34500_15_gram71_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run32.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340))).map Grid.toRows)
private def box34500_15_gram71_run40 : Option (Grid 11) := box34500_15_gram71_run40Rows.map Grid.ofRows
private theorem box34500_15_gram71_run40_eq : (box34500_15_gram71_run32.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340)) = box34500_15_gram71_run40 := by decide +kernel

private def box34500_15_gram71_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run40.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a182807260728132))).map Grid.toRows)
private def box34500_15_gram71_run48 : Option (Grid 11) := box34500_15_gram71_run48Rows.map Grid.ofRows
private theorem box34500_15_gram71_run48_eq : (box34500_15_gram71_run40.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a182807260728132)) = box34500_15_gram71_run48 := by decide +kernel

private def box34500_15_gram71_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run48.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386))).map Grid.toRows)
private def box34500_15_gram71_run56 : Option (Grid 11) := box34500_15_gram71_run56Rows.map Grid.ofRows
private theorem box34500_15_gram71_run56_eq : (box34500_15_gram71_run48.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386)) = box34500_15_gram71_run56 := by decide +kernel

private def box34500_15_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run56.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1))).map Grid.toRows)
private def box34500_15_gram71_run64 : Option (Grid 11) := box34500_15_gram71_run64Rows.map Grid.ofRows
private theorem box34500_15_gram71_run64_eq : (box34500_15_gram71_run56.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1)) = box34500_15_gram71_run64 := by decide +kernel

private def box34500_15_gram71_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run64.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096))).map Grid.toRows)
private def box34500_15_gram71_run72 : Option (Grid 11) := box34500_15_gram71_run72Rows.map Grid.ofRows
private theorem box34500_15_gram71_run72_eq : (box34500_15_gram71_run64.bind (run row34500Orientation.signs 8 0xa094a953a061534154a0a460541060a950a6a396a096)) = box34500_15_gram71_run72 := by decide +kernel

private def box34500_15_gram71_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram71_run72.bind (run row34500Orientation.signs 3 0xa094a953a061))).map Grid.toRows)
private def box34500_15_gram71_run80 : Option (Grid 11) := box34500_15_gram71_run80Rows.map Grid.ofRows
private theorem box34500_15_gram71_run80_eq : (box34500_15_gram71_run72.bind (run row34500Orientation.signs 3 0xa094a953a061)) = box34500_15_gram71_run80 := by decide +kernel

private theorem box34500_15_gram71_run : box34500_15_gram70_left.bind (run row34500Orientation.signs 83 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a8617460748072853281325491867182719041762121809140913061749074529380438072847182717621327073407140) = box34500_15_gram71_run80 :=
  run_from_eq row34500Orientation.signs 8 75 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a8617460748072853281325491867182719041762121809140913061749074529380438072847182717621327073407140 box34500_15_gram71_run0_eq (run_from_eq row34500Orientation.signs 8 67 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a86174607480728532813254918671827190417621218091409130617490745293 box34500_15_gram71_run8_eq (run_from_eq row34500Orientation.signs 8 59 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a861746074807285328132549186718271 box34500_15_gram71_run16_eq (run_from_eq row34500Orientation.signs 8 51 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a8 box34500_15_gram71_run24_eq (run_from_eq row34500Orientation.signs 8 43 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132 box34500_15_gram71_run32_eq (run_from_eq row34500Orientation.signs 8 35 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340 box34500_15_gram71_run40_eq (run_from_eq row34500Orientation.signs 8 27 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a182807260728132 box34500_15_gram71_run48_eq (run_from_eq row34500Orientation.signs 8 19 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386 box34500_15_gram71_run56_eq (run_from_eq row34500Orientation.signs 8 11 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1 box34500_15_gram71_run64_eq (run_from_eq row34500Orientation.signs 8 3 0xa094a953a061534154a0a460541060a950a6a396a096 box34500_15_gram71_run72_eq (box34500_15_gram71_run80_eq))))))))))

def box34500_15_gram71 : Tree 11 := .close 83 0xa094a953a061534154a0a460541060a950a6a396a096a486a16596746593a093a953a38265a1a2818271a261a061762121806340a386a165967465938043a18280726072813265a1867184718271a261762121806340a165639496748043a182807260728132a28184718271a26150417621218065a8617460748072853281325491867182719041762121809140913061749074529380438072847182717621327073407140
private theorem box34500_15_gram71_checked : box34500_15_gram71.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box34500_15_gram71_run (by decide +kernel)

private def box34500_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram70_right.bind (run row34500Orientation.signs 8 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a18284718271a26176212180843096749274617481438043807284718271762142707140))).map Grid.toRows)
private def box34500_15_gram72_run0 : Option (Grid 11) := box34500_15_gram72_run0Rows.map Grid.ofRows
private theorem box34500_15_gram72_run0_eq : (box34500_15_gram70_right.bind (run row34500Orientation.signs 8 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a18284718271a26176212180843096749274617481438043807284718271762142707140)) = box34500_15_gram72_run0 := by decide +kernel

private def box34500_15_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram72_run0.bind (run row34500Orientation.signs 8 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a18284718271a261762121808430967492746174))).map Grid.toRows)
private def box34500_15_gram72_run8 : Option (Grid 11) := box34500_15_gram72_run8Rows.map Grid.ofRows
private theorem box34500_15_gram72_run8_eq : (box34500_15_gram72_run0.bind (run row34500Orientation.signs 8 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a18284718271a261762121808430967492746174)) = box34500_15_gram72_run8 := by decide +kernel

private def box34500_15_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram72_run8.bind (run row34500Orientation.signs 8 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a1828471))).map Grid.toRows)
private def box34500_15_gram72_run16 : Option (Grid 11) := box34500_15_gram72_run16Rows.map Grid.ofRows
private theorem box34500_15_gram72_run16_eq : (box34500_15_gram72_run8.bind (run row34500Orientation.signs 8 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a1828471)) = box34500_15_gram72_run16 := by decide +kernel

private def box34500_15_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram72_run16.bind (run row34500Orientation.signs 8 0xa1828162a15286a152a1a2818271a2612180))).map Grid.toRows)
private def box34500_15_gram72_run24 : Option (Grid 11) := box34500_15_gram72_run24Rows.map Grid.ofRows
private theorem box34500_15_gram72_run24_eq : (box34500_15_gram72_run16.bind (run row34500Orientation.signs 8 0xa1828162a15286a152a1a2818271a2612180)) = box34500_15_gram72_run24 := by decide +kernel

private def box34500_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_15_gram72_run24.bind (run row34500Orientation.signs 1 0xa182))).map Grid.toRows)
private def box34500_15_gram72_run32 : Option (Grid 11) := box34500_15_gram72_run32Rows.map Grid.ofRows
private theorem box34500_15_gram72_run32_eq : (box34500_15_gram72_run24.bind (run row34500Orientation.signs 1 0xa182)) = box34500_15_gram72_run32 := by decide +kernel

private theorem box34500_15_gram72_run : box34500_15_gram70_right.bind (run row34500Orientation.signs 33 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a18284718271a26176212180843096749274617481438043807284718271762142707140) = box34500_15_gram72_run32 :=
  run_from_eq row34500Orientation.signs 8 25 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a18284718271a26176212180843096749274617481438043807284718271762142707140 box34500_15_gram72_run0_eq (run_from_eq row34500Orientation.signs 8 17 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a18284718271a261762121808430967492746174 box34500_15_gram72_run8_eq (run_from_eq row34500Orientation.signs 8 9 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a1828471 box34500_15_gram72_run16_eq (run_from_eq row34500Orientation.signs 8 1 0xa1828162a15286a152a1a2818271a2612180 box34500_15_gram72_run24_eq (box34500_15_gram72_run32_eq))))

def box34500_15_gram72 : Tree 11 := .close 33 0xa1828162a15286a152a1a2818271a2612180a16561746593529381438043a18284718271a26176212180843096749274617481438043807284718271762142707140
private theorem box34500_15_gram72_checked : box34500_15_gram72.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box34500_15_gram72_run (by decide +kernel)

def box34500_15_gram70 : Tree 11 := .split 14 0x21808043907282718041327021409274764284717341427071407130 4 7 (-29194608781758) box34500_15_gram71 box34500_15_gram72
private theorem box34500_15_gram70_checked : box34500_15_gram70.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram70_run box34500_15_gram70_left_eq box34500_15_gram70_right_eq box34500_15_gram71_checked box34500_15_gram72_checked

def box34500_15_gram66 : Tree 11 := .split 0 0x0 0 7 (176538294099918) box34500_15_gram67 box34500_15_gram70
private theorem box34500_15_gram66_checked : box34500_15_gram66.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram66_run box34500_15_gram66_left_eq box34500_15_gram66_right_eq box34500_15_gram67_checked box34500_15_gram70_checked

def box34500_15_gram48 : Tree 11 := .split 1 0x7320 4 7 (-53751889668118) box34500_15_gram49 box34500_15_gram66
private theorem box34500_15_gram48_checked : box34500_15_gram48.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram48_run box34500_15_gram48_left_eq box34500_15_gram48_right_eq box34500_15_gram49_checked box34500_15_gram66_checked

def box34500_15_gram36 : Tree 11 := .split 0 0x0 0 7 (151981013213558) box34500_15_gram37 box34500_15_gram48
private theorem box34500_15_gram36_checked : box34500_15_gram36.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram36_run box34500_15_gram36_left_eq box34500_15_gram36_right_eq box34500_15_gram37_checked box34500_15_gram48_checked

def box34500_15_gram10 : Tree 11 := .split 0 0x0 4 7 (-102866451440838) box34500_15_gram11 box34500_15_gram36
private theorem box34500_15_gram10_checked : box34500_15_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_15_gram10_run box34500_15_gram10_left_eq box34500_15_gram10_right_eq box34500_15_gram11_checked box34500_15_gram36_checked

def box34500_15_gram0 : Tree 11 := .split 7 0x3210a16554935093915390435261 0 7 (102866451440838) box34500_15_gram1 box34500_15_gram10
private theorem box34500_15_gram0_checked : box34500_15_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_15_start = true :=
  Tree.checkToFrom_split_eq box34500_15_gram0_run box34500_15_gram0_left_eq box34500_15_gram0_right_eq box34500_15_gram1_checked box34500_15_gram10_checked

def box34500_15 : CoherenceTree 11 := .box box34500_15_gram0

theorem box34500_15_checked : box34500_15.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (200665709920282, 201095574986278) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (200665709920282, 201095574986278)) (t := box34500_15_gram0)
    box34500_15_start_eq box34500_15_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
