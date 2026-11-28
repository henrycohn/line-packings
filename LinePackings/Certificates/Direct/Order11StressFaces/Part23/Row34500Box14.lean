module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (200235844854287, 200665709920282)))).map Grid.toRows)
private def box34500_14_start : Option (Grid 11) := box34500_14_startRows.map Grid.ofRows
private theorem box34500_14_start_eq : (some (angleStart row34500Pattern row34500Cuts (200235844854287, 200665709920282))) = box34500_14_start := by decide +kernel

private def box34500_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_start.bind (run row34500Orientation.signs 6 0x3210a1655493509391539043))).map Grid.toRows)
private def box34500_14_gram0_run0 : Option (Grid 11) := box34500_14_gram0_run0Rows.map Grid.ofRows
private theorem box34500_14_gram0_run0_eq : (box34500_14_start.bind (run row34500Orientation.signs 6 0x3210a1655493509391539043)) = box34500_14_gram0_run0 := by decide +kernel

private theorem box34500_14_gram0_run : box34500_14_start.bind (run row34500Orientation.signs 6 0x3210a1655493509391539043) = box34500_14_gram0_run0 :=
  box34500_14_gram0_run0_eq

private def box34500_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram0_run0 0 0 0 7 (102039267064658) false).map Grid.toRows)
private def box34500_14_gram0_left : Option (Grid 11) := box34500_14_gram0_leftRows.map Grid.ofRows
private theorem box34500_14_gram0_left_eq : splitChild? row34500Orientation.signs box34500_14_gram0_run0 0 0 0 7 (102039267064658) false = box34500_14_gram0_left := by decide +kernel

private def box34500_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram0_run0 0 0 0 7 (102039267064658) true).map Grid.toRows)
private def box34500_14_gram0_right : Option (Grid 11) := box34500_14_gram0_rightRows.map Grid.ofRows
private theorem box34500_14_gram0_right_eq : splitChild? row34500Orientation.signs box34500_14_gram0_run0 0 0 0 7 (102039267064658) true = box34500_14_gram0_right := by decide +kernel

private def box34500_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_14_gram1_run0 : Option (Grid 11) := box34500_14_gram1_run0Rows.map Grid.ofRows
private theorem box34500_14_gram1_run0_eq : (box34500_14_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_14_gram1_run0 := by decide +kernel

private theorem box34500_14_gram1_run : box34500_14_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_14_gram1_run0 :=
  box34500_14_gram1_run0_eq

private def box34500_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram1_run0 0 0 4 7 (-102039267064658) false).map Grid.toRows)
private def box34500_14_gram1_left : Option (Grid 11) := box34500_14_gram1_leftRows.map Grid.ofRows
private theorem box34500_14_gram1_left_eq : splitChild? row34500Orientation.signs box34500_14_gram1_run0 0 0 4 7 (-102039267064658) false = box34500_14_gram1_left := by decide +kernel

private def box34500_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram1_run0 0 0 4 7 (-102039267064658) true).map Grid.toRows)
private def box34500_14_gram1_right : Option (Grid 11) := box34500_14_gram1_rightRows.map Grid.ofRows
private theorem box34500_14_gram1_right_eq : splitChild? row34500Orientation.signs box34500_14_gram1_run0 0 0 4 7 (-102039267064658) true = box34500_14_gram1_right := by decide +kernel

private def box34500_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340))).map Grid.toRows)
private def box34500_14_gram2_run0 : Option (Grid 11) := box34500_14_gram2_run0Rows.map Grid.ofRows
private theorem box34500_14_gram2_run0_eq : (box34500_14_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340)) = box34500_14_gram2_run0 := by decide +kernel

private theorem box34500_14_gram2_run : box34500_14_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340) = box34500_14_gram2_run0 :=
  box34500_14_gram2_run0_eq

private def box34500_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram2_run0 0 0 0 7 (52726045636846) false).map Grid.toRows)
private def box34500_14_gram2_left : Option (Grid 11) := box34500_14_gram2_leftRows.map Grid.ofRows
private theorem box34500_14_gram2_left_eq : splitChild? row34500Orientation.signs box34500_14_gram2_run0 0 0 0 7 (52726045636846) false = box34500_14_gram2_left := by decide +kernel

private def box34500_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram2_run0 0 0 0 7 (52726045636846) true).map Grid.toRows)
private def box34500_14_gram2_right : Option (Grid 11) := box34500_14_gram2_rightRows.map Grid.ofRows
private theorem box34500_14_gram2_right_eq : splitChild? row34500Orientation.signs box34500_14_gram2_run0 0 0 0 7 (52726045636846) true = box34500_14_gram2_right := by decide +kernel

private def box34500_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram2_left.bind (run row34500Orientation.signs 8 0x709390727041749092707340714074307310))).map Grid.toRows)
private def box34500_14_gram3_run0 : Option (Grid 11) := box34500_14_gram3_run0Rows.map Grid.ofRows
private theorem box34500_14_gram3_run0_eq : (box34500_14_gram2_left.bind (run row34500Orientation.signs 8 0x709390727041749092707340714074307310)) = box34500_14_gram3_run0 := by decide +kernel

private def box34500_14_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram3_run0.bind (run row34500Orientation.signs 1 0x7093))).map Grid.toRows)
private def box34500_14_gram3_run8 : Option (Grid 11) := box34500_14_gram3_run8Rows.map Grid.ofRows
private theorem box34500_14_gram3_run8_eq : (box34500_14_gram3_run0.bind (run row34500Orientation.signs 1 0x7093)) = box34500_14_gram3_run8 := by decide +kernel

private theorem box34500_14_gram3_run : box34500_14_gram2_left.bind (run row34500Orientation.signs 9 0x709390727041749092707340714074307310) = box34500_14_gram3_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x709390727041749092707340714074307310 box34500_14_gram3_run0_eq (box34500_14_gram3_run8_eq)

def box34500_14_gram3 : Tree 11 := .close 9 0x709390727041749092707340714074307310
private theorem box34500_14_gram3_checked : box34500_14_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram3_run (by decide +kernel)

private def box34500_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram2_right.bind (run row34500Orientation.signs 8 0x754154707430731071a570947593a78173407130))).map Grid.toRows)
private def box34500_14_gram4_run0 : Option (Grid 11) := box34500_14_gram4_run0Rows.map Grid.ofRows
private theorem box34500_14_gram4_run0_eq : (box34500_14_gram2_right.bind (run row34500Orientation.signs 8 0x754154707430731071a570947593a78173407130)) = box34500_14_gram4_run0 := by decide +kernel

private def box34500_14_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram4_run0.bind (run row34500Orientation.signs 2 0x75415470))).map Grid.toRows)
private def box34500_14_gram4_run8 : Option (Grid 11) := box34500_14_gram4_run8Rows.map Grid.ofRows
private theorem box34500_14_gram4_run8_eq : (box34500_14_gram4_run0.bind (run row34500Orientation.signs 2 0x75415470)) = box34500_14_gram4_run8 := by decide +kernel

private theorem box34500_14_gram4_run : box34500_14_gram2_right.bind (run row34500Orientation.signs 10 0x754154707430731071a570947593a78173407130) = box34500_14_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x754154707430731071a570947593a78173407130 box34500_14_gram4_run0_eq (box34500_14_gram4_run8_eq)

def box34500_14_gram4 : Tree 11 := .close 10 0x754154707430731071a570947593a78173407130
private theorem box34500_14_gram4_checked : box34500_14_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram4_run (by decide +kernel)

def box34500_14_gram2 : Tree 11 := .split 3 0x713071947340 0 7 (52726045636846) box34500_14_gram3 box34500_14_gram4
private theorem box34500_14_gram2_checked : box34500_14_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram2_run box34500_14_gram2_left_eq box34500_14_gram2_right_eq box34500_14_gram3_checked box34500_14_gram4_checked

private theorem box34500_14_gram5_run : box34500_14_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_14_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_14_gram1_right

private def box34500_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram1_right 0 0 0 7 (52726045636846) false).map Grid.toRows)
private def box34500_14_gram5_left : Option (Grid 11) := box34500_14_gram5_leftRows.map Grid.ofRows
private theorem box34500_14_gram5_left_eq : splitChild? row34500Orientation.signs box34500_14_gram1_right 0 0 0 7 (52726045636846) false = box34500_14_gram5_left := by decide +kernel

private def box34500_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram1_right 0 0 0 7 (52726045636846) true).map Grid.toRows)
private def box34500_14_gram5_right : Option (Grid 11) := box34500_14_gram5_rightRows.map Grid.ofRows
private theorem box34500_14_gram5_right_eq : splitChild? row34500Orientation.signs box34500_14_gram1_right 0 0 0 7 (52726045636846) true = box34500_14_gram5_right := by decide +kernel

private def box34500_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram5_left.bind (run row34500Orientation.signs 7 0x4075759373203210213032707340))).map Grid.toRows)
private def box34500_14_gram6_run0 : Option (Grid 11) := box34500_14_gram6_run0Rows.map Grid.ofRows
private theorem box34500_14_gram6_run0_eq : (box34500_14_gram5_left.bind (run row34500Orientation.signs 7 0x4075759373203210213032707340)) = box34500_14_gram6_run0 := by decide +kernel

private theorem box34500_14_gram6_run : box34500_14_gram5_left.bind (run row34500Orientation.signs 7 0x4075759373203210213032707340) = box34500_14_gram6_run0 :=
  box34500_14_gram6_run0_eq

def box34500_14_gram6 : Tree 11 := .close 7 0x4075759373203210213032707340
private theorem box34500_14_gram6_checked : box34500_14_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram6_run (by decide +kernel)

private def box34500_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram5_right.bind (run row34500Orientation.signs 6 0x213032102130327073407130))).map Grid.toRows)
private def box34500_14_gram7_run0 : Option (Grid 11) := box34500_14_gram7_run0Rows.map Grid.ofRows
private theorem box34500_14_gram7_run0_eq : (box34500_14_gram5_right.bind (run row34500Orientation.signs 6 0x213032102130327073407130)) = box34500_14_gram7_run0 := by decide +kernel

private theorem box34500_14_gram7_run : box34500_14_gram5_right.bind (run row34500Orientation.signs 6 0x213032102130327073407130) = box34500_14_gram7_run0 :=
  box34500_14_gram7_run0_eq

private def box34500_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram7_run0 0 0 4 7 (-52726045636846) false).map Grid.toRows)
private def box34500_14_gram7_left : Option (Grid 11) := box34500_14_gram7_leftRows.map Grid.ofRows
private theorem box34500_14_gram7_left_eq : splitChild? row34500Orientation.signs box34500_14_gram7_run0 0 0 4 7 (-52726045636846) false = box34500_14_gram7_left := by decide +kernel

private def box34500_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram7_run0 0 0 4 7 (-52726045636846) true).map Grid.toRows)
private def box34500_14_gram7_right : Option (Grid 11) := box34500_14_gram7_rightRows.map Grid.ofRows
private theorem box34500_14_gram7_right_eq : splitChild? row34500Orientation.signs box34500_14_gram7_run0 0 0 4 7 (-52726045636846) true = box34500_14_gram7_right := by decide +kernel

private def box34500_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram7_left.bind (run row34500Orientation.signs 7 0x9072923132709140731071949074))).map Grid.toRows)
private def box34500_14_gram8_run0 : Option (Grid 11) := box34500_14_gram8_run0Rows.map Grid.ofRows
private theorem box34500_14_gram8_run0_eq : (box34500_14_gram7_left.bind (run row34500Orientation.signs 7 0x9072923132709140731071949074)) = box34500_14_gram8_run0 := by decide +kernel

private theorem box34500_14_gram8_run : box34500_14_gram7_left.bind (run row34500Orientation.signs 7 0x9072923132709140731071949074) = box34500_14_gram8_run0 :=
  box34500_14_gram8_run0_eq

def box34500_14_gram8 : Tree 11 := .close 7 0x9072923132709140731071949074
private theorem box34500_14_gram8_checked : box34500_14_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram8_run (by decide +kernel)

private def box34500_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram7_right.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a06190417490987091409230913021303210607480439072762184702130927480734270327073407140))).map Grid.toRows)
private def box34500_14_gram9_run0 : Option (Grid 11) := box34500_14_gram9_run0Rows.map Grid.ofRows
private theorem box34500_14_gram9_run0_eq : (box34500_14_gram7_right.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a06190417490987091409230913021303210607480439072762184702130927480734270327073407140)) = box34500_14_gram9_run0 := by decide +kernel

private def box34500_14_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run0.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a061904174909870914092309130213032106074804390727621))).map Grid.toRows)
private def box34500_14_gram9_run8 : Option (Grid 11) := box34500_14_gram9_run8Rows.map Grid.ofRows
private theorem box34500_14_gram9_run8_eq : (box34500_14_gram9_run0.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a061904174909870914092309130213032106074804390727621)) = box34500_14_gram9_run8 := by decide +kernel

private def box34500_14_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run8.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a0619041749098709140))).map Grid.toRows)
private def box34500_14_gram9_run16 : Option (Grid 11) := box34500_14_gram9_run16Rows.map Grid.ofRows
private theorem box34500_14_gram9_run16_eq : (box34500_14_gram9_run8.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a0619041749098709140)) = box34500_14_gram9_run16 := by decide +kernel

private def box34500_14_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run16.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593))).map Grid.toRows)
private def box34500_14_gram9_run24 : Option (Grid 11) := box34500_14_gram9_run24Rows.map Grid.ofRows
private theorem box34500_14_gram9_run24_eq : (box34500_14_gram9_run16.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593)) = box34500_14_gram9_run24 := by decide +kernel

private def box34500_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run24.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a3909870327075409340))).map Grid.toRows)
private def box34500_14_gram9_run32 : Option (Grid 11) := box34500_14_gram9_run32Rows.map Grid.ofRows
private theorem box34500_14_gram9_run32_eq : (box34500_14_gram9_run24.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a3909870327075409340)) = box34500_14_gram9_run32 := by decide +kernel

private def box34500_14_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run32.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041))).map Grid.toRows)
private def box34500_14_gram9_run40 : Option (Grid 11) := box34500_14_gram9_run40Rows.map Grid.ofRows
private theorem box34500_14_gram9_run40_eq : (box34500_14_gram9_run32.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041)) = box34500_14_gram9_run40 := by decide +kernel

private def box34500_14_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run40.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a3985297))).map Grid.toRows)
private def box34500_14_gram9_run48 : Option (Grid 11) := box34500_14_gram9_run48Rows.map Grid.ofRows
private theorem box34500_14_gram9_run48_eq : (box34500_14_gram9_run40.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a3985297)) = box34500_14_gram9_run48 := by decide +kernel

private def box34500_14_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run48.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340))).map Grid.toRows)
private def box34500_14_gram9_run56 : Option (Grid 11) := box34500_14_gram9_run56Rows.map Grid.ofRows
private theorem box34500_14_gram9_run56_eq : (box34500_14_gram9_run48.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340)) = box34500_14_gram9_run56 := by decide +kernel

private def box34500_14_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run56.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a953))).map Grid.toRows)
private def box34500_14_gram9_run64 : Option (Grid 11) := box34500_14_gram9_run64Rows.map Grid.ofRows
private theorem box34500_14_gram9_run64_eq : (box34500_14_gram9_run56.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a953)) = box34500_14_gram9_run64 := by decide +kernel

private def box34500_14_gram9_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run64.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a1957195))).map Grid.toRows)
private def box34500_14_gram9_run72 : Option (Grid 11) := box34500_14_gram9_run72Rows.map Grid.ofRows
private theorem box34500_14_gram9_run72_eq : (box34500_14_gram9_run64.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a1957195)) = box34500_14_gram9_run72 := by decide +kernel

private def box34500_14_gram9_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run72.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a26152617041652163216021218052606340))).map Grid.toRows)
private def box34500_14_gram9_run80 : Option (Grid 11) := box34500_14_gram9_run80Rows.map Grid.ofRows
private theorem box34500_14_gram9_run80_eq : (box34500_14_gram9_run72.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a26152617041652163216021218052606340)) = box34500_14_gram9_run80 := by decide +kernel

private def box34500_14_gram9_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram9_run80.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a261))).map Grid.toRows)
private def box34500_14_gram9_run88 : Option (Grid 11) := box34500_14_gram9_run88Rows.map Grid.ofRows
private theorem box34500_14_gram9_run88_eq : (box34500_14_gram9_run80.bind (run row34500Orientation.signs 8 0x906496a3a95353a29072a3525361a261)) = box34500_14_gram9_run88 := by decide +kernel

private theorem box34500_14_gram9_run : box34500_14_gram7_right.bind (run row34500Orientation.signs 96 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a06190417490987091409230913021303210607480439072762184702130927480734270327073407140) = box34500_14_gram9_run88 :=
  run_from_eq row34500Orientation.signs 8 88 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a06190417490987091409230913021303210607480439072762184702130927480734270327073407140 box34500_14_gram9_run0_eq (run_from_eq row34500Orientation.signs 8 80 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a061904174909870914092309130213032106074804390727621 box34500_14_gram9_run8_eq (run_from_eq row34500Orientation.signs 8 72 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a0619041749098709140 box34500_14_gram9_run16_eq (run_from_eq row34500Orientation.signs 8 64 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593 box34500_14_gram9_run24_eq (run_from_eq row34500Orientation.signs 8 56 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a3909870327075409340 box34500_14_gram9_run32_eq (run_from_eq row34500Orientation.signs 8 48 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041 box34500_14_gram9_run40_eq (run_from_eq row34500Orientation.signs 8 40 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a3985297 box34500_14_gram9_run48_eq (run_from_eq row34500Orientation.signs 8 32 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340 box34500_14_gram9_run56_eq (run_from_eq row34500Orientation.signs 8 24 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a953 box34500_14_gram9_run64_eq (run_from_eq row34500Orientation.signs 8 16 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a1957195 box34500_14_gram9_run72_eq (run_from_eq row34500Orientation.signs 8 8 0x906496a3a95353a29072a3525361a26152617041652163216021218052606340 box34500_14_gram9_run80_eq (box34500_14_gram9_run88_eq)))))))))))

def box34500_14_gram9 : Tree 11 := .close 96 0x906496a3a95353a29072a3525361a2615261704165216321602121805260634061406120a2103210a398a098a19571959674607465a36593829352938093a95376216321602198709670327075407340634071408230213054103210a398529750977195a98560748593809375415041762160217490a390987032707540934073409140714021303210a098a9858593809390725491a06190417490987091409230913021303210607480439072762184702130927480734270327073407140
private theorem box34500_14_gram9_checked : box34500_14_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram9_run (by decide +kernel)

def box34500_14_gram7 : Tree 11 := .split 6 0x213032102130327073407130 4 7 (-52726045636846) box34500_14_gram8 box34500_14_gram9
private theorem box34500_14_gram7_checked : box34500_14_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram7_run box34500_14_gram7_left_eq box34500_14_gram7_right_eq box34500_14_gram8_checked box34500_14_gram9_checked

def box34500_14_gram5 : Tree 11 := .split 0 0x0 0 7 (52726045636846) box34500_14_gram6 box34500_14_gram7
private theorem box34500_14_gram5_checked : box34500_14_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram5_run box34500_14_gram5_left_eq box34500_14_gram5_right_eq box34500_14_gram6_checked box34500_14_gram7_checked

def box34500_14_gram1 : Tree 11 := .split 1 0x9072 4 7 (-102039267064658) box34500_14_gram2 box34500_14_gram5
private theorem box34500_14_gram1_checked : box34500_14_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram1_run box34500_14_gram1_left_eq box34500_14_gram1_right_eq box34500_14_gram2_checked box34500_14_gram5_checked

private theorem box34500_14_gram10_run : box34500_14_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_14_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_14_gram0_right

private def box34500_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram0_right 0 0 4 7 (-102039267064658) false).map Grid.toRows)
private def box34500_14_gram10_left : Option (Grid 11) := box34500_14_gram10_leftRows.map Grid.ofRows
private theorem box34500_14_gram10_left_eq : splitChild? row34500Orientation.signs box34500_14_gram0_right 0 0 4 7 (-102039267064658) false = box34500_14_gram10_left := by decide +kernel

private def box34500_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram0_right 0 0 4 7 (-102039267064658) true).map Grid.toRows)
private def box34500_14_gram10_right : Option (Grid 11) := box34500_14_gram10_rightRows.map Grid.ofRows
private theorem box34500_14_gram10_right_eq : splitChild? row34500Orientation.signs box34500_14_gram0_right 0 0 4 7 (-102039267064658) true = box34500_14_gram10_right := by decide +kernel

private theorem box34500_14_gram11_run : box34500_14_gram10_left.bind (run row34500Orientation.signs 0 0x0) = box34500_14_gram10_left :=
  run_from_zero row34500Orientation.signs 0 box34500_14_gram10_left

private def box34500_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram10_left 0 0 0 7 (151352488492470) false).map Grid.toRows)
private def box34500_14_gram11_left : Option (Grid 11) := box34500_14_gram11_leftRows.map Grid.ofRows
private theorem box34500_14_gram11_left_eq : splitChild? row34500Orientation.signs box34500_14_gram10_left 0 0 0 7 (151352488492470) false = box34500_14_gram11_left := by decide +kernel

private def box34500_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram10_left 0 0 0 7 (151352488492470) true).map Grid.toRows)
private def box34500_14_gram11_right : Option (Grid 11) := box34500_14_gram11_rightRows.map Grid.ofRows
private theorem box34500_14_gram11_right_eq : splitChild? row34500Orientation.signs box34500_14_gram10_left 0 0 0 7 (151352488492470) true = box34500_14_gram11_right := by decide +kernel

private def box34500_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram11_left.bind (run row34500Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box34500_14_gram12_run0 : Option (Grid 11) := box34500_14_gram12_run0Rows.map Grid.ofRows
private theorem box34500_14_gram12_run0_eq : (box34500_14_gram11_left.bind (run row34500Orientation.signs 2 0x71307340)) = box34500_14_gram12_run0 := by decide +kernel

private theorem box34500_14_gram12_run : box34500_14_gram11_left.bind (run row34500Orientation.signs 2 0x71307340) = box34500_14_gram12_run0 :=
  box34500_14_gram12_run0_eq

private def box34500_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram12_run0 0 0 4 7 (-151352488492470) false).map Grid.toRows)
private def box34500_14_gram12_left : Option (Grid 11) := box34500_14_gram12_leftRows.map Grid.ofRows
private theorem box34500_14_gram12_left_eq : splitChild? row34500Orientation.signs box34500_14_gram12_run0 0 0 4 7 (-151352488492470) false = box34500_14_gram12_left := by decide +kernel

private def box34500_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram12_run0 0 0 4 7 (-151352488492470) true).map Grid.toRows)
private def box34500_14_gram12_right : Option (Grid 11) := box34500_14_gram12_rightRows.map Grid.ofRows
private theorem box34500_14_gram12_right_eq : splitChild? row34500Orientation.signs box34500_14_gram12_run0 0 0 4 7 (-151352488492470) true = box34500_14_gram12_right := by decide +kernel

private def box34500_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram12_left.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165527380436072a78185716571854171305497528771a584757694759332707340))).map Grid.toRows)
private def box34500_14_gram13_run0 : Option (Grid 11) := box34500_14_gram13_run0Rows.map Grid.ofRows
private theorem box34500_14_gram13_run0_eq : (box34500_14_gram12_left.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165527380436072a78185716571854171305497528771a584757694759332707340)) = box34500_14_gram13_run0 := by decide +kernel

private def box34500_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram13_run0.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165527380436072a7818571657185417130))).map Grid.toRows)
private def box34500_14_gram13_run8 : Option (Grid 11) := box34500_14_gram13_run8Rows.map Grid.ofRows
private theorem box34500_14_gram13_run8_eq : (box34500_14_gram13_run0.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165527380436072a7818571657185417130)) = box34500_14_gram13_run8 := by decide +kernel

private def box34500_14_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram13_run8.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165))).map Grid.toRows)
private def box34500_14_gram13_run16 : Option (Grid 11) := box34500_14_gram13_run16Rows.map Grid.ofRows
private theorem box34500_14_gram13_run16_eq : (box34500_14_gram13_run8.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165)) = box34500_14_gram13_run16 := by decide +kernel

private def box34500_14_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram13_run16.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471))).map Grid.toRows)
private def box34500_14_gram13_run24 : Option (Grid 11) := box34500_14_gram13_run24Rows.map Grid.ofRows
private theorem box34500_14_gram13_run24_eq : (box34500_14_gram13_run16.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471)) = box34500_14_gram13_run24 := by decide +kernel

private def box34500_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram13_run24.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640))).map Grid.toRows)
private def box34500_14_gram13_run32 : Option (Grid 11) := box34500_14_gram13_run32Rows.map Grid.ofRows
private theorem box34500_14_gram13_run32_eq : (box34500_14_gram13_run24.bind (run row34500Orientation.signs 8 0x8064607286a176909640a1757194709490726072a781768190417690916096408640)) = box34500_14_gram13_run32 := by decide +kernel

private def box34500_14_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram13_run32.bind (run row34500Orientation.signs 8 0x8064607286a176909640a175719470949072))).map Grid.toRows)
private def box34500_14_gram13_run40 : Option (Grid 11) := box34500_14_gram13_run40Rows.map Grid.ofRows
private theorem box34500_14_gram13_run40_eq : (box34500_14_gram13_run32.bind (run row34500Orientation.signs 8 0x8064607286a176909640a175719470949072)) = box34500_14_gram13_run40 := by decide +kernel

private def box34500_14_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram13_run40.bind (run row34500Orientation.signs 1 0x8064))).map Grid.toRows)
private def box34500_14_gram13_run48 : Option (Grid 11) := box34500_14_gram13_run48Rows.map Grid.ofRows
private theorem box34500_14_gram13_run48_eq : (box34500_14_gram13_run40.bind (run row34500Orientation.signs 1 0x8064)) = box34500_14_gram13_run48 := by decide +kernel

private theorem box34500_14_gram13_run : box34500_14_gram12_left.bind (run row34500Orientation.signs 49 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165527380436072a78185716571854171305497528771a584757694759332707340) = box34500_14_gram13_run48 :=
  run_from_eq row34500Orientation.signs 8 41 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165527380436072a78185716571854171305497528771a584757694759332707340 box34500_14_gram13_run0_eq (run_from_eq row34500Orientation.signs 8 33 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165527380436072a7818571657185417130 box34500_14_gram13_run8_eq (run_from_eq row34500Orientation.signs 8 25 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165 box34500_14_gram13_run16_eq (run_from_eq row34500Orientation.signs 8 17 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471 box34500_14_gram13_run24_eq (run_from_eq row34500Orientation.signs 8 9 0x8064607286a176909640a1757194709490726072a781768190417690916096408640 box34500_14_gram13_run32_eq (run_from_eq row34500Orientation.signs 8 1 0x8064607286a176909640a175719470949072 box34500_14_gram13_run40_eq (box34500_14_gram13_run48_eq))))))

def box34500_14_gram13 : Tree 11 := .close 49 0x8064607286a176909640a1757194709490726072a781768190417690916096408640a17571949273917392536072a7818471a761769096409187908771a59875a165527380436072a78185716571854171305497528771a584757694759332707340
private theorem box34500_14_gram13_checked : box34500_14_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram13_run (by decide +kernel)

private def box34500_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram12_right.bind (run row34500Orientation.signs 2 0x75947194))).map Grid.toRows)
private def box34500_14_gram14_run0 : Option (Grid 11) := box34500_14_gram14_run0Rows.map Grid.ofRows
private theorem box34500_14_gram14_run0_eq : (box34500_14_gram12_right.bind (run row34500Orientation.signs 2 0x75947194)) = box34500_14_gram14_run0 := by decide +kernel

private theorem box34500_14_gram14_run : box34500_14_gram12_right.bind (run row34500Orientation.signs 2 0x75947194) = box34500_14_gram14_run0 :=
  box34500_14_gram14_run0_eq

private def box34500_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram14_run0 0 0 0 7 (126695877778564) false).map Grid.toRows)
private def box34500_14_gram14_left : Option (Grid 11) := box34500_14_gram14_leftRows.map Grid.ofRows
private theorem box34500_14_gram14_left_eq : splitChild? row34500Orientation.signs box34500_14_gram14_run0 0 0 0 7 (126695877778564) false = box34500_14_gram14_left := by decide +kernel

private def box34500_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram14_run0 0 0 0 7 (126695877778564) true).map Grid.toRows)
private def box34500_14_gram14_right : Option (Grid 11) := box34500_14_gram14_rightRows.map Grid.ofRows
private theorem box34500_14_gram14_right_eq : splitChild? row34500Orientation.signs box34500_14_gram14_run0 0 0 0 7 (126695877778564) true = box34500_14_gram14_right := by decide +kernel

private def box34500_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box34500_14_gram15_run0 : Option (Grid 11) := box34500_14_gram15_run0Rows.map Grid.ofRows
private theorem box34500_14_gram15_run0_eq : (box34500_14_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072)) = box34500_14_gram15_run0 := by decide +kernel

private theorem box34500_14_gram15_run : box34500_14_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072) = box34500_14_gram15_run0 :=
  box34500_14_gram15_run0_eq

def box34500_14_gram15 : Tree 11 := .close 3 0x709490749072
private theorem box34500_14_gram15_checked : box34500_14_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram15_run (by decide +kernel)

private def box34500_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram14_right.bind (run row34500Orientation.signs 8 0x741071949154547154305073759373407140))).map Grid.toRows)
private def box34500_14_gram16_run0 : Option (Grid 11) := box34500_14_gram16_run0Rows.map Grid.ofRows
private theorem box34500_14_gram16_run0_eq : (box34500_14_gram14_right.bind (run row34500Orientation.signs 8 0x741071949154547154305073759373407140)) = box34500_14_gram16_run0 := by decide +kernel

private def box34500_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram16_run0.bind (run row34500Orientation.signs 1 0x7410))).map Grid.toRows)
private def box34500_14_gram16_run8 : Option (Grid 11) := box34500_14_gram16_run8Rows.map Grid.ofRows
private theorem box34500_14_gram16_run8_eq : (box34500_14_gram16_run0.bind (run row34500Orientation.signs 1 0x7410)) = box34500_14_gram16_run8 := by decide +kernel

private theorem box34500_14_gram16_run : box34500_14_gram14_right.bind (run row34500Orientation.signs 9 0x741071949154547154305073759373407140) = box34500_14_gram16_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x741071949154547154305073759373407140 box34500_14_gram16_run0_eq (box34500_14_gram16_run8_eq)

def box34500_14_gram16 : Tree 11 := .close 9 0x741071949154547154305073759373407140
private theorem box34500_14_gram16_checked : box34500_14_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram16_run (by decide +kernel)

def box34500_14_gram14 : Tree 11 := .split 2 0x75947194 0 7 (126695877778564) box34500_14_gram15 box34500_14_gram16
private theorem box34500_14_gram14_checked : box34500_14_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram14_run box34500_14_gram14_left_eq box34500_14_gram14_right_eq box34500_14_gram15_checked box34500_14_gram16_checked

def box34500_14_gram12 : Tree 11 := .split 2 0x71307340 4 7 (-151352488492470) box34500_14_gram13 box34500_14_gram14
private theorem box34500_14_gram12_checked : box34500_14_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram12_run box34500_14_gram12_left_eq box34500_14_gram12_right_eq box34500_14_gram13_checked box34500_14_gram14_checked

private def box34500_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram11_right.bind (run row34500Orientation.signs 1 0x7320))).map Grid.toRows)
private def box34500_14_gram17_run0 : Option (Grid 11) := box34500_14_gram17_run0Rows.map Grid.ofRows
private theorem box34500_14_gram17_run0_eq : (box34500_14_gram11_right.bind (run row34500Orientation.signs 1 0x7320)) = box34500_14_gram17_run0 := by decide +kernel

private theorem box34500_14_gram17_run : box34500_14_gram11_right.bind (run row34500Orientation.signs 1 0x7320) = box34500_14_gram17_run0 :=
  box34500_14_gram17_run0_eq

private def box34500_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram17_run0 0 0 4 7 (-151352488492470) false).map Grid.toRows)
private def box34500_14_gram17_left : Option (Grid 11) := box34500_14_gram17_leftRows.map Grid.ofRows
private theorem box34500_14_gram17_left_eq : splitChild? row34500Orientation.signs box34500_14_gram17_run0 0 0 4 7 (-151352488492470) false = box34500_14_gram17_left := by decide +kernel

private def box34500_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram17_run0 0 0 4 7 (-151352488492470) true).map Grid.toRows)
private def box34500_14_gram17_right : Option (Grid 11) := box34500_14_gram17_rightRows.map Grid.ofRows
private theorem box34500_14_gram17_right_eq : splitChild? row34500Orientation.signs box34500_14_gram17_run0 0 0 4 7 (-151352488492470) true = box34500_14_gram17_right := by decide +kernel

private def box34500_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram17_left.bind (run row34500Orientation.signs 8 0x6072927392537620527360725287759382703270769473948074))).map Grid.toRows)
private def box34500_14_gram18_run0 : Option (Grid 11) := box34500_14_gram18_run0Rows.map Grid.ofRows
private theorem box34500_14_gram18_run0_eq : (box34500_14_gram17_left.bind (run row34500Orientation.signs 8 0x6072927392537620527360725287759382703270769473948074)) = box34500_14_gram18_run0 := by decide +kernel

private def box34500_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram18_run0.bind (run row34500Orientation.signs 5 0x60729273925376205273))).map Grid.toRows)
private def box34500_14_gram18_run8 : Option (Grid 11) := box34500_14_gram18_run8Rows.map Grid.ofRows
private theorem box34500_14_gram18_run8_eq : (box34500_14_gram18_run0.bind (run row34500Orientation.signs 5 0x60729273925376205273)) = box34500_14_gram18_run8 := by decide +kernel

private theorem box34500_14_gram18_run : box34500_14_gram17_left.bind (run row34500Orientation.signs 13 0x6072927392537620527360725287759382703270769473948074) = box34500_14_gram18_run8 :=
  run_from_eq row34500Orientation.signs 8 5 0x6072927392537620527360725287759382703270769473948074 box34500_14_gram18_run0_eq (box34500_14_gram18_run8_eq)

private def box34500_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram18_run8 0 0 0 7 (176009099206376) false).map Grid.toRows)
private def box34500_14_gram18_left : Option (Grid 11) := box34500_14_gram18_leftRows.map Grid.ofRows
private theorem box34500_14_gram18_left_eq : splitChild? row34500Orientation.signs box34500_14_gram18_run8 0 0 0 7 (176009099206376) false = box34500_14_gram18_left := by decide +kernel

private def box34500_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram18_run8 0 0 0 7 (176009099206376) true).map Grid.toRows)
private def box34500_14_gram18_right : Option (Grid 11) := box34500_14_gram18_rightRows.map Grid.ofRows
private theorem box34500_14_gram18_right_eq : splitChild? row34500Orientation.signs box34500_14_gram18_run8 0 0 0 7 (176009099206376) true = box34500_14_gram18_right := by decide +kernel

private def box34500_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram18_left.bind (run row34500Orientation.signs 8 0x8064607286a176a1a78176218640213032102196a17592736092a7819640213084979087a195a975719475939832913282703270734071302130))).map Grid.toRows)
private def box34500_14_gram19_run0 : Option (Grid 11) := box34500_14_gram19_run0Rows.map Grid.ofRows
private theorem box34500_14_gram19_run0_eq : (box34500_14_gram18_left.bind (run row34500Orientation.signs 8 0x8064607286a176a1a78176218640213032102196a17592736092a7819640213084979087a195a975719475939832913282703270734071302130)) = box34500_14_gram19_run0 := by decide +kernel

private def box34500_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram19_run0.bind (run row34500Orientation.signs 8 0x8064607286a176a1a78176218640213032102196a17592736092a7819640213084979087a195a9757194))).map Grid.toRows)
private def box34500_14_gram19_run8 : Option (Grid 11) := box34500_14_gram19_run8Rows.map Grid.ofRows
private theorem box34500_14_gram19_run8_eq : (box34500_14_gram19_run0.bind (run row34500Orientation.signs 8 0x8064607286a176a1a78176218640213032102196a17592736092a7819640213084979087a195a9757194)) = box34500_14_gram19_run8 := by decide +kernel

private def box34500_14_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram19_run8.bind (run row34500Orientation.signs 8 0x8064607286a176a1a78176218640213032102196a17592736092))).map Grid.toRows)
private def box34500_14_gram19_run16 : Option (Grid 11) := box34500_14_gram19_run16Rows.map Grid.ofRows
private theorem box34500_14_gram19_run16_eq : (box34500_14_gram19_run8.bind (run row34500Orientation.signs 8 0x8064607286a176a1a78176218640213032102196a17592736092)) = box34500_14_gram19_run16 := by decide +kernel

private def box34500_14_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram19_run16.bind (run row34500Orientation.signs 5 0x8064607286a176a1a781))).map Grid.toRows)
private def box34500_14_gram19_run24 : Option (Grid 11) := box34500_14_gram19_run24Rows.map Grid.ofRows
private theorem box34500_14_gram19_run24_eq : (box34500_14_gram19_run16.bind (run row34500Orientation.signs 5 0x8064607286a176a1a781)) = box34500_14_gram19_run24 := by decide +kernel

private theorem box34500_14_gram19_run : box34500_14_gram18_left.bind (run row34500Orientation.signs 29 0x8064607286a176a1a78176218640213032102196a17592736092a7819640213084979087a195a975719475939832913282703270734071302130) = box34500_14_gram19_run24 :=
  run_from_eq row34500Orientation.signs 8 21 0x8064607286a176a1a78176218640213032102196a17592736092a7819640213084979087a195a975719475939832913282703270734071302130 box34500_14_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 13 0x8064607286a176a1a78176218640213032102196a17592736092a7819640213084979087a195a9757194 box34500_14_gram19_run8_eq (run_from_eq row34500Orientation.signs 8 5 0x8064607286a176a1a78176218640213032102196a17592736092 box34500_14_gram19_run16_eq (box34500_14_gram19_run24_eq)))

def box34500_14_gram19 : Tree 11 := .close 29 0x8064607286a176a1a78176218640213032102196a17592736092a7819640213084979087a195a975719475939832913282703270734071302130
private theorem box34500_14_gram19_checked : box34500_14_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram19_run (by decide +kernel)

private def box34500_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram18_right.bind (run row34500Orientation.signs 8 0x81a6a17571847593a78186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320))).map Grid.toRows)
private def box34500_14_gram20_run0 : Option (Grid 11) := box34500_14_gram20_run0Rows.map Grid.ofRows
private theorem box34500_14_gram20_run0_eq : (box34500_14_gram18_right.bind (run row34500Orientation.signs 8 0x81a6a17571847593a78186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320)) = box34500_14_gram20_run0 := by decide +kernel

private def box34500_14_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram20_run0.bind (run row34500Orientation.signs 8 0x81a6a17571847593a78186407340614071308497a195a975759398739173714360729832))).map Grid.toRows)
private def box34500_14_gram20_run8 : Option (Grid 11) := box34500_14_gram20_run8Rows.map Grid.ofRows
private theorem box34500_14_gram20_run8_eq : (box34500_14_gram20_run0.bind (run row34500Orientation.signs 8 0x81a6a17571847593a78186407340614071308497a195a975759398739173714360729832)) = box34500_14_gram20_run8 := by decide +kernel

private def box34500_14_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram20_run8.bind (run row34500Orientation.signs 8 0x81a6a17571847593a78186407340614071308497))).map Grid.toRows)
private def box34500_14_gram20_run16 : Option (Grid 11) := box34500_14_gram20_run16Rows.map Grid.ofRows
private theorem box34500_14_gram20_run16_eq : (box34500_14_gram20_run8.bind (run row34500Orientation.signs 8 0x81a6a17571847593a78186407340614071308497)) = box34500_14_gram20_run16 := by decide +kernel

private def box34500_14_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram20_run16.bind (run row34500Orientation.signs 2 0x81a6a175))).map Grid.toRows)
private def box34500_14_gram20_run24 : Option (Grid 11) := box34500_14_gram20_run24Rows.map Grid.ofRows
private theorem box34500_14_gram20_run24_eq : (box34500_14_gram20_run16.bind (run row34500Orientation.signs 2 0x81a6a175)) = box34500_14_gram20_run24 := by decide +kernel

private theorem box34500_14_gram20_run : box34500_14_gram18_right.bind (run row34500Orientation.signs 26 0x81a6a17571847593a78186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320) = box34500_14_gram20_run24 :=
  run_from_eq row34500Orientation.signs 8 18 0x81a6a17571847593a78186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320 box34500_14_gram20_run0_eq (run_from_eq row34500Orientation.signs 8 10 0x81a6a17571847593a78186407340614071308497a195a975759398739173714360729832 box34500_14_gram20_run8_eq (run_from_eq row34500Orientation.signs 8 2 0x81a6a17571847593a78186407340614071308497 box34500_14_gram20_run16_eq (box34500_14_gram20_run24_eq)))

def box34500_14_gram20 : Tree 11 := .close 26 0x81a6a17571847593a78186407340614071308497a195a97575939873917371436072983270328270327076407340713076207320
private theorem box34500_14_gram20_checked : box34500_14_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram20_run (by decide +kernel)

def box34500_14_gram18 : Tree 11 := .split 13 0x6072927392537620527360725287759382703270769473948074 0 7 (176009099206376) box34500_14_gram19 box34500_14_gram20
private theorem box34500_14_gram18_checked : box34500_14_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram18_run box34500_14_gram18_left_eq box34500_14_gram18_right_eq box34500_14_gram19_checked box34500_14_gram20_checked

private theorem box34500_14_gram21_run : box34500_14_gram17_right.bind (run row34500Orientation.signs 0 0x0) = box34500_14_gram17_right :=
  run_from_zero row34500Orientation.signs 0 box34500_14_gram17_right

private def box34500_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram17_right 0 0 0 7 (176009099206376) false).map Grid.toRows)
private def box34500_14_gram21_left : Option (Grid 11) := box34500_14_gram21_leftRows.map Grid.ofRows
private theorem box34500_14_gram21_left_eq : splitChild? row34500Orientation.signs box34500_14_gram17_right 0 0 0 7 (176009099206376) false = box34500_14_gram21_left := by decide +kernel

private def box34500_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram17_right 0 0 0 7 (176009099206376) true).map Grid.toRows)
private def box34500_14_gram21_right : Option (Grid 11) := box34500_14_gram21_rightRows.map Grid.ofRows
private theorem box34500_14_gram21_right_eq : splitChild? row34500Orientation.signs box34500_14_gram17_right 0 0 0 7 (176009099206376) true = box34500_14_gram21_right := by decide +kernel

private def box34500_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram21_left.bind (run row34500Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box34500_14_gram22_run0 : Option (Grid 11) := box34500_14_gram22_run0Rows.map Grid.ofRows
private theorem box34500_14_gram22_run0_eq : (box34500_14_gram21_left.bind (run row34500Orientation.signs 2 0x71307340)) = box34500_14_gram22_run0 := by decide +kernel

private theorem box34500_14_gram22_run : box34500_14_gram21_left.bind (run row34500Orientation.signs 2 0x71307340) = box34500_14_gram22_run0 :=
  box34500_14_gram22_run0_eq

private def box34500_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram22_run0 0 0 4 7 (-126695877778564) false).map Grid.toRows)
private def box34500_14_gram22_left : Option (Grid 11) := box34500_14_gram22_leftRows.map Grid.ofRows
private theorem box34500_14_gram22_left_eq : splitChild? row34500Orientation.signs box34500_14_gram22_run0 0 0 4 7 (-126695877778564) false = box34500_14_gram22_left := by decide +kernel

private def box34500_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram22_run0 0 0 4 7 (-126695877778564) true).map Grid.toRows)
private def box34500_14_gram22_right : Option (Grid 11) := box34500_14_gram22_rightRows.map Grid.ofRows
private theorem box34500_14_gram22_right_eq : splitChild? row34500Orientation.signs box34500_14_gram22_run0 0 0 4 7 (-126695877778564) true = box34500_14_gram22_right := by decide +kernel

private def box34500_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram22_left.bind (run row34500Orientation.signs 8 0x9470709490749054504354715497759373407140))).map Grid.toRows)
private def box34500_14_gram23_run0 : Option (Grid 11) := box34500_14_gram23_run0Rows.map Grid.ofRows
private theorem box34500_14_gram23_run0_eq : (box34500_14_gram22_left.bind (run row34500Orientation.signs 8 0x9470709490749054504354715497759373407140)) = box34500_14_gram23_run0 := by decide +kernel

private def box34500_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram23_run0.bind (run row34500Orientation.signs 2 0x94707094))).map Grid.toRows)
private def box34500_14_gram23_run8 : Option (Grid 11) := box34500_14_gram23_run8Rows.map Grid.ofRows
private theorem box34500_14_gram23_run8_eq : (box34500_14_gram23_run0.bind (run row34500Orientation.signs 2 0x94707094)) = box34500_14_gram23_run8 := by decide +kernel

private theorem box34500_14_gram23_run : box34500_14_gram22_left.bind (run row34500Orientation.signs 10 0x9470709490749054504354715497759373407140) = box34500_14_gram23_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x9470709490749054504354715497759373407140 box34500_14_gram23_run0_eq (box34500_14_gram23_run8_eq)

def box34500_14_gram23 : Tree 11 := .close 10 0x9470709490749054504354715497759373407140
private theorem box34500_14_gram23_checked : box34500_14_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram23_run (by decide +kernel)

private def box34500_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram22_right.bind (run row34500Orientation.signs 8 0x709490749041917491767194967476424270))).map Grid.toRows)
private def box34500_14_gram24_run0 : Option (Grid 11) := box34500_14_gram24_run0Rows.map Grid.ofRows
private theorem box34500_14_gram24_run0_eq : (box34500_14_gram22_right.bind (run row34500Orientation.signs 8 0x709490749041917491767194967476424270)) = box34500_14_gram24_run0 := by decide +kernel

private def box34500_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram24_run0.bind (run row34500Orientation.signs 1 0x7094))).map Grid.toRows)
private def box34500_14_gram24_run8 : Option (Grid 11) := box34500_14_gram24_run8Rows.map Grid.ofRows
private theorem box34500_14_gram24_run8_eq : (box34500_14_gram24_run0.bind (run row34500Orientation.signs 1 0x7094)) = box34500_14_gram24_run8 := by decide +kernel

private theorem box34500_14_gram24_run : box34500_14_gram22_right.bind (run row34500Orientation.signs 9 0x709490749041917491767194967476424270) = box34500_14_gram24_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x709490749041917491767194967476424270 box34500_14_gram24_run0_eq (box34500_14_gram24_run8_eq)

def box34500_14_gram24 : Tree 11 := .close 9 0x709490749041917491767194967476424270
private theorem box34500_14_gram24_checked : box34500_14_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram24_run (by decide +kernel)

def box34500_14_gram22 : Tree 11 := .split 2 0x71307340 4 7 (-126695877778564) box34500_14_gram23 box34500_14_gram24
private theorem box34500_14_gram22_checked : box34500_14_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram22_run box34500_14_gram22_left_eq box34500_14_gram22_right_eq box34500_14_gram23_checked box34500_14_gram24_checked

private def box34500_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram21_right.bind (run row34500Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box34500_14_gram25_run0 : Option (Grid 11) := box34500_14_gram25_run0Rows.map Grid.ofRows
private theorem box34500_14_gram25_run0_eq : (box34500_14_gram21_right.bind (run row34500Orientation.signs 3 0x713073407320)) = box34500_14_gram25_run0 := by decide +kernel

private theorem box34500_14_gram25_run : box34500_14_gram21_right.bind (run row34500Orientation.signs 3 0x713073407320) = box34500_14_gram25_run0 :=
  box34500_14_gram25_run0_eq

private def box34500_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram25_run0 0 0 4 7 (-126695877778564) false).map Grid.toRows)
private def box34500_14_gram25_left : Option (Grid 11) := box34500_14_gram25_leftRows.map Grid.ofRows
private theorem box34500_14_gram25_left_eq : splitChild? row34500Orientation.signs box34500_14_gram25_run0 0 0 4 7 (-126695877778564) false = box34500_14_gram25_left := by decide +kernel

private def box34500_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram25_run0 0 0 4 7 (-126695877778564) true).map Grid.toRows)
private def box34500_14_gram25_right : Option (Grid 11) := box34500_14_gram25_rightRows.map Grid.ofRows
private theorem box34500_14_gram25_right_eq : splitChild? row34500Orientation.signs box34500_14_gram25_run0 0 0 4 7 (-126695877778564) true = box34500_14_gram25_right := by decide +kernel

private def box34500_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram25_left.bind (run row34500Orientation.signs 7 0x7194913292732130927432707340))).map Grid.toRows)
private def box34500_14_gram26_run0 : Option (Grid 11) := box34500_14_gram26_run0Rows.map Grid.ofRows
private theorem box34500_14_gram26_run0_eq : (box34500_14_gram25_left.bind (run row34500Orientation.signs 7 0x7194913292732130927432707340)) = box34500_14_gram26_run0 := by decide +kernel

private theorem box34500_14_gram26_run : box34500_14_gram25_left.bind (run row34500Orientation.signs 7 0x7194913292732130927432707340) = box34500_14_gram26_run0 :=
  box34500_14_gram26_run0_eq

private def box34500_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram26_run0 0 0 0 7 (188337404563329) false).map Grid.toRows)
private def box34500_14_gram26_left : Option (Grid 11) := box34500_14_gram26_leftRows.map Grid.ofRows
private theorem box34500_14_gram26_left_eq : splitChild? row34500Orientation.signs box34500_14_gram26_run0 0 0 0 7 (188337404563329) false = box34500_14_gram26_left := by decide +kernel

private def box34500_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram26_run0 0 0 0 7 (188337404563329) true).map Grid.toRows)
private def box34500_14_gram26_right : Option (Grid 11) := box34500_14_gram26_rightRows.map Grid.ofRows
private theorem box34500_14_gram26_right_eq : splitChild? row34500Orientation.signs box34500_14_gram26_run0 0 0 0 7 (188337404563329) true = box34500_14_gram26_right := by decide +kernel

private def box34500_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram26_left.bind (run row34500Orientation.signs 8 0x81a6a175a781867176212130a195a9757593327073407130))).map Grid.toRows)
private def box34500_14_gram27_run0 : Option (Grid 11) := box34500_14_gram27_run0Rows.map Grid.ofRows
private theorem box34500_14_gram27_run0_eq : (box34500_14_gram26_left.bind (run row34500Orientation.signs 8 0x81a6a175a781867176212130a195a9757593327073407130)) = box34500_14_gram27_run0 := by decide +kernel

private def box34500_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram27_run0.bind (run row34500Orientation.signs 4 0x81a6a175a7818671))).map Grid.toRows)
private def box34500_14_gram27_run8 : Option (Grid 11) := box34500_14_gram27_run8Rows.map Grid.ofRows
private theorem box34500_14_gram27_run8_eq : (box34500_14_gram27_run0.bind (run row34500Orientation.signs 4 0x81a6a175a7818671)) = box34500_14_gram27_run8 := by decide +kernel

private theorem box34500_14_gram27_run : box34500_14_gram26_left.bind (run row34500Orientation.signs 12 0x81a6a175a781867176212130a195a9757593327073407130) = box34500_14_gram27_run8 :=
  run_from_eq row34500Orientation.signs 8 4 0x81a6a175a781867176212130a195a9757593327073407130 box34500_14_gram27_run0_eq (box34500_14_gram27_run8_eq)

def box34500_14_gram27 : Tree 11 := .close 12 0x81a6a175a781867176212130a195a9757593327073407130
private theorem box34500_14_gram27_checked : box34500_14_gram27.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram27_run (by decide +kernel)

private def box34500_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram26_right.bind (run row34500Orientation.signs 8 0x81a6a175a7818671762171302130a195a9757593327073407320))).map Grid.toRows)
private def box34500_14_gram28_run0 : Option (Grid 11) := box34500_14_gram28_run0Rows.map Grid.ofRows
private theorem box34500_14_gram28_run0_eq : (box34500_14_gram26_right.bind (run row34500Orientation.signs 8 0x81a6a175a7818671762171302130a195a9757593327073407320)) = box34500_14_gram28_run0 := by decide +kernel

private def box34500_14_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram28_run0.bind (run row34500Orientation.signs 5 0x81a6a175a78186717621))).map Grid.toRows)
private def box34500_14_gram28_run8 : Option (Grid 11) := box34500_14_gram28_run8Rows.map Grid.ofRows
private theorem box34500_14_gram28_run8_eq : (box34500_14_gram28_run0.bind (run row34500Orientation.signs 5 0x81a6a175a78186717621)) = box34500_14_gram28_run8 := by decide +kernel

private theorem box34500_14_gram28_run : box34500_14_gram26_right.bind (run row34500Orientation.signs 13 0x81a6a175a7818671762171302130a195a9757593327073407320) = box34500_14_gram28_run8 :=
  run_from_eq row34500Orientation.signs 8 5 0x81a6a175a7818671762171302130a195a9757593327073407320 box34500_14_gram28_run0_eq (box34500_14_gram28_run8_eq)

def box34500_14_gram28 : Tree 11 := .close 13 0x81a6a175a7818671762171302130a195a9757593327073407320
private theorem box34500_14_gram28_checked : box34500_14_gram28.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram28_run (by decide +kernel)

def box34500_14_gram26 : Tree 11 := .split 7 0x7194913292732130927432707340 0 7 (188337404563329) box34500_14_gram27 box34500_14_gram28
private theorem box34500_14_gram26_checked : box34500_14_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram26_run box34500_14_gram26_left_eq box34500_14_gram26_right_eq box34500_14_gram27_checked box34500_14_gram28_checked

private def box34500_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram25_right.bind (run row34500Orientation.signs 8 0xa05196745093762193409074768190417194917491545471862175938271213075949274327073407140))).map Grid.toRows)
private def box34500_14_gram29_run0 : Option (Grid 11) := box34500_14_gram29_run0Rows.map Grid.ofRows
private theorem box34500_14_gram29_run0_eq : (box34500_14_gram25_right.bind (run row34500Orientation.signs 8 0xa05196745093762193409074768190417194917491545471862175938271213075949274327073407140)) = box34500_14_gram29_run0 := by decide +kernel

private def box34500_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram29_run0.bind (run row34500Orientation.signs 8 0xa051967450937621934090747681904171949174915454718621))).map Grid.toRows)
private def box34500_14_gram29_run8 : Option (Grid 11) := box34500_14_gram29_run8Rows.map Grid.ofRows
private theorem box34500_14_gram29_run8_eq : (box34500_14_gram29_run0.bind (run row34500Orientation.signs 8 0xa051967450937621934090747681904171949174915454718621)) = box34500_14_gram29_run8 := by decide +kernel

private def box34500_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram29_run8.bind (run row34500Orientation.signs 5 0xa0519674509376219340))).map Grid.toRows)
private def box34500_14_gram29_run16 : Option (Grid 11) := box34500_14_gram29_run16Rows.map Grid.ofRows
private theorem box34500_14_gram29_run16_eq : (box34500_14_gram29_run8.bind (run row34500Orientation.signs 5 0xa0519674509376219340)) = box34500_14_gram29_run16 := by decide +kernel

private theorem box34500_14_gram29_run : box34500_14_gram25_right.bind (run row34500Orientation.signs 21 0xa05196745093762193409074768190417194917491545471862175938271213075949274327073407140) = box34500_14_gram29_run16 :=
  run_from_eq row34500Orientation.signs 8 13 0xa05196745093762193409074768190417194917491545471862175938271213075949274327073407140 box34500_14_gram29_run0_eq (run_from_eq row34500Orientation.signs 8 5 0xa051967450937621934090747681904171949174915454718621 box34500_14_gram29_run8_eq (box34500_14_gram29_run16_eq))

private def box34500_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram29_run16 0 0 0 7 (188337404563329) false).map Grid.toRows)
private def box34500_14_gram29_left : Option (Grid 11) := box34500_14_gram29_leftRows.map Grid.ofRows
private theorem box34500_14_gram29_left_eq : splitChild? row34500Orientation.signs box34500_14_gram29_run16 0 0 0 7 (188337404563329) false = box34500_14_gram29_left := by decide +kernel

private def box34500_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram29_run16 0 0 0 7 (188337404563329) true).map Grid.toRows)
private def box34500_14_gram29_right : Option (Grid 11) := box34500_14_gram29_rightRows.map Grid.ofRows
private theorem box34500_14_gram29_right_eq : splitChild? row34500Orientation.signs box34500_14_gram29_run16 0 0 0 7 (188337404563329) true = box34500_14_gram29_right := by decide +kernel

private def box34500_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram29_left.bind (run row34500Orientation.signs 8 0x81a6a175a7818671a1656571762121307593327073407140))).map Grid.toRows)
private def box34500_14_gram30_run0 : Option (Grid 11) := box34500_14_gram30_run0Rows.map Grid.ofRows
private theorem box34500_14_gram30_run0_eq : (box34500_14_gram29_left.bind (run row34500Orientation.signs 8 0x81a6a175a7818671a1656571762121307593327073407140)) = box34500_14_gram30_run0 := by decide +kernel

private def box34500_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram30_run0.bind (run row34500Orientation.signs 4 0x81a6a175a7818671))).map Grid.toRows)
private def box34500_14_gram30_run8 : Option (Grid 11) := box34500_14_gram30_run8Rows.map Grid.ofRows
private theorem box34500_14_gram30_run8_eq : (box34500_14_gram30_run0.bind (run row34500Orientation.signs 4 0x81a6a175a7818671)) = box34500_14_gram30_run8 := by decide +kernel

private theorem box34500_14_gram30_run : box34500_14_gram29_left.bind (run row34500Orientation.signs 12 0x81a6a175a7818671a1656571762121307593327073407140) = box34500_14_gram30_run8 :=
  run_from_eq row34500Orientation.signs 8 4 0x81a6a175a7818671a1656571762121307593327073407140 box34500_14_gram30_run0_eq (box34500_14_gram30_run8_eq)

def box34500_14_gram30 : Tree 11 := .close 12 0x81a6a175a7818671a1656571762121307593327073407140
private theorem box34500_14_gram30_checked : box34500_14_gram30.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram30_run (by decide +kernel)

private def box34500_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram29_right.bind (run row34500Orientation.signs 8 0xa195a960a0619640a1656092964065a885a6609260728671857165717621213075939273327073407140))).map Grid.toRows)
private def box34500_14_gram31_run0 : Option (Grid 11) := box34500_14_gram31_run0Rows.map Grid.ofRows
private theorem box34500_14_gram31_run0_eq : (box34500_14_gram29_right.bind (run row34500Orientation.signs 8 0xa195a960a0619640a1656092964065a885a6609260728671857165717621213075939273327073407140)) = box34500_14_gram31_run0 := by decide +kernel

private def box34500_14_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram31_run0.bind (run row34500Orientation.signs 8 0xa195a960a0619640a1656092964065a885a66092607286718571))).map Grid.toRows)
private def box34500_14_gram31_run8 : Option (Grid 11) := box34500_14_gram31_run8Rows.map Grid.ofRows
private theorem box34500_14_gram31_run8_eq : (box34500_14_gram31_run0.bind (run row34500Orientation.signs 8 0xa195a960a0619640a1656092964065a885a66092607286718571)) = box34500_14_gram31_run8 := by decide +kernel

private def box34500_14_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram31_run8.bind (run row34500Orientation.signs 5 0xa195a960a0619640a165))).map Grid.toRows)
private def box34500_14_gram31_run16 : Option (Grid 11) := box34500_14_gram31_run16Rows.map Grid.ofRows
private theorem box34500_14_gram31_run16_eq : (box34500_14_gram31_run8.bind (run row34500Orientation.signs 5 0xa195a960a0619640a165)) = box34500_14_gram31_run16 := by decide +kernel

private theorem box34500_14_gram31_run : box34500_14_gram29_right.bind (run row34500Orientation.signs 21 0xa195a960a0619640a1656092964065a885a6609260728671857165717621213075939273327073407140) = box34500_14_gram31_run16 :=
  run_from_eq row34500Orientation.signs 8 13 0xa195a960a0619640a1656092964065a885a6609260728671857165717621213075939273327073407140 box34500_14_gram31_run0_eq (run_from_eq row34500Orientation.signs 8 5 0xa195a960a0619640a1656092964065a885a66092607286718571 box34500_14_gram31_run8_eq (box34500_14_gram31_run16_eq))

private def box34500_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram31_run16 0 0 4 7 (-114367572421611) false).map Grid.toRows)
private def box34500_14_gram31_left : Option (Grid 11) := box34500_14_gram31_leftRows.map Grid.ofRows
private theorem box34500_14_gram31_left_eq : splitChild? row34500Orientation.signs box34500_14_gram31_run16 0 0 4 7 (-114367572421611) false = box34500_14_gram31_left := by decide +kernel

private def box34500_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram31_run16 0 0 4 7 (-114367572421611) true).map Grid.toRows)
private def box34500_14_gram31_right : Option (Grid 11) := box34500_14_gram31_rightRows.map Grid.ofRows
private theorem box34500_14_gram31_right_eq : splitChild? row34500Orientation.signs box34500_14_gram31_run16 0 0 4 7 (-114367572421611) true = box34500_14_gram31_right := by decide +kernel

private def box34500_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram31_left.bind (run row34500Orientation.signs 6 0x81a6a1757593a78173407140))).map Grid.toRows)
private def box34500_14_gram32_run0 : Option (Grid 11) := box34500_14_gram32_run0Rows.map Grid.ofRows
private theorem box34500_14_gram32_run0_eq : (box34500_14_gram31_left.bind (run row34500Orientation.signs 6 0x81a6a1757593a78173407140)) = box34500_14_gram32_run0 := by decide +kernel

private theorem box34500_14_gram32_run : box34500_14_gram31_left.bind (run row34500Orientation.signs 6 0x81a6a1757593a78173407140) = box34500_14_gram32_run0 :=
  box34500_14_gram32_run0_eq

def box34500_14_gram32 : Tree 11 := .close 6 0x81a6a1757593a78173407140
private theorem box34500_14_gram32_checked : box34500_14_gram32.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram32_run (by decide +kernel)

private def box34500_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram31_right.bind (run row34500Orientation.signs 8 0x81a686a5a175a7818671857176217140))).map Grid.toRows)
private def box34500_14_gram33_run0 : Option (Grid 11) := box34500_14_gram33_run0Rows.map Grid.ofRows
private theorem box34500_14_gram33_run0_eq : (box34500_14_gram31_right.bind (run row34500Orientation.signs 8 0x81a686a5a175a7818671857176217140)) = box34500_14_gram33_run0 := by decide +kernel

private theorem box34500_14_gram33_run : box34500_14_gram31_right.bind (run row34500Orientation.signs 8 0x81a686a5a175a7818671857176217140) = box34500_14_gram33_run0 :=
  box34500_14_gram33_run0_eq

def box34500_14_gram33 : Tree 11 := .close 8 0x81a686a5a175a7818671857176217140
private theorem box34500_14_gram33_checked : box34500_14_gram33.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram33_run (by decide +kernel)

def box34500_14_gram31 : Tree 11 := .split 21 0xa195a960a0619640a1656092964065a885a6609260728671857165717621213075939273327073407140 4 7 (-114367572421611) box34500_14_gram32 box34500_14_gram33
private theorem box34500_14_gram31_checked : box34500_14_gram31.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram31_run box34500_14_gram31_left_eq box34500_14_gram31_right_eq box34500_14_gram32_checked box34500_14_gram33_checked

def box34500_14_gram29 : Tree 11 := .split 21 0xa05196745093762193409074768190417194917491545471862175938271213075949274327073407140 0 7 (188337404563329) box34500_14_gram30 box34500_14_gram31
private theorem box34500_14_gram29_checked : box34500_14_gram29.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram29_run box34500_14_gram29_left_eq box34500_14_gram29_right_eq box34500_14_gram30_checked box34500_14_gram31_checked

def box34500_14_gram25 : Tree 11 := .split 3 0x713073407320 4 7 (-126695877778564) box34500_14_gram26 box34500_14_gram29
private theorem box34500_14_gram25_checked : box34500_14_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram25_run box34500_14_gram25_left_eq box34500_14_gram25_right_eq box34500_14_gram26_checked box34500_14_gram29_checked

def box34500_14_gram21 : Tree 11 := .split 0 0x0 0 7 (176009099206376) box34500_14_gram22 box34500_14_gram25
private theorem box34500_14_gram21_checked : box34500_14_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram21_run box34500_14_gram21_left_eq box34500_14_gram21_right_eq box34500_14_gram22_checked box34500_14_gram25_checked

def box34500_14_gram17 : Tree 11 := .split 1 0x7320 4 7 (-151352488492470) box34500_14_gram18 box34500_14_gram21
private theorem box34500_14_gram17_checked : box34500_14_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram17_run box34500_14_gram17_left_eq box34500_14_gram17_right_eq box34500_14_gram18_checked box34500_14_gram21_checked

def box34500_14_gram11 : Tree 11 := .split 0 0x0 0 7 (151352488492470) box34500_14_gram12 box34500_14_gram17
private theorem box34500_14_gram11_checked : box34500_14_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram11_run box34500_14_gram11_left_eq box34500_14_gram11_right_eq box34500_14_gram12_checked box34500_14_gram17_checked

private theorem box34500_14_gram34_run : box34500_14_gram10_right.bind (run row34500Orientation.signs 0 0x0) = box34500_14_gram10_right :=
  run_from_zero row34500Orientation.signs 0 box34500_14_gram10_right

private def box34500_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram10_right 0 0 0 7 (151352488492470) false).map Grid.toRows)
private def box34500_14_gram34_left : Option (Grid 11) := box34500_14_gram34_leftRows.map Grid.ofRows
private theorem box34500_14_gram34_left_eq : splitChild? row34500Orientation.signs box34500_14_gram10_right 0 0 0 7 (151352488492470) false = box34500_14_gram34_left := by decide +kernel

private def box34500_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram10_right 0 0 0 7 (151352488492470) true).map Grid.toRows)
private def box34500_14_gram34_right : Option (Grid 11) := box34500_14_gram34_rightRows.map Grid.ofRows
private theorem box34500_14_gram34_right_eq : splitChild? row34500Orientation.signs box34500_14_gram10_right 0 0 0 7 (151352488492470) true = box34500_14_gram34_right := by decide +kernel

private def box34500_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram34_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_14_gram35_run0 : Option (Grid 11) := box34500_14_gram35_run0Rows.map Grid.ofRows
private theorem box34500_14_gram35_run0_eq : (box34500_14_gram34_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_14_gram35_run0 := by decide +kernel

private theorem box34500_14_gram35_run : box34500_14_gram34_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_14_gram35_run0 :=
  box34500_14_gram35_run0_eq

private def box34500_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram35_run0 0 0 4 7 (-52726045636846) false).map Grid.toRows)
private def box34500_14_gram35_left : Option (Grid 11) := box34500_14_gram35_leftRows.map Grid.ofRows
private theorem box34500_14_gram35_left_eq : splitChild? row34500Orientation.signs box34500_14_gram35_run0 0 0 4 7 (-52726045636846) false = box34500_14_gram35_left := by decide +kernel

private def box34500_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram35_run0 0 0 4 7 (-52726045636846) true).map Grid.toRows)
private def box34500_14_gram35_right : Option (Grid 11) := box34500_14_gram35_rightRows.map Grid.ofRows
private theorem box34500_14_gram35_right_eq : splitChild? row34500Orientation.signs box34500_14_gram35_run0 0 0 4 7 (-52726045636846) true = box34500_14_gram35_right := by decide +kernel

private theorem box34500_14_gram36_run : box34500_14_gram35_left.bind (run row34500Orientation.signs 0 0x0) = box34500_14_gram35_left :=
  run_from_zero row34500Orientation.signs 0 box34500_14_gram35_left

private def box34500_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram35_left 0 0 0 7 (126695877778564) false).map Grid.toRows)
private def box34500_14_gram36_left : Option (Grid 11) := box34500_14_gram36_leftRows.map Grid.ofRows
private theorem box34500_14_gram36_left_eq : splitChild? row34500Orientation.signs box34500_14_gram35_left 0 0 0 7 (126695877778564) false = box34500_14_gram36_left := by decide +kernel

private def box34500_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram35_left 0 0 0 7 (126695877778564) true).map Grid.toRows)
private def box34500_14_gram36_right : Option (Grid 11) := box34500_14_gram36_rightRows.map Grid.ofRows
private theorem box34500_14_gram36_right_eq : splitChild? row34500Orientation.signs box34500_14_gram35_left 0 0 0 7 (126695877778564) true = box34500_14_gram36_right := by decide +kernel

private def box34500_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram36_left.bind (run row34500Orientation.signs 5 0x70949074907292744270))).map Grid.toRows)
private def box34500_14_gram37_run0 : Option (Grid 11) := box34500_14_gram37_run0Rows.map Grid.ofRows
private theorem box34500_14_gram37_run0_eq : (box34500_14_gram36_left.bind (run row34500Orientation.signs 5 0x70949074907292744270)) = box34500_14_gram37_run0 := by decide +kernel

private theorem box34500_14_gram37_run : box34500_14_gram36_left.bind (run row34500Orientation.signs 5 0x70949074907292744270) = box34500_14_gram37_run0 :=
  box34500_14_gram37_run0_eq

def box34500_14_gram37 : Tree 11 := .close 5 0x70949074907292744270
private theorem box34500_14_gram37_checked : box34500_14_gram37.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram37_run (by decide +kernel)

private def box34500_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram36_right.bind (run row34500Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box34500_14_gram38_run0 : Option (Grid 11) := box34500_14_gram38_run0Rows.map Grid.ofRows
private theorem box34500_14_gram38_run0_eq : (box34500_14_gram36_right.bind (run row34500Orientation.signs 5 0x40979074907292744270)) = box34500_14_gram38_run0 := by decide +kernel

private theorem box34500_14_gram38_run : box34500_14_gram36_right.bind (run row34500Orientation.signs 5 0x40979074907292744270) = box34500_14_gram38_run0 :=
  box34500_14_gram38_run0_eq

def box34500_14_gram38 : Tree 11 := .close 5 0x40979074907292744270
private theorem box34500_14_gram38_checked : box34500_14_gram38.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram38_run (by decide +kernel)

def box34500_14_gram36 : Tree 11 := .split 0 0x0 0 7 (126695877778564) box34500_14_gram37 box34500_14_gram38
private theorem box34500_14_gram36_checked : box34500_14_gram36.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram36_run box34500_14_gram36_left_eq box34500_14_gram36_right_eq box34500_14_gram37_checked box34500_14_gram38_checked

private def box34500_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram35_right.bind (run row34500Orientation.signs 8 0x90415430913050938043907298418041927421748471754142707140))).map Grid.toRows)
private def box34500_14_gram39_run0 : Option (Grid 11) := box34500_14_gram39_run0Rows.map Grid.ofRows
private theorem box34500_14_gram39_run0_eq : (box34500_14_gram35_right.bind (run row34500Orientation.signs 8 0x90415430913050938043907298418041927421748471754142707140)) = box34500_14_gram39_run0 := by decide +kernel

private def box34500_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram39_run0.bind (run row34500Orientation.signs 6 0x904154309130509380439072))).map Grid.toRows)
private def box34500_14_gram39_run8 : Option (Grid 11) := box34500_14_gram39_run8Rows.map Grid.ofRows
private theorem box34500_14_gram39_run8_eq : (box34500_14_gram39_run0.bind (run row34500Orientation.signs 6 0x904154309130509380439072)) = box34500_14_gram39_run8 := by decide +kernel

private theorem box34500_14_gram39_run : box34500_14_gram35_right.bind (run row34500Orientation.signs 14 0x90415430913050938043907298418041927421748471754142707140) = box34500_14_gram39_run8 :=
  run_from_eq row34500Orientation.signs 8 6 0x90415430913050938043907298418041927421748471754142707140 box34500_14_gram39_run0_eq (box34500_14_gram39_run8_eq)

private def box34500_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram39_run8 0 0 0 7 (126695877778564) false).map Grid.toRows)
private def box34500_14_gram39_left : Option (Grid 11) := box34500_14_gram39_leftRows.map Grid.ofRows
private theorem box34500_14_gram39_left_eq : splitChild? row34500Orientation.signs box34500_14_gram39_run8 0 0 0 7 (126695877778564) false = box34500_14_gram39_left := by decide +kernel

private def box34500_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram39_run8 0 0 0 7 (126695877778564) true).map Grid.toRows)
private def box34500_14_gram39_right : Option (Grid 11) := box34500_14_gram39_rightRows.map Grid.ofRows
private theorem box34500_14_gram39_right_eq : splitChild? row34500Orientation.signs box34500_14_gram39_run8 0 0 0 7 (126695877778564) true = box34500_14_gram39_right := by decide +kernel

private def box34500_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram39_left.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a7615341504176216321602174902180987082707540934073407140541052103210617480935093907276217490218098709270827093407140809390727490928098708270))).map Grid.toRows)
private def box34500_14_gram40_run0 : Option (Grid 11) := box34500_14_gram40_run0Rows.map Grid.ofRows
private theorem box34500_14_gram40_run0_eq : (box34500_14_gram39_left.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a7615341504176216321602174902180987082707540934073407140541052103210617480935093907276217490218098709270827093407140809390727490928098708270)) = box34500_14_gram40_run0 := by decide +kernel

private def box34500_14_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram40_run0.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a76153415041762163216021749021809870827075409340734071405410521032106174809350939072762174902180987092708270))).map Grid.toRows)
private def box34500_14_gram40_run8 : Option (Grid 11) := box34500_14_gram40_run8Rows.map Grid.ofRows
private theorem box34500_14_gram40_run8_eq : (box34500_14_gram40_run0.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a76153415041762163216021749021809870827075409340734071405410521032106174809350939072762174902180987092708270)) = box34500_14_gram40_run8 := by decide +kernel

private def box34500_14_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram40_run8.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a761534150417621632160217490218098708270754093407340714054105210321061748093))).map Grid.toRows)
private def box34500_14_gram40_run16 : Option (Grid 11) := box34500_14_gram40_run16Rows.map Grid.ofRows
private theorem box34500_14_gram40_run16_eq : (box34500_14_gram40_run8.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a761534150417621632160217490218098708270754093407340714054105210321061748093)) = box34500_14_gram40_run16 := by decide +kernel

private def box34500_14_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram40_run16.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a7615341504176216321602174902180987082707540))).map Grid.toRows)
private def box34500_14_gram40_run24 : Option (Grid 11) := box34500_14_gram40_run24Rows.map Grid.ofRows
private theorem box34500_14_gram40_run24_eq : (box34500_14_gram40_run16.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a7615341504176216321602174902180987082707540)) = box34500_14_gram40_run24 := by decide +kernel

private def box34500_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram40_run24.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a76153415041))).map Grid.toRows)
private def box34500_14_gram40_run32 : Option (Grid 11) := box34500_14_gram40_run32Rows.map Grid.ofRows
private theorem box34500_14_gram40_run32_eq : (box34500_14_gram40_run24.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a76153415041)) = box34500_14_gram40_run32 := by decide +kernel

private def box34500_14_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram40_run32.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a1659674657461746074))).map Grid.toRows)
private def box34500_14_gram40_run40 : Option (Grid 11) := box34500_14_gram40_run40Rows.map Grid.ofRows
private theorem box34500_14_gram40_run40_eq : (box34500_14_gram40_run32.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a1659674657461746074)) = box34500_14_gram40_run40 := by decide +kernel

private def box34500_14_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram40_run40.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a261534150416021218032709640634071405410))).map Grid.toRows)
private def box34500_14_gram40_run48 : Option (Grid 11) := box34500_14_gram40_run48Rows.map Grid.ofRows
private theorem box34500_14_gram40_run48_eq : (box34500_14_gram40_run40.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a261534150416021218032709640634071405410)) = box34500_14_gram40_run48 := by decide +kernel

private def box34500_14_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram40_run48.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a2615341))).map Grid.toRows)
private def box34500_14_gram40_run56 : Option (Grid 11) := box34500_14_gram40_run56Rows.map Grid.ofRows
private theorem box34500_14_gram40_run56_eq : (box34500_14_gram40_run48.bind (run row34500Orientation.signs 8 0x90656094506496a365a365935493a953a382a352a2818271a2615341)) = box34500_14_gram40_run56 := by decide +kernel

private def box34500_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram40_run56.bind (run row34500Orientation.signs 6 0x90656094506496a365a36593))).map Grid.toRows)
private def box34500_14_gram40_run64 : Option (Grid 11) := box34500_14_gram40_run64Rows.map Grid.ofRows
private theorem box34500_14_gram40_run64_eq : (box34500_14_gram40_run56.bind (run row34500Orientation.signs 6 0x90656094506496a365a36593)) = box34500_14_gram40_run64 := by decide +kernel

private theorem box34500_14_gram40_run : box34500_14_gram39_left.bind (run row34500Orientation.signs 70 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a7615341504176216321602174902180987082707540934073407140541052103210617480935093907276217490218098709270827093407140809390727490928098708270) = box34500_14_gram40_run64 :=
  run_from_eq row34500Orientation.signs 8 62 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a7615341504176216321602174902180987082707540934073407140541052103210617480935093907276217490218098709270827093407140809390727490928098708270 box34500_14_gram40_run0_eq (run_from_eq row34500Orientation.signs 8 54 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a76153415041762163216021749021809870827075409340734071405410521032106174809350939072762174902180987092708270 box34500_14_gram40_run8_eq (run_from_eq row34500Orientation.signs 8 46 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a761534150417621632160217490218098708270754093407340714054105210321061748093 box34500_14_gram40_run16_eq (run_from_eq row34500Orientation.signs 8 38 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a7615341504176216321602174902180987082707540 box34500_14_gram40_run24_eq (run_from_eq row34500Orientation.signs 8 30 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a76153415041 box34500_14_gram40_run32_eq (run_from_eq row34500Orientation.signs 8 22 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a1659674657461746074 box34500_14_gram40_run40_eq (run_from_eq row34500Orientation.signs 8 14 0x90656094506496a365a365935493a953a382a352a2818271a261534150416021218032709640634071405410 box34500_14_gram40_run48_eq (run_from_eq row34500Orientation.signs 8 6 0x90656094506496a365a365935493a953a382a352a2818271a2615341 box34500_14_gram40_run56_eq (box34500_14_gram40_run64_eq))))))))

def box34500_14_gram40 : Tree 11 := .close 70 0x90656094506496a365a365935493a953a382a352a2818271a26153415041602121803270964063407140541032105297a387a165967465746174607454935293809350938271a7615341504176216321602174902180987082707540934073407140541052103210617480935093907276217490218098709270827093407140809390727490928098708270
private theorem box34500_14_gram40_checked : box34500_14_gram40.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram40_run (by decide +kernel)

private def box34500_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram39_right.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a2616174762191403210617490728271762121809270934061749072827176212180927092748043847182712180827042707140))).map Grid.toRows)
private def box34500_14_gram41_run0 : Option (Grid 11) := box34500_14_gram41_run0Rows.map Grid.ofRows
private theorem box34500_14_gram41_run0_eq : (box34500_14_gram39_right.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a2616174762191403210617490728271762121809270934061749072827176212180927092748043847182712180827042707140)) = box34500_14_gram41_run0 := by decide +kernel

private def box34500_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram41_run0.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a26161747621914032106174907282717621218092709340617490728271762121809270))).map Grid.toRows)
private def box34500_14_gram41_run8 : Option (Grid 11) := box34500_14_gram41_run8Rows.map Grid.ofRows
private theorem box34500_14_gram41_run8_eq : (box34500_14_gram41_run0.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a26161747621914032106174907282717621218092709340617490728271762121809270)) = box34500_14_gram41_run8 := by decide +kernel

private def box34500_14_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram41_run8.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a261617476219140321061749072827176212180))).map Grid.toRows)
private def box34500_14_gram41_run16 : Option (Grid 11) := box34500_14_gram41_run16Rows.map Grid.ofRows
private theorem box34500_14_gram41_run16_eq : (box34500_14_gram41_run8.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a261617476219140321061749072827176212180)) = box34500_14_gram41_run16 := by decide +kernel

private def box34500_14_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram41_run16.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a2616174))).map Grid.toRows)
private def box34500_14_gram41_run24 : Option (Grid 11) := box34500_14_gram41_run24Rows.map Grid.ofRows
private theorem box34500_14_gram41_run24_eq : (box34500_14_gram41_run16.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a2616174)) = box34500_14_gram41_run24 := by decide +kernel

private def box34500_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram41_run24.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261))).map Grid.toRows)
private def box34500_14_gram41_run32 : Option (Grid 11) := box34500_14_gram41_run32Rows.map Grid.ofRows
private theorem box34500_14_gram41_run32_eq : (box34500_14_gram41_run24.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261)) = box34500_14_gram41_run32 := by decide +kernel

private def box34500_14_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram41_run32.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a951))).map Grid.toRows)
private def box34500_14_gram41_run40 : Option (Grid 11) := box34500_14_gram41_run40Rows.map Grid.ofRows
private theorem box34500_14_gram41_run40_eq : (box34500_14_gram41_run32.bind (run row34500Orientation.signs 8 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a951)) = box34500_14_gram41_run40 := by decide +kernel

private def box34500_14_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram41_run40.bind (run row34500Orientation.signs 6 0x5297a195a182a281a261a951))).map Grid.toRows)
private def box34500_14_gram41_run48 : Option (Grid 11) := box34500_14_gram41_run48Rows.map Grid.ofRows
private theorem box34500_14_gram41_run48_eq : (box34500_14_gram41_run40.bind (run row34500Orientation.signs 6 0x5297a195a182a281a261a951)) = box34500_14_gram41_run48 := by decide +kernel

private theorem box34500_14_gram41_run : box34500_14_gram39_right.bind (run row34500Orientation.signs 54 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a2616174762191403210617490728271762121809270934061749072827176212180927092748043847182712180827042707140) = box34500_14_gram41_run48 :=
  run_from_eq row34500Orientation.signs 8 46 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a2616174762191403210617490728271762121809270934061749072827176212180927092748043847182712180827042707140 box34500_14_gram41_run0_eq (run_from_eq row34500Orientation.signs 8 38 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a26161747621914032106174907282717621218092709340617490728271762121809270 box34500_14_gram41_run8_eq (run_from_eq row34500Orientation.signs 8 30 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a261617476219140321061749072827176212180 box34500_14_gram41_run16_eq (run_from_eq row34500Orientation.signs 8 22 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a2616174 box34500_14_gram41_run24_eq (run_from_eq row34500Orientation.signs 8 14 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261 box34500_14_gram41_run32_eq (run_from_eq row34500Orientation.signs 8 6 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a951 box34500_14_gram41_run40_eq (box34500_14_gram41_run48_eq))))))

private def box34500_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram41_run48 0 0 4 7 (-28069434922940) false).map Grid.toRows)
private def box34500_14_gram41_left : Option (Grid 11) := box34500_14_gram41_leftRows.map Grid.ofRows
private theorem box34500_14_gram41_left_eq : splitChild? row34500Orientation.signs box34500_14_gram41_run48 0 0 4 7 (-28069434922940) false = box34500_14_gram41_left := by decide +kernel

private def box34500_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram41_run48 0 0 4 7 (-28069434922940) true).map Grid.toRows)
private def box34500_14_gram41_right : Option (Grid 11) := box34500_14_gram41_rightRows.map Grid.ofRows
private theorem box34500_14_gram41_right_eq : splitChild? row34500Orientation.signs box34500_14_gram41_run48 0 0 4 7 (-28069434922940) true = box34500_14_gram41_right := by decide +kernel

private def box34500_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram41_left.bind (run row34500Orientation.signs 8 0x814381a2a152a28184718271a261526121807194617452938143804365a184718271327073407140))).map Grid.toRows)
private def box34500_14_gram42_run0 : Option (Grid 11) := box34500_14_gram42_run0Rows.map Grid.ofRows
private theorem box34500_14_gram42_run0_eq : (box34500_14_gram41_left.bind (run row34500Orientation.signs 8 0x814381a2a152a28184718271a261526121807194617452938143804365a184718271327073407140)) = box34500_14_gram42_run0 := by decide +kernel

private def box34500_14_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram42_run0.bind (run row34500Orientation.signs 8 0x814381a2a152a28184718271a26152612180719461745293))).map Grid.toRows)
private def box34500_14_gram42_run8 : Option (Grid 11) := box34500_14_gram42_run8Rows.map Grid.ofRows
private theorem box34500_14_gram42_run8_eq : (box34500_14_gram42_run0.bind (run row34500Orientation.signs 8 0x814381a2a152a28184718271a26152612180719461745293)) = box34500_14_gram42_run8 := by decide +kernel

private def box34500_14_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram42_run8.bind (run row34500Orientation.signs 4 0x814381a2a152a281))).map Grid.toRows)
private def box34500_14_gram42_run16 : Option (Grid 11) := box34500_14_gram42_run16Rows.map Grid.ofRows
private theorem box34500_14_gram42_run16_eq : (box34500_14_gram42_run8.bind (run row34500Orientation.signs 4 0x814381a2a152a281)) = box34500_14_gram42_run16 := by decide +kernel

private theorem box34500_14_gram42_run : box34500_14_gram41_left.bind (run row34500Orientation.signs 20 0x814381a2a152a28184718271a261526121807194617452938143804365a184718271327073407140) = box34500_14_gram42_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x814381a2a152a28184718271a261526121807194617452938143804365a184718271327073407140 box34500_14_gram42_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x814381a2a152a28184718271a26152612180719461745293 box34500_14_gram42_run8_eq (box34500_14_gram42_run16_eq))

def box34500_14_gram42 : Tree 11 := .close 20 0x814381a2a152a28184718271a261526121807194617452938143804365a184718271327073407140
private theorem box34500_14_gram42_checked : box34500_14_gram42.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram42_run (by decide +kernel)

private def box34500_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram41_right.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218081a6a1956174529381438043a18265a1a281867184718271a261a95176217140))).map Grid.toRows)
private def box34500_14_gram43_run0 : Option (Grid 11) := box34500_14_gram43_run0Rows.map Grid.ofRows
private theorem box34500_14_gram43_run0_eq : (box34500_14_gram41_right.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218081a6a1956174529381438043a18265a1a281867184718271a261a95176217140)) = box34500_14_gram43_run0 := by decide +kernel

private def box34500_14_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram43_run0.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218081a6a1956174529381438043a18265a1))).map Grid.toRows)
private def box34500_14_gram43_run8 : Option (Grid 11) := box34500_14_gram43_run8Rows.map Grid.ofRows
private theorem box34500_14_gram43_run8_eq : (box34500_14_gram43_run0.bind (run row34500Orientation.signs 8 0xa162a152a2818271a2615261218081a6a1956174529381438043a18265a1)) = box34500_14_gram43_run8 := by decide +kernel

private def box34500_14_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram43_run8.bind (run row34500Orientation.signs 7 0xa162a152a2818271a26152612180))).map Grid.toRows)
private def box34500_14_gram43_run16 : Option (Grid 11) := box34500_14_gram43_run16Rows.map Grid.ofRows
private theorem box34500_14_gram43_run16_eq : (box34500_14_gram43_run8.bind (run row34500Orientation.signs 7 0xa162a152a2818271a26152612180)) = box34500_14_gram43_run16 := by decide +kernel

private theorem box34500_14_gram43_run : box34500_14_gram41_right.bind (run row34500Orientation.signs 23 0xa162a152a2818271a2615261218081a6a1956174529381438043a18265a1a281867184718271a261a95176217140) = box34500_14_gram43_run16 :=
  run_from_eq row34500Orientation.signs 8 15 0xa162a152a2818271a2615261218081a6a1956174529381438043a18265a1a281867184718271a261a95176217140 box34500_14_gram43_run0_eq (run_from_eq row34500Orientation.signs 8 7 0xa162a152a2818271a2615261218081a6a1956174529381438043a18265a1 box34500_14_gram43_run8_eq (box34500_14_gram43_run16_eq))

def box34500_14_gram43 : Tree 11 := .close 23 0xa162a152a2818271a2615261218081a6a1956174529381438043a18265a1a281867184718271a261a95176217140
private theorem box34500_14_gram43_checked : box34500_14_gram43.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram43_run (by decide +kernel)

def box34500_14_gram41 : Tree 11 := .split 54 0x5297a195a182a281a261a951a1956174a951a195a182a281a261a9517621a1956174a9517621a182a281a261a1956174a9517621a182a281a2616174762191403210617490728271762121809270934061749072827176212180927092748043847182712180827042707140 4 7 (-28069434922940) box34500_14_gram42 box34500_14_gram43
private theorem box34500_14_gram41_checked : box34500_14_gram41.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram41_run box34500_14_gram41_left_eq box34500_14_gram41_right_eq box34500_14_gram42_checked box34500_14_gram43_checked

def box34500_14_gram39 : Tree 11 := .split 14 0x90415430913050938043907298418041927421748471754142707140 0 7 (126695877778564) box34500_14_gram40 box34500_14_gram41
private theorem box34500_14_gram39_checked : box34500_14_gram39.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram39_run box34500_14_gram39_left_eq box34500_14_gram39_right_eq box34500_14_gram40_checked box34500_14_gram41_checked

def box34500_14_gram35 : Tree 11 := .split 1 0x7130 4 7 (-52726045636846) box34500_14_gram36 box34500_14_gram39
private theorem box34500_14_gram35_checked : box34500_14_gram35.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram35_run box34500_14_gram35_left_eq box34500_14_gram35_right_eq box34500_14_gram36_checked box34500_14_gram39_checked

private theorem box34500_14_gram44_run : box34500_14_gram34_right.bind (run row34500Orientation.signs 0 0x0) = box34500_14_gram34_right :=
  run_from_zero row34500Orientation.signs 0 box34500_14_gram34_right

private def box34500_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram34_right 0 0 4 7 (-52726045636846) false).map Grid.toRows)
private def box34500_14_gram44_left : Option (Grid 11) := box34500_14_gram44_leftRows.map Grid.ofRows
private theorem box34500_14_gram44_left_eq : splitChild? row34500Orientation.signs box34500_14_gram34_right 0 0 4 7 (-52726045636846) false = box34500_14_gram44_left := by decide +kernel

private def box34500_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram34_right 0 0 4 7 (-52726045636846) true).map Grid.toRows)
private def box34500_14_gram44_right : Option (Grid 11) := box34500_14_gram44_rightRows.map Grid.ofRows
private theorem box34500_14_gram44_right_eq : splitChild? row34500Orientation.signs box34500_14_gram34_right 0 0 4 7 (-52726045636846) true = box34500_14_gram44_right := by decide +kernel

private theorem box34500_14_gram45_run : box34500_14_gram44_left.bind (run row34500Orientation.signs 0 0x0) = box34500_14_gram44_left :=
  run_from_zero row34500Orientation.signs 0 box34500_14_gram44_left

private def box34500_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram44_left 0 0 0 7 (176009099206376) false).map Grid.toRows)
private def box34500_14_gram45_left : Option (Grid 11) := box34500_14_gram45_leftRows.map Grid.ofRows
private theorem box34500_14_gram45_left_eq : splitChild? row34500Orientation.signs box34500_14_gram44_left 0 0 0 7 (176009099206376) false = box34500_14_gram45_left := by decide +kernel

private def box34500_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram44_left 0 0 0 7 (176009099206376) true).map Grid.toRows)
private def box34500_14_gram45_right : Option (Grid 11) := box34500_14_gram45_rightRows.map Grid.ofRows
private theorem box34500_14_gram45_right_eq : splitChild? row34500Orientation.signs box34500_14_gram44_left 0 0 0 7 (176009099206376) true = box34500_14_gram45_right := by decide +kernel

private def box34500_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram45_left.bind (run row34500Orientation.signs 1 0x7130))).map Grid.toRows)
private def box34500_14_gram46_run0 : Option (Grid 11) := box34500_14_gram46_run0Rows.map Grid.ofRows
private theorem box34500_14_gram46_run0_eq : (box34500_14_gram45_left.bind (run row34500Orientation.signs 1 0x7130)) = box34500_14_gram46_run0 := by decide +kernel

private theorem box34500_14_gram46_run : box34500_14_gram45_left.bind (run row34500Orientation.signs 1 0x7130) = box34500_14_gram46_run0 :=
  box34500_14_gram46_run0_eq

private def box34500_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram46_run0 0 0 4 7 (-77382656350752) false).map Grid.toRows)
private def box34500_14_gram46_left : Option (Grid 11) := box34500_14_gram46_leftRows.map Grid.ofRows
private theorem box34500_14_gram46_left_eq : splitChild? row34500Orientation.signs box34500_14_gram46_run0 0 0 4 7 (-77382656350752) false = box34500_14_gram46_left := by decide +kernel

private def box34500_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram46_run0 0 0 4 7 (-77382656350752) true).map Grid.toRows)
private def box34500_14_gram46_right : Option (Grid 11) := box34500_14_gram46_rightRows.map Grid.ofRows
private theorem box34500_14_gram46_right_eq : splitChild? row34500Orientation.signs box34500_14_gram46_run0 0 0 4 7 (-77382656350752) true = box34500_14_gram46_right := by decide +kernel

private def box34500_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram46_left.bind (run row34500Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box34500_14_gram47_run0 : Option (Grid 11) := box34500_14_gram47_run0Rows.map Grid.ofRows
private theorem box34500_14_gram47_run0_eq : (box34500_14_gram46_left.bind (run row34500Orientation.signs 5 0x40979074907292744270)) = box34500_14_gram47_run0 := by decide +kernel

private theorem box34500_14_gram47_run : box34500_14_gram46_left.bind (run row34500Orientation.signs 5 0x40979074907292744270) = box34500_14_gram47_run0 :=
  box34500_14_gram47_run0_eq

def box34500_14_gram47 : Tree 11 := .close 5 0x40979074907292744270
private theorem box34500_14_gram47_checked : box34500_14_gram47.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram47_run (by decide +kernel)

private def box34500_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram46_right.bind (run row34500Orientation.signs 8 0x61a56574a182a2818271a26176212180a1657594617454938143804365915491847176212180964093409140719490749072607282719176967492746174217480437642847142707140))).map Grid.toRows)
private def box34500_14_gram48_run0 : Option (Grid 11) := box34500_14_gram48_run0Rows.map Grid.ofRows
private theorem box34500_14_gram48_run0_eq : (box34500_14_gram46_right.bind (run row34500Orientation.signs 8 0x61a56574a182a2818271a26176212180a1657594617454938143804365915491847176212180964093409140719490749072607282719176967492746174217480437642847142707140)) = box34500_14_gram48_run0 := by decide +kernel

private def box34500_14_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram48_run0.bind (run row34500Orientation.signs 8 0x61a56574a182a2818271a26176212180a16575946174549381438043659154918471762121809640934091407194907490726072827191769674))).map Grid.toRows)
private def box34500_14_gram48_run8 : Option (Grid 11) := box34500_14_gram48_run8Rows.map Grid.ofRows
private theorem box34500_14_gram48_run8_eq : (box34500_14_gram48_run0.bind (run row34500Orientation.signs 8 0x61a56574a182a2818271a26176212180a16575946174549381438043659154918471762121809640934091407194907490726072827191769674)) = box34500_14_gram48_run8 := by decide +kernel

private def box34500_14_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram48_run8.bind (run row34500Orientation.signs 8 0x61a56574a182a2818271a26176212180a165759461745493814380436591549184717621218096409340))).map Grid.toRows)
private def box34500_14_gram48_run16 : Option (Grid 11) := box34500_14_gram48_run16Rows.map Grid.ofRows
private theorem box34500_14_gram48_run16_eq : (box34500_14_gram48_run8.bind (run row34500Orientation.signs 8 0x61a56574a182a2818271a26176212180a165759461745493814380436591549184717621218096409340)) = box34500_14_gram48_run16 := by decide +kernel

private def box34500_14_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram48_run16.bind (run row34500Orientation.signs 8 0x61a56574a182a2818271a26176212180a1657594617454938143))).map Grid.toRows)
private def box34500_14_gram48_run24 : Option (Grid 11) := box34500_14_gram48_run24Rows.map Grid.ofRows
private theorem box34500_14_gram48_run24_eq : (box34500_14_gram48_run16.bind (run row34500Orientation.signs 8 0x61a56574a182a2818271a26176212180a1657594617454938143)) = box34500_14_gram48_run24 := by decide +kernel

private def box34500_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram48_run24.bind (run row34500Orientation.signs 5 0x61a56574a182a2818271))).map Grid.toRows)
private def box34500_14_gram48_run32 : Option (Grid 11) := box34500_14_gram48_run32Rows.map Grid.ofRows
private theorem box34500_14_gram48_run32_eq : (box34500_14_gram48_run24.bind (run row34500Orientation.signs 5 0x61a56574a182a2818271)) = box34500_14_gram48_run32 := by decide +kernel

private theorem box34500_14_gram48_run : box34500_14_gram46_right.bind (run row34500Orientation.signs 37 0x61a56574a182a2818271a26176212180a1657594617454938143804365915491847176212180964093409140719490749072607282719176967492746174217480437642847142707140) = box34500_14_gram48_run32 :=
  run_from_eq row34500Orientation.signs 8 29 0x61a56574a182a2818271a26176212180a1657594617454938143804365915491847176212180964093409140719490749072607282719176967492746174217480437642847142707140 box34500_14_gram48_run0_eq (run_from_eq row34500Orientation.signs 8 21 0x61a56574a182a2818271a26176212180a16575946174549381438043659154918471762121809640934091407194907490726072827191769674 box34500_14_gram48_run8_eq (run_from_eq row34500Orientation.signs 8 13 0x61a56574a182a2818271a26176212180a165759461745493814380436591549184717621218096409340 box34500_14_gram48_run16_eq (run_from_eq row34500Orientation.signs 8 5 0x61a56574a182a2818271a26176212180a1657594617454938143 box34500_14_gram48_run24_eq (box34500_14_gram48_run32_eq))))

def box34500_14_gram48 : Tree 11 := .close 37 0x61a56574a182a2818271a26176212180a1657594617454938143804365915491847176212180964093409140719490749072607282719176967492746174217480437642847142707140
private theorem box34500_14_gram48_checked : box34500_14_gram48.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram48_run (by decide +kernel)

def box34500_14_gram46 : Tree 11 := .split 1 0x7130 4 7 (-77382656350752) box34500_14_gram47 box34500_14_gram48
private theorem box34500_14_gram46_checked : box34500_14_gram46.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram46_run box34500_14_gram46_left_eq box34500_14_gram46_right_eq box34500_14_gram47_checked box34500_14_gram48_checked

private def box34500_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram45_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320))).map Grid.toRows)
private def box34500_14_gram49_run0 : Option (Grid 11) := box34500_14_gram49_run0Rows.map Grid.ofRows
private theorem box34500_14_gram49_run0_eq : (box34500_14_gram45_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320)) = box34500_14_gram49_run0 := by decide +kernel

private theorem box34500_14_gram49_run : box34500_14_gram45_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320) = box34500_14_gram49_run0 :=
  box34500_14_gram49_run0_eq

private def box34500_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram49_run0 0 0 4 7 (-77382656350752) false).map Grid.toRows)
private def box34500_14_gram49_left : Option (Grid 11) := box34500_14_gram49_leftRows.map Grid.ofRows
private theorem box34500_14_gram49_left_eq : splitChild? row34500Orientation.signs box34500_14_gram49_run0 0 0 4 7 (-77382656350752) false = box34500_14_gram49_left := by decide +kernel

private def box34500_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram49_run0 0 0 4 7 (-77382656350752) true).map Grid.toRows)
private def box34500_14_gram49_right : Option (Grid 11) := box34500_14_gram49_rightRows.map Grid.ofRows
private theorem box34500_14_gram49_right_eq : splitChild? row34500Orientation.signs box34500_14_gram49_run0 0 0 4 7 (-77382656350752) true = box34500_14_gram49_right := by decide +kernel

private def box34500_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram49_left.bind (run row34500Orientation.signs 8 0x759454105041549350935491934090749031719491749176967476217140))).map Grid.toRows)
private def box34500_14_gram50_run0 : Option (Grid 11) := box34500_14_gram50_run0Rows.map Grid.ofRows
private theorem box34500_14_gram50_run0_eq : (box34500_14_gram49_left.bind (run row34500Orientation.signs 8 0x759454105041549350935491934090749031719491749176967476217140)) = box34500_14_gram50_run0 := by decide +kernel

private def box34500_14_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram50_run0.bind (run row34500Orientation.signs 7 0x7594541050415493509354919340))).map Grid.toRows)
private def box34500_14_gram50_run8 : Option (Grid 11) := box34500_14_gram50_run8Rows.map Grid.ofRows
private theorem box34500_14_gram50_run8_eq : (box34500_14_gram50_run0.bind (run row34500Orientation.signs 7 0x7594541050415493509354919340)) = box34500_14_gram50_run8 := by decide +kernel

private theorem box34500_14_gram50_run : box34500_14_gram49_left.bind (run row34500Orientation.signs 15 0x759454105041549350935491934090749031719491749176967476217140) = box34500_14_gram50_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x759454105041549350935491934090749031719491749176967476217140 box34500_14_gram50_run0_eq (box34500_14_gram50_run8_eq)

private def box34500_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram50_run8 0 0 0 7 (188337404563329) false).map Grid.toRows)
private def box34500_14_gram50_left : Option (Grid 11) := box34500_14_gram50_leftRows.map Grid.ofRows
private theorem box34500_14_gram50_left_eq : splitChild? row34500Orientation.signs box34500_14_gram50_run8 0 0 0 7 (188337404563329) false = box34500_14_gram50_left := by decide +kernel

private def box34500_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram50_run8 0 0 0 7 (188337404563329) true).map Grid.toRows)
private def box34500_14_gram50_right : Option (Grid 11) := box34500_14_gram50_rightRows.map Grid.ofRows
private theorem box34500_14_gram50_right_eq : splitChild? row34500Orientation.signs box34500_14_gram50_run8 0 0 0 7 (188337404563329) true = box34500_14_gram50_right := by decide +kernel

private def box34500_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram50_left.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a66574759354935093549186718571657182715341762154909340914021409074759342703270754073407140))).map Grid.toRows)
private def box34500_14_gram51_run0 : Option (Grid 11) := box34500_14_gram51_run0Rows.map Grid.ofRows
private theorem box34500_14_gram51_run0_eq : (box34500_14_gram50_left.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a66574759354935093549186718571657182715341762154909340914021409074759342703270754073407140)) = box34500_14_gram51_run0 := by decide +kernel

private def box34500_14_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram51_run0.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a665747593549350935491867185716571827153417621549093409140))).map Grid.toRows)
private def box34500_14_gram51_run8 : Option (Grid 11) := box34500_14_gram51_run8Rows.map Grid.ofRows
private theorem box34500_14_gram51_run8_eq : (box34500_14_gram51_run0.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a665747593549350935491867185716571827153417621549093409140)) = box34500_14_gram51_run8 := by decide +kernel

private def box34500_14_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram51_run8.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a6657475935493509354918671))).map Grid.toRows)
private def box34500_14_gram51_run16 : Option (Grid 11) := box34500_14_gram51_run16Rows.map Grid.ofRows
private theorem box34500_14_gram51_run16_eq : (box34500_14_gram51_run8.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a6657475935493509354918671)) = box34500_14_gram51_run16 := by decide +kernel

private def box34500_14_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram51_run16.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a686a56574549385715341504175405410))).map Grid.toRows)
private def box34500_14_gram51_run24 : Option (Grid 11) := box34500_14_gram51_run24Rows.map Grid.ofRows
private theorem box34500_14_gram51_run24_eq : (box34500_14_gram51_run16.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a686a56574549385715341504175405410)) = box34500_14_gram51_run24 := by decide +kernel

private def box34500_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram51_run24.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a6))).map Grid.toRows)
private def box34500_14_gram51_run32 : Option (Grid 11) := box34500_14_gram51_run32Rows.map Grid.ofRows
private theorem box34500_14_gram51_run32_eq : (box34500_14_gram51_run24.bind (run row34500Orientation.signs 8 0x86a565747583853276815261534165a885a686a585717540541065a885a6)) = box34500_14_gram51_run32 := by decide +kernel

private def box34500_14_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram51_run32.bind (run row34500Orientation.signs 7 0x86a5657475838532768152615341))).map Grid.toRows)
private def box34500_14_gram51_run40 : Option (Grid 11) := box34500_14_gram51_run40Rows.map Grid.ofRows
private theorem box34500_14_gram51_run40_eq : (box34500_14_gram51_run32.bind (run row34500Orientation.signs 7 0x86a5657475838532768152615341)) = box34500_14_gram51_run40 := by decide +kernel

private theorem box34500_14_gram51_run : box34500_14_gram50_left.bind (run row34500Orientation.signs 47 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a66574759354935093549186718571657182715341762154909340914021409074759342703270754073407140) = box34500_14_gram51_run40 :=
  run_from_eq row34500Orientation.signs 8 39 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a66574759354935093549186718571657182715341762154909340914021409074759342703270754073407140 box34500_14_gram51_run0_eq (run_from_eq row34500Orientation.signs 8 31 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a665747593549350935491867185716571827153417621549093409140 box34500_14_gram51_run8_eq (run_from_eq row34500Orientation.signs 8 23 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a6657475935493509354918671 box34500_14_gram51_run16_eq (run_from_eq row34500Orientation.signs 8 15 0x86a565747583853276815261534165a885a686a585717540541065a885a686a56574549385715341504175405410 box34500_14_gram51_run24_eq (run_from_eq row34500Orientation.signs 8 7 0x86a565747583853276815261534165a885a686a585717540541065a885a6 box34500_14_gram51_run32_eq (box34500_14_gram51_run40_eq)))))

def box34500_14_gram51 : Tree 11 := .close 47 0x86a565747583853276815261534165a885a686a585717540541065a885a686a5657454938571534150417540541065a885a66574759354935093549186718571657182715341762154909340914021409074759342703270754073407140
private theorem box34500_14_gram51_checked : box34500_14_gram51.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram51_run (by decide +kernel)

private def box34500_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram50_right.bind (run row34500Orientation.signs 4 0x2130759332707340))).map Grid.toRows)
private def box34500_14_gram52_run0 : Option (Grid 11) := box34500_14_gram52_run0Rows.map Grid.ofRows
private theorem box34500_14_gram52_run0_eq : (box34500_14_gram50_right.bind (run row34500Orientation.signs 4 0x2130759332707340)) = box34500_14_gram52_run0 := by decide +kernel

private theorem box34500_14_gram52_run : box34500_14_gram50_right.bind (run row34500Orientation.signs 4 0x2130759332707340) = box34500_14_gram52_run0 :=
  box34500_14_gram52_run0_eq

private def box34500_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram52_run0 0 0 4 7 (-89710961707705) false).map Grid.toRows)
private def box34500_14_gram52_left : Option (Grid 11) := box34500_14_gram52_leftRows.map Grid.ofRows
private theorem box34500_14_gram52_left_eq : splitChild? row34500Orientation.signs box34500_14_gram52_run0 0 0 4 7 (-89710961707705) false = box34500_14_gram52_left := by decide +kernel

private def box34500_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram52_run0 0 0 4 7 (-89710961707705) true).map Grid.toRows)
private def box34500_14_gram52_right : Option (Grid 11) := box34500_14_gram52_rightRows.map Grid.ofRows
private theorem box34500_14_gram52_right_eq : splitChild? row34500Orientation.signs box34500_14_gram52_run0 0 0 4 7 (-89710961707705) true = box34500_14_gram52_right := by decide +kernel

private def box34500_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram52_left.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857353415041541065a885a6657475935493509386718571547176219340213065a885a6657490747593857386717621327073407140))).map Grid.toRows)
private def box34500_14_gram53_run0 : Option (Grid 11) := box34500_14_gram53_run0Rows.map Grid.ofRows
private theorem box34500_14_gram53_run0_eq : (box34500_14_gram52_left.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857353415041541065a885a6657475935493509386718571547176219340213065a885a6657490747593857386717621327073407140)) = box34500_14_gram53_run0 := by decide +kernel

private def box34500_14_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram53_run0.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857353415041541065a885a6657475935493509386718571547176219340213065a885a66574))).map Grid.toRows)
private def box34500_14_gram53_run8 : Option (Grid 11) := box34500_14_gram53_run8Rows.map Grid.ofRows
private theorem box34500_14_gram53_run8_eq : (box34500_14_gram53_run0.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857353415041541065a885a6657475935493509386718571547176219340213065a885a66574)) = box34500_14_gram53_run8 := by decide +kernel

private def box34500_14_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram53_run8.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857353415041541065a885a665747593549350938671))).map Grid.toRows)
private def box34500_14_gram53_run16 : Option (Grid 11) := box34500_14_gram53_run16Rows.map Grid.ofRows
private theorem box34500_14_gram53_run16_eq : (box34500_14_gram53_run8.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857353415041541065a885a665747593549350938671)) = box34500_14_gram53_run16 := by decide +kernel

private def box34500_14_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram53_run16.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857353415041))).map Grid.toRows)
private def box34500_14_gram53_run24 : Option (Grid 11) := box34500_14_gram53_run24Rows.map Grid.ofRows
private theorem box34500_14_gram53_run24_eq : (box34500_14_gram53_run16.bind (run row34500Orientation.signs 8 0x5031538785a686a565747593857353415041)) = box34500_14_gram53_run24 := by decide +kernel

private def box34500_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram53_run24.bind (run row34500Orientation.signs 1 0x5031))).map Grid.toRows)
private def box34500_14_gram53_run32 : Option (Grid 11) := box34500_14_gram53_run32Rows.map Grid.ofRows
private theorem box34500_14_gram53_run32_eq : (box34500_14_gram53_run24.bind (run row34500Orientation.signs 1 0x5031)) = box34500_14_gram53_run32 := by decide +kernel

private theorem box34500_14_gram53_run : box34500_14_gram52_left.bind (run row34500Orientation.signs 33 0x5031538785a686a565747593857353415041541065a885a6657475935493509386718571547176219340213065a885a6657490747593857386717621327073407140) = box34500_14_gram53_run32 :=
  run_from_eq row34500Orientation.signs 8 25 0x5031538785a686a565747593857353415041541065a885a6657475935493509386718571547176219340213065a885a6657490747593857386717621327073407140 box34500_14_gram53_run0_eq (run_from_eq row34500Orientation.signs 8 17 0x5031538785a686a565747593857353415041541065a885a6657475935493509386718571547176219340213065a885a66574 box34500_14_gram53_run8_eq (run_from_eq row34500Orientation.signs 8 9 0x5031538785a686a565747593857353415041541065a885a665747593549350938671 box34500_14_gram53_run16_eq (run_from_eq row34500Orientation.signs 8 1 0x5031538785a686a565747593857353415041 box34500_14_gram53_run24_eq (box34500_14_gram53_run32_eq))))

def box34500_14_gram53 : Tree 11 := .close 33 0x5031538785a686a565747593857353415041541065a885a6657475935493509386718571547176219340213065a885a6657490747593857386717621327073407140
private theorem box34500_14_gram53_checked : box34500_14_gram53.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram53_run (by decide +kernel)

private def box34500_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram52_right.bind (run row34500Orientation.signs 8 0x658185717561865165a885a686a56574759354938543813254918671847182715341762193409140214065a885a665746174907485438143867165718471547176214270754073407140))).map Grid.toRows)
private def box34500_14_gram54_run0 : Option (Grid 11) := box34500_14_gram54_run0Rows.map Grid.ofRows
private theorem box34500_14_gram54_run0_eq : (box34500_14_gram52_right.bind (run row34500Orientation.signs 8 0x658185717561865165a885a686a56574759354938543813254918671847182715341762193409140214065a885a665746174907485438143867165718471547176214270754073407140)) = box34500_14_gram54_run0 := by decide +kernel

private def box34500_14_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram54_run0.bind (run row34500Orientation.signs 8 0x658185717561865165a885a686a56574759354938543813254918671847182715341762193409140214065a885a6657461749074854381438671))).map Grid.toRows)
private def box34500_14_gram54_run8 : Option (Grid 11) := box34500_14_gram54_run8Rows.map Grid.ofRows
private theorem box34500_14_gram54_run8_eq : (box34500_14_gram54_run0.bind (run row34500Orientation.signs 8 0x658185717561865165a885a686a56574759354938543813254918671847182715341762193409140214065a885a6657461749074854381438671)) = box34500_14_gram54_run8 := by decide +kernel

private def box34500_14_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram54_run8.bind (run row34500Orientation.signs 8 0x658185717561865165a885a686a565747593549385438132549186718471827153417621934091402140))).map Grid.toRows)
private def box34500_14_gram54_run16 : Option (Grid 11) := box34500_14_gram54_run16Rows.map Grid.ofRows
private theorem box34500_14_gram54_run16_eq : (box34500_14_gram54_run8.bind (run row34500Orientation.signs 8 0x658185717561865165a885a686a565747593549385438132549186718471827153417621934091402140)) = box34500_14_gram54_run16 := by decide +kernel

private def box34500_14_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram54_run16.bind (run row34500Orientation.signs 8 0x658185717561865165a885a686a5657475935493854381325491))).map Grid.toRows)
private def box34500_14_gram54_run24 : Option (Grid 11) := box34500_14_gram54_run24Rows.map Grid.ofRows
private theorem box34500_14_gram54_run24_eq : (box34500_14_gram54_run16.bind (run row34500Orientation.signs 8 0x658185717561865165a885a686a5657475935493854381325491)) = box34500_14_gram54_run24 := by decide +kernel

private def box34500_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram54_run24.bind (run row34500Orientation.signs 5 0x658185717561865165a8))).map Grid.toRows)
private def box34500_14_gram54_run32 : Option (Grid 11) := box34500_14_gram54_run32Rows.map Grid.ofRows
private theorem box34500_14_gram54_run32_eq : (box34500_14_gram54_run24.bind (run row34500Orientation.signs 5 0x658185717561865165a8)) = box34500_14_gram54_run32 := by decide +kernel

private theorem box34500_14_gram54_run : box34500_14_gram52_right.bind (run row34500Orientation.signs 37 0x658185717561865165a885a686a56574759354938543813254918671847182715341762193409140214065a885a665746174907485438143867165718471547176214270754073407140) = box34500_14_gram54_run32 :=
  run_from_eq row34500Orientation.signs 8 29 0x658185717561865165a885a686a56574759354938543813254918671847182715341762193409140214065a885a665746174907485438143867165718471547176214270754073407140 box34500_14_gram54_run0_eq (run_from_eq row34500Orientation.signs 8 21 0x658185717561865165a885a686a56574759354938543813254918671847182715341762193409140214065a885a6657461749074854381438671 box34500_14_gram54_run8_eq (run_from_eq row34500Orientation.signs 8 13 0x658185717561865165a885a686a565747593549385438132549186718471827153417621934091402140 box34500_14_gram54_run16_eq (run_from_eq row34500Orientation.signs 8 5 0x658185717561865165a885a686a5657475935493854381325491 box34500_14_gram54_run24_eq (box34500_14_gram54_run32_eq))))

def box34500_14_gram54 : Tree 11 := .close 37 0x658185717561865165a885a686a56574759354938543813254918671847182715341762193409140214065a885a665746174907485438143867165718471547176214270754073407140
private theorem box34500_14_gram54_checked : box34500_14_gram54.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram54_run (by decide +kernel)

def box34500_14_gram52 : Tree 11 := .split 4 0x2130759332707340 4 7 (-89710961707705) box34500_14_gram53 box34500_14_gram54
private theorem box34500_14_gram52_checked : box34500_14_gram52.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram52_run box34500_14_gram52_left_eq box34500_14_gram52_right_eq box34500_14_gram53_checked box34500_14_gram54_checked

def box34500_14_gram50 : Tree 11 := .split 15 0x759454105041549350935491934090749031719491749176967476217140 0 7 (188337404563329) box34500_14_gram51 box34500_14_gram52
private theorem box34500_14_gram50_checked : box34500_14_gram50.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram50_run box34500_14_gram50_left_eq box34500_14_gram50_right_eq box34500_14_gram51_checked box34500_14_gram52_checked

private def box34500_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram49_right.bind (run row34500Orientation.signs 8 0x75945410504152105493509354919041934091309074907292744270))).map Grid.toRows)
private def box34500_14_gram55_run0 : Option (Grid 11) := box34500_14_gram55_run0Rows.map Grid.ofRows
private theorem box34500_14_gram55_run0_eq : (box34500_14_gram49_right.bind (run row34500Orientation.signs 8 0x75945410504152105493509354919041934091309074907292744270)) = box34500_14_gram55_run0 := by decide +kernel

private def box34500_14_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram55_run0.bind (run row34500Orientation.signs 6 0x759454105041521054935093))).map Grid.toRows)
private def box34500_14_gram55_run8 : Option (Grid 11) := box34500_14_gram55_run8Rows.map Grid.ofRows
private theorem box34500_14_gram55_run8_eq : (box34500_14_gram55_run0.bind (run row34500Orientation.signs 6 0x759454105041521054935093)) = box34500_14_gram55_run8 := by decide +kernel

private theorem box34500_14_gram55_run : box34500_14_gram49_right.bind (run row34500Orientation.signs 14 0x75945410504152105493509354919041934091309074907292744270) = box34500_14_gram55_run8 :=
  run_from_eq row34500Orientation.signs 8 6 0x75945410504152105493509354919041934091309074907292744270 box34500_14_gram55_run0_eq (box34500_14_gram55_run8_eq)

private def box34500_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram55_run8 0 0 0 7 (188337404563329) false).map Grid.toRows)
private def box34500_14_gram55_left : Option (Grid 11) := box34500_14_gram55_leftRows.map Grid.ofRows
private theorem box34500_14_gram55_left_eq : splitChild? row34500Orientation.signs box34500_14_gram55_run8 0 0 0 7 (188337404563329) false = box34500_14_gram55_left := by decide +kernel

private def box34500_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram55_run8 0 0 0 7 (188337404563329) true).map Grid.toRows)
private def box34500_14_gram55_right : Option (Grid 11) := box34500_14_gram55_rightRows.map Grid.ofRows
private theorem box34500_14_gram55_right_eq : splitChild? row34500Orientation.signs box34500_14_gram55_run8 0 0 0 7 (188337404563329) true = box34500_14_gram55_right := by decide +kernel

private def box34500_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram55_left.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a1659674657461745493509385438043807281325491867184718271762121809340914061749074814380437642657184718271807142703270754073407140))).map Grid.toRows)
private def box34500_14_gram56_run0 : Option (Grid 11) := box34500_14_gram56_run0Rows.map Grid.ofRows
private theorem box34500_14_gram56_run0_eq : (box34500_14_gram55_left.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a1659674657461745493509385438043807281325491867184718271762121809340914061749074814380437642657184718271807142703270754073407140)) = box34500_14_gram56_run0 := by decide +kernel

private def box34500_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram56_run0.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a16596746574617454935093854380438072813254918671847182717621218093409140617490748143804376426571))).map Grid.toRows)
private def box34500_14_gram56_run8 : Option (Grid 11) := box34500_14_gram56_run8Rows.map Grid.ofRows
private theorem box34500_14_gram56_run8_eq : (box34500_14_gram56_run0.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a16596746574617454935093854380438072813254918671847182717621218093409140617490748143804376426571)) = box34500_14_gram56_run8 := by decide +kernel

private def box34500_14_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram56_run8.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a165967465746174549350938543804380728132549186718471827176212180))).map Grid.toRows)
private def box34500_14_gram56_run16 : Option (Grid 11) := box34500_14_gram56_run16Rows.map Grid.ofRows
private theorem box34500_14_gram56_run16_eq : (box34500_14_gram56_run8.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a165967465746174549350938543804380728132549186718471827176212180)) = box34500_14_gram56_run16 := by decide +kernel

private def box34500_14_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram56_run16.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a1659674657461745493509385438043))).map Grid.toRows)
private def box34500_14_gram56_run24 : Option (Grid 11) := box34500_14_gram56_run24Rows.map Grid.ofRows
private theorem box34500_14_gram56_run24_eq : (box34500_14_gram56_run16.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a1659674657461745493509385438043)) = box34500_14_gram56_run24 := by decide +kernel

private def box34500_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram56_run24.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186))).map Grid.toRows)
private def box34500_14_gram56_run32 : Option (Grid 11) := box34500_14_gram56_run32Rows.map Grid.ofRows
private theorem box34500_14_gram56_run32_eq : (box34500_14_gram56_run24.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186)) = box34500_14_gram56_run32 := by decide +kernel

private def box34500_14_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram56_run32.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a2818671))).map Grid.toRows)
private def box34500_14_gram56_run40 : Option (Grid 11) := box34500_14_gram56_run40Rows.map Grid.ofRows
private theorem box34500_14_gram56_run40_eq : (box34500_14_gram56_run32.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a686a585438043807281326591a2818671)) = box34500_14_gram56_run40 := by decide +kernel

private def box34500_14_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram56_run40.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a6))).map Grid.toRows)
private def box34500_14_gram56_run48 : Option (Grid 11) := box34500_14_gram56_run48Rows.map Grid.ofRows
private theorem box34500_14_gram56_run48_eq : (box34500_14_gram56_run40.bind (run row34500Orientation.signs 8 0x815285328132528182715261218065a885a652a6)) = box34500_14_gram56_run48 := by decide +kernel

private def box34500_14_gram56_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram56_run48.bind (run row34500Orientation.signs 2 0x81528532))).map Grid.toRows)
private def box34500_14_gram56_run56 : Option (Grid 11) := box34500_14_gram56_run56Rows.map Grid.ofRows
private theorem box34500_14_gram56_run56_eq : (box34500_14_gram56_run48.bind (run row34500Orientation.signs 2 0x81528532)) = box34500_14_gram56_run56 := by decide +kernel

private theorem box34500_14_gram56_run : box34500_14_gram55_left.bind (run row34500Orientation.signs 58 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a1659674657461745493509385438043807281325491867184718271762121809340914061749074814380437642657184718271807142703270754073407140) = box34500_14_gram56_run56 :=
  run_from_eq row34500Orientation.signs 8 50 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a1659674657461745493509385438043807281325491867184718271762121809340914061749074814380437642657184718271807142703270754073407140 box34500_14_gram56_run0_eq (run_from_eq row34500Orientation.signs 8 42 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a16596746574617454935093854380438072813254918671847182717621218093409140617490748143804376426571 box34500_14_gram56_run8_eq (run_from_eq row34500Orientation.signs 8 34 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a165967465746174549350938543804380728132549186718471827176212180 box34500_14_gram56_run16_eq (run_from_eq row34500Orientation.signs 8 26 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a1659674657461745493509385438043 box34500_14_gram56_run24_eq (run_from_eq row34500Orientation.signs 8 18 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186 box34500_14_gram56_run32_eq (run_from_eq row34500Orientation.signs 8 10 0x815285328132528182715261218065a885a652a686a585438043807281326591a2818671 box34500_14_gram56_run40_eq (run_from_eq row34500Orientation.signs 8 2 0x815285328132528182715261218065a885a652a6 box34500_14_gram56_run48_eq (box34500_14_gram56_run56_eq)))))))

def box34500_14_gram56 : Tree 11 := .close 58 0x815285328132528182715261218065a885a652a686a585438043807281326591a281867184718271534176212180541065a8a186a1659674657461745493509385438043807281325491867184718271762121809340914061749074814380437642657184718271807142703270754073407140
private theorem box34500_14_gram56_checked : box34500_14_gram56.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram56_run (by decide +kernel)

private def box34500_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram55_right.bind (run row34500Orientation.signs 8 0xa486a1656593634065a8967485328132867184718271a0617621639496746174607452936072813282717621214092744270327073407140))).map Grid.toRows)
private def box34500_14_gram57_run0 : Option (Grid 11) := box34500_14_gram57_run0Rows.map Grid.ofRows
private theorem box34500_14_gram57_run0_eq : (box34500_14_gram55_right.bind (run row34500Orientation.signs 8 0xa486a1656593634065a8967485328132867184718271a0617621639496746174607452936072813282717621214092744270327073407140)) = box34500_14_gram57_run0 := by decide +kernel

private def box34500_14_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram57_run0.bind (run row34500Orientation.signs 8 0xa486a1656593634065a8967485328132867184718271a06176216394967461746074529360728132))).map Grid.toRows)
private def box34500_14_gram57_run8 : Option (Grid 11) := box34500_14_gram57_run8Rows.map Grid.ofRows
private theorem box34500_14_gram57_run8_eq : (box34500_14_gram57_run0.bind (run row34500Orientation.signs 8 0xa486a1656593634065a8967485328132867184718271a06176216394967461746074529360728132)) = box34500_14_gram57_run8 := by decide +kernel

private def box34500_14_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram57_run8.bind (run row34500Orientation.signs 8 0xa486a1656593634065a8967485328132867184718271a061))).map Grid.toRows)
private def box34500_14_gram57_run16 : Option (Grid 11) := box34500_14_gram57_run16Rows.map Grid.ofRows
private theorem box34500_14_gram57_run16_eq : (box34500_14_gram57_run8.bind (run row34500Orientation.signs 8 0xa486a1656593634065a8967485328132867184718271a061)) = box34500_14_gram57_run16 := by decide +kernel

private def box34500_14_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram57_run16.bind (run row34500Orientation.signs 4 0xa486a16565936340))).map Grid.toRows)
private def box34500_14_gram57_run24 : Option (Grid 11) := box34500_14_gram57_run24Rows.map Grid.ofRows
private theorem box34500_14_gram57_run24_eq : (box34500_14_gram57_run16.bind (run row34500Orientation.signs 4 0xa486a16565936340)) = box34500_14_gram57_run24 := by decide +kernel

private theorem box34500_14_gram57_run : box34500_14_gram55_right.bind (run row34500Orientation.signs 28 0xa486a1656593634065a8967485328132867184718271a0617621639496746174607452936072813282717621214092744270327073407140) = box34500_14_gram57_run24 :=
  run_from_eq row34500Orientation.signs 8 20 0xa486a1656593634065a8967485328132867184718271a0617621639496746174607452936072813282717621214092744270327073407140 box34500_14_gram57_run0_eq (run_from_eq row34500Orientation.signs 8 12 0xa486a1656593634065a8967485328132867184718271a06176216394967461746074529360728132 box34500_14_gram57_run8_eq (run_from_eq row34500Orientation.signs 8 4 0xa486a1656593634065a8967485328132867184718271a061 box34500_14_gram57_run16_eq (box34500_14_gram57_run24_eq)))

private def box34500_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram57_run24 0 0 4 7 (-65054350993799) false).map Grid.toRows)
private def box34500_14_gram57_left : Option (Grid 11) := box34500_14_gram57_leftRows.map Grid.ofRows
private theorem box34500_14_gram57_left_eq : splitChild? row34500Orientation.signs box34500_14_gram57_run24 0 0 4 7 (-65054350993799) false = box34500_14_gram57_left := by decide +kernel

private def box34500_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram57_run24 0 0 4 7 (-65054350993799) true).map Grid.toRows)
private def box34500_14_gram57_right : Option (Grid 11) := box34500_14_gram57_rightRows.map Grid.ofRows
private theorem box34500_14_gram57_right_eq : splitChild? row34500Orientation.signs box34500_14_gram57_run24 0 0 4 7 (-65054350993799) true = box34500_14_gram57_right := by decide +kernel

private def box34500_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram57_left.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a87594a08461749074807452938143804385328671847182717621327073407140))).map Grid.toRows)
private def box34500_14_gram58_run0 : Option (Grid 11) := box34500_14_gram58_run0Rows.map Grid.ofRows
private theorem box34500_14_gram58_run0_eq : (box34500_14_gram57_left.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a87594a08461749074807452938143804385328671847182717621327073407140)) = box34500_14_gram58_run0 := by decide +kernel

private def box34500_14_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram58_run0.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a87594a084617490748074529381438043))).map Grid.toRows)
private def box34500_14_gram58_run8 : Option (Grid 11) := box34500_14_gram58_run8Rows.map Grid.ofRows
private theorem box34500_14_gram58_run8_eq : (box34500_14_gram58_run0.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a87594a084617490748074529381438043)) = box34500_14_gram58_run8 := by decide +kernel

private def box34500_14_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram58_run8.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a8))).map Grid.toRows)
private def box34500_14_gram58_run16 : Option (Grid 11) := box34500_14_gram58_run16Rows.map Grid.ofRows
private theorem box34500_14_gram58_run16_eq : (box34500_14_gram58_run8.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a8)) = box34500_14_gram58_run16 := by decide +kernel

private def box34500_14_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram58_run16.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a2818671))).map Grid.toRows)
private def box34500_14_gram58_run24 : Option (Grid 11) := box34500_14_gram58_run24Rows.map Grid.ofRows
private theorem box34500_14_gram58_run24_eq : (box34500_14_gram58_run16.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a2818671)) = box34500_14_gram58_run24 := by decide +kernel

private def box34500_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram58_run24.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a1656574))).map Grid.toRows)
private def box34500_14_gram58_run32 : Option (Grid 11) := box34500_14_gram58_run32Rows.map Grid.ofRows
private theorem box34500_14_gram58_run32_eq : (box34500_14_gram58_run24.bind (run row34500Orientation.signs 8 0x51a885a681a6a17686a561a5a1656574)) = box34500_14_gram58_run32 := by decide +kernel

private theorem box34500_14_gram58_run : box34500_14_gram57_left.bind (run row34500Orientation.signs 40 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a87594a08461749074807452938143804385328671847182717621327073407140) = box34500_14_gram58_run32 :=
  run_from_eq row34500Orientation.signs 8 32 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a87594a08461749074807452938143804385328671847182717621327073407140 box34500_14_gram58_run0_eq (run_from_eq row34500Orientation.signs 8 24 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a87594a084617490748074529381438043 box34500_14_gram58_run8_eq (run_from_eq row34500Orientation.signs 8 16 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a8 box34500_14_gram58_run16_eq (run_from_eq row34500Orientation.signs 8 8 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a2818671 box34500_14_gram58_run24_eq (box34500_14_gram58_run32_eq))))

def box34500_14_gram58 : Tree 11 := .close 40 0x51a885a681a6a17686a561a5a16565745493a182853281325491a781a28186718271a26176212180a7409340914065a87594a08461749074807452938143804385328671847182717621327073407140
private theorem box34500_14_gram58_checked : box34500_14_gram58.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram58_run (by decide +kernel)

private def box34500_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram57_right.bind (run row34500Orientation.signs 8 0x1053504353a2a382a2818271a26121806174814380438072847182717140))).map Grid.toRows)
private def box34500_14_gram59_run0 : Option (Grid 11) := box34500_14_gram59_run0Rows.map Grid.ofRows
private theorem box34500_14_gram59_run0_eq : (box34500_14_gram57_right.bind (run row34500Orientation.signs 8 0x1053504353a2a382a2818271a26121806174814380438072847182717140)) = box34500_14_gram59_run0 := by decide +kernel

private def box34500_14_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram59_run0.bind (run row34500Orientation.signs 7 0x1053504353a2a382a2818271a261))).map Grid.toRows)
private def box34500_14_gram59_run8 : Option (Grid 11) := box34500_14_gram59_run8Rows.map Grid.ofRows
private theorem box34500_14_gram59_run8_eq : (box34500_14_gram59_run0.bind (run row34500Orientation.signs 7 0x1053504353a2a382a2818271a261)) = box34500_14_gram59_run8 := by decide +kernel

private theorem box34500_14_gram59_run : box34500_14_gram57_right.bind (run row34500Orientation.signs 15 0x1053504353a2a382a2818271a26121806174814380438072847182717140) = box34500_14_gram59_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x1053504353a2a382a2818271a26121806174814380438072847182717140 box34500_14_gram59_run0_eq (box34500_14_gram59_run8_eq)

def box34500_14_gram59 : Tree 11 := .close 15 0x1053504353a2a382a2818271a26121806174814380438072847182717140
private theorem box34500_14_gram59_checked : box34500_14_gram59.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram59_run (by decide +kernel)

def box34500_14_gram57 : Tree 11 := .split 28 0xa486a1656593634065a8967485328132867184718271a0617621639496746174607452936072813282717621214092744270327073407140 4 7 (-65054350993799) box34500_14_gram58 box34500_14_gram59
private theorem box34500_14_gram57_checked : box34500_14_gram57.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram57_run box34500_14_gram57_left_eq box34500_14_gram57_right_eq box34500_14_gram58_checked box34500_14_gram59_checked

def box34500_14_gram55 : Tree 11 := .split 14 0x75945410504152105493509354919041934091309074907292744270 0 7 (188337404563329) box34500_14_gram56 box34500_14_gram57
private theorem box34500_14_gram55_checked : box34500_14_gram55.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram55_run box34500_14_gram55_left_eq box34500_14_gram55_right_eq box34500_14_gram56_checked box34500_14_gram57_checked

def box34500_14_gram49 : Tree 11 := .split 7 0x2130764242703270734071307320 4 7 (-77382656350752) box34500_14_gram50 box34500_14_gram55
private theorem box34500_14_gram49_checked : box34500_14_gram49.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram49_run box34500_14_gram49_left_eq box34500_14_gram49_right_eq box34500_14_gram50_checked box34500_14_gram55_checked

def box34500_14_gram45 : Tree 11 := .split 0 0x0 0 7 (176009099206376) box34500_14_gram46 box34500_14_gram49
private theorem box34500_14_gram45_checked : box34500_14_gram45.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram45_run box34500_14_gram45_left_eq box34500_14_gram45_right_eq box34500_14_gram46_checked box34500_14_gram49_checked

private def box34500_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram44_right.bind (run row34500Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box34500_14_gram60_run0 : Option (Grid 11) := box34500_14_gram60_run0Rows.map Grid.ofRows
private theorem box34500_14_gram60_run0_eq : (box34500_14_gram44_right.bind (run row34500Orientation.signs 2 0x92744270)) = box34500_14_gram60_run0 := by decide +kernel

private theorem box34500_14_gram60_run : box34500_14_gram44_right.bind (run row34500Orientation.signs 2 0x92744270) = box34500_14_gram60_run0 :=
  box34500_14_gram60_run0_eq

private def box34500_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram60_run0 0 0 0 7 (176009099206376) false).map Grid.toRows)
private def box34500_14_gram60_left : Option (Grid 11) := box34500_14_gram60_leftRows.map Grid.ofRows
private theorem box34500_14_gram60_left_eq : splitChild? row34500Orientation.signs box34500_14_gram60_run0 0 0 0 7 (176009099206376) false = box34500_14_gram60_left := by decide +kernel

private def box34500_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram60_run0 0 0 0 7 (176009099206376) true).map Grid.toRows)
private def box34500_14_gram60_right : Option (Grid 11) := box34500_14_gram60_rightRows.map Grid.ofRows
private theorem box34500_14_gram60_right_eq : splitChild? row34500Orientation.signs box34500_14_gram60_run0 0 0 0 7 (176009099206376) true = box34500_14_gram60_right := by decide +kernel

private def box34500_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram60_left.bind (run row34500Orientation.signs 8 0xa165a18265a1a281a261a165a18265a1a2616174a182a2617621617482717621218082712180804380728271214091308073907284717341427071407130))).map Grid.toRows)
private def box34500_14_gram61_run0 : Option (Grid 11) := box34500_14_gram61_run0Rows.map Grid.ofRows
private theorem box34500_14_gram61_run0_eq : (box34500_14_gram60_left.bind (run row34500Orientation.signs 8 0xa165a18265a1a281a261a165a18265a1a2616174a182a2617621617482717621218082712180804380728271214091308073907284717341427071407130)) = box34500_14_gram61_run0 := by decide +kernel

private def box34500_14_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram61_run0.bind (run row34500Orientation.signs 8 0xa165a18265a1a281a261a165a18265a1a2616174a182a26176216174827176212180827121808043807282712140))).map Grid.toRows)
private def box34500_14_gram61_run8 : Option (Grid 11) := box34500_14_gram61_run8Rows.map Grid.ofRows
private theorem box34500_14_gram61_run8_eq : (box34500_14_gram61_run0.bind (run row34500Orientation.signs 8 0xa165a18265a1a281a261a165a18265a1a2616174a182a26176216174827176212180827121808043807282712140)) = box34500_14_gram61_run8 := by decide +kernel

private def box34500_14_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram61_run8.bind (run row34500Orientation.signs 8 0xa165a18265a1a281a261a165a18265a1a2616174a182a261762161748271))).map Grid.toRows)
private def box34500_14_gram61_run16 : Option (Grid 11) := box34500_14_gram61_run16Rows.map Grid.ofRows
private theorem box34500_14_gram61_run16_eq : (box34500_14_gram61_run8.bind (run row34500Orientation.signs 8 0xa165a18265a1a281a261a165a18265a1a2616174a182a261762161748271)) = box34500_14_gram61_run16 := by decide +kernel

private def box34500_14_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram61_run16.bind (run row34500Orientation.signs 7 0xa165a18265a1a281a261a165a182))).map Grid.toRows)
private def box34500_14_gram61_run24 : Option (Grid 11) := box34500_14_gram61_run24Rows.map Grid.ofRows
private theorem box34500_14_gram61_run24_eq : (box34500_14_gram61_run16.bind (run row34500Orientation.signs 7 0xa165a18265a1a281a261a165a182)) = box34500_14_gram61_run24 := by decide +kernel

private theorem box34500_14_gram61_run : box34500_14_gram60_left.bind (run row34500Orientation.signs 31 0xa165a18265a1a281a261a165a18265a1a2616174a182a2617621617482717621218082712180804380728271214091308073907284717341427071407130) = box34500_14_gram61_run24 :=
  run_from_eq row34500Orientation.signs 8 23 0xa165a18265a1a281a261a165a18265a1a2616174a182a2617621617482717621218082712180804380728271214091308073907284717341427071407130 box34500_14_gram61_run0_eq (run_from_eq row34500Orientation.signs 8 15 0xa165a18265a1a281a261a165a18265a1a2616174a182a26176216174827176212180827121808043807282712140 box34500_14_gram61_run8_eq (run_from_eq row34500Orientation.signs 8 7 0xa165a18265a1a281a261a165a18265a1a2616174a182a261762161748271 box34500_14_gram61_run16_eq (box34500_14_gram61_run24_eq)))

private def box34500_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram61_run24 0 0 4 7 (-28069434922940) false).map Grid.toRows)
private def box34500_14_gram61_left : Option (Grid 11) := box34500_14_gram61_leftRows.map Grid.ofRows
private theorem box34500_14_gram61_left_eq : splitChild? row34500Orientation.signs box34500_14_gram61_run24 0 0 4 7 (-28069434922940) false = box34500_14_gram61_left := by decide +kernel

private def box34500_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram61_run24 0 0 4 7 (-28069434922940) true).map Grid.toRows)
private def box34500_14_gram61_right : Option (Grid 11) := box34500_14_gram61_rightRows.map Grid.ofRows
private theorem box34500_14_gram61_right_eq : splitChild? row34500Orientation.signs box34500_14_gram61_run24 0 0 4 7 (-28069434922940) true = box34500_14_gram61_right := by decide +kernel

private def box34500_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram61_left.bind (run row34500Orientation.signs 8 0x9165967496a365a36593a953a38265a18271a26176212180934063409140a38763949674617490746074814380438471a761327073407140))).map Grid.toRows)
private def box34500_14_gram62_run0 : Option (Grid 11) := box34500_14_gram62_run0Rows.map Grid.ofRows
private theorem box34500_14_gram62_run0_eq : (box34500_14_gram61_left.bind (run row34500Orientation.signs 8 0x9165967496a365a36593a953a38265a18271a26176212180934063409140a38763949674617490746074814380438471a761327073407140)) = box34500_14_gram62_run0 := by decide +kernel

private def box34500_14_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram62_run0.bind (run row34500Orientation.signs 8 0x9165967496a365a36593a953a38265a18271a26176212180934063409140a3876394967461749074))).map Grid.toRows)
private def box34500_14_gram62_run8 : Option (Grid 11) := box34500_14_gram62_run8Rows.map Grid.ofRows
private theorem box34500_14_gram62_run8_eq : (box34500_14_gram62_run0.bind (run row34500Orientation.signs 8 0x9165967496a365a36593a953a38265a18271a26176212180934063409140a3876394967461749074)) = box34500_14_gram62_run8 := by decide +kernel

private def box34500_14_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram62_run8.bind (run row34500Orientation.signs 8 0x9165967496a365a36593a953a38265a18271a26176212180))).map Grid.toRows)
private def box34500_14_gram62_run16 : Option (Grid 11) := box34500_14_gram62_run16Rows.map Grid.ofRows
private theorem box34500_14_gram62_run16_eq : (box34500_14_gram62_run8.bind (run row34500Orientation.signs 8 0x9165967496a365a36593a953a38265a18271a26176212180)) = box34500_14_gram62_run16 := by decide +kernel

private def box34500_14_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram62_run16.bind (run row34500Orientation.signs 4 0x9165967496a365a3))).map Grid.toRows)
private def box34500_14_gram62_run24 : Option (Grid 11) := box34500_14_gram62_run24Rows.map Grid.ofRows
private theorem box34500_14_gram62_run24_eq : (box34500_14_gram62_run16.bind (run row34500Orientation.signs 4 0x9165967496a365a3)) = box34500_14_gram62_run24 := by decide +kernel

private theorem box34500_14_gram62_run : box34500_14_gram61_left.bind (run row34500Orientation.signs 28 0x9165967496a365a36593a953a38265a18271a26176212180934063409140a38763949674617490746074814380438471a761327073407140) = box34500_14_gram62_run24 :=
  run_from_eq row34500Orientation.signs 8 20 0x9165967496a365a36593a953a38265a18271a26176212180934063409140a38763949674617490746074814380438471a761327073407140 box34500_14_gram62_run0_eq (run_from_eq row34500Orientation.signs 8 12 0x9165967496a365a36593a953a38265a18271a26176212180934063409140a3876394967461749074 box34500_14_gram62_run8_eq (run_from_eq row34500Orientation.signs 8 4 0x9165967496a365a36593a953a38265a18271a26176212180 box34500_14_gram62_run16_eq (box34500_14_gram62_run24_eq)))

def box34500_14_gram62 : Tree 11 := .close 28 0x9165967496a365a36593a953a38265a18271a26176212180934063409140a38763949674617490746074814380438471a761327073407140
private theorem box34500_14_gram62_checked : box34500_14_gram62.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram62_run (by decide +kernel)

private def box34500_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram61_right.bind (run row34500Orientation.signs 8 0x806286a182a18671a2617621218081a6a165617481438043a182807265a1a28186718471827176217140))).map Grid.toRows)
private def box34500_14_gram63_run0 : Option (Grid 11) := box34500_14_gram63_run0Rows.map Grid.ofRows
private theorem box34500_14_gram63_run0_eq : (box34500_14_gram61_right.bind (run row34500Orientation.signs 8 0x806286a182a18671a2617621218081a6a165617481438043a182807265a1a28186718471827176217140)) = box34500_14_gram63_run0 := by decide +kernel

private def box34500_14_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram63_run0.bind (run row34500Orientation.signs 8 0x806286a182a18671a2617621218081a6a165617481438043a182))).map Grid.toRows)
private def box34500_14_gram63_run8 : Option (Grid 11) := box34500_14_gram63_run8Rows.map Grid.ofRows
private theorem box34500_14_gram63_run8_eq : (box34500_14_gram63_run0.bind (run row34500Orientation.signs 8 0x806286a182a18671a2617621218081a6a165617481438043a182)) = box34500_14_gram63_run8 := by decide +kernel

private def box34500_14_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram63_run8.bind (run row34500Orientation.signs 5 0x806286a182a18671a261))).map Grid.toRows)
private def box34500_14_gram63_run16 : Option (Grid 11) := box34500_14_gram63_run16Rows.map Grid.ofRows
private theorem box34500_14_gram63_run16_eq : (box34500_14_gram63_run8.bind (run row34500Orientation.signs 5 0x806286a182a18671a261)) = box34500_14_gram63_run16 := by decide +kernel

private theorem box34500_14_gram63_run : box34500_14_gram61_right.bind (run row34500Orientation.signs 21 0x806286a182a18671a2617621218081a6a165617481438043a182807265a1a28186718471827176217140) = box34500_14_gram63_run16 :=
  run_from_eq row34500Orientation.signs 8 13 0x806286a182a18671a2617621218081a6a165617481438043a182807265a1a28186718471827176217140 box34500_14_gram63_run0_eq (run_from_eq row34500Orientation.signs 8 5 0x806286a182a18671a2617621218081a6a165617481438043a182 box34500_14_gram63_run8_eq (box34500_14_gram63_run16_eq))

def box34500_14_gram63 : Tree 11 := .close 21 0x806286a182a18671a2617621218081a6a165617481438043a182807265a1a28186718471827176217140
private theorem box34500_14_gram63_checked : box34500_14_gram63.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram63_run (by decide +kernel)

def box34500_14_gram61 : Tree 11 := .split 31 0xa165a18265a1a281a261a165a18265a1a2616174a182a2617621617482717621218082712180804380728271214091308073907284717341427071407130 4 7 (-28069434922940) box34500_14_gram62 box34500_14_gram63
private theorem box34500_14_gram61_checked : box34500_14_gram61.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box34500_14_gram61_run box34500_14_gram61_left_eq box34500_14_gram61_right_eq box34500_14_gram62_checked box34500_14_gram63_checked

private def box34500_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram60_right.bind (run row34500Orientation.signs 8 0x52612180843061748072827176212180804380728271804132702140847173414270714071307320))).map Grid.toRows)
private def box34500_14_gram64_run0 : Option (Grid 11) := box34500_14_gram64_run0Rows.map Grid.ofRows
private theorem box34500_14_gram64_run0_eq : (box34500_14_gram60_right.bind (run row34500Orientation.signs 8 0x52612180843061748072827176212180804380728271804132702140847173414270714071307320)) = box34500_14_gram64_run0 := by decide +kernel

private def box34500_14_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram64_run0.bind (run row34500Orientation.signs 8 0x526121808430617480728271762121808043807282718041))).map Grid.toRows)
private def box34500_14_gram64_run8 : Option (Grid 11) := box34500_14_gram64_run8Rows.map Grid.ofRows
private theorem box34500_14_gram64_run8_eq : (box34500_14_gram64_run0.bind (run row34500Orientation.signs 8 0x526121808430617480728271762121808043807282718041)) = box34500_14_gram64_run8 := by decide +kernel

private def box34500_14_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram64_run8.bind (run row34500Orientation.signs 4 0x5261218084306174))).map Grid.toRows)
private def box34500_14_gram64_run16 : Option (Grid 11) := box34500_14_gram64_run16Rows.map Grid.ofRows
private theorem box34500_14_gram64_run16_eq : (box34500_14_gram64_run8.bind (run row34500Orientation.signs 4 0x5261218084306174)) = box34500_14_gram64_run16 := by decide +kernel

private theorem box34500_14_gram64_run : box34500_14_gram60_right.bind (run row34500Orientation.signs 20 0x52612180843061748072827176212180804380728271804132702140847173414270714071307320) = box34500_14_gram64_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x52612180843061748072827176212180804380728271804132702140847173414270714071307320 box34500_14_gram64_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x526121808430617480728271762121808043807282718041 box34500_14_gram64_run8_eq (box34500_14_gram64_run16_eq))

private def box34500_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram64_run16 0 0 4 7 (-28069434922940) false).map Grid.toRows)
private def box34500_14_gram64_left : Option (Grid 11) := box34500_14_gram64_leftRows.map Grid.ofRows
private theorem box34500_14_gram64_left_eq : splitChild? row34500Orientation.signs box34500_14_gram64_run16 0 0 4 7 (-28069434922940) false = box34500_14_gram64_left := by decide +kernel

private def box34500_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_14_gram64_run16 0 0 4 7 (-28069434922940) true).map Grid.toRows)
private def box34500_14_gram64_right : Option (Grid 11) := box34500_14_gram64_rightRows.map Grid.ofRows
private theorem box34500_14_gram64_right_eq : splitChild? row34500Orientation.signs box34500_14_gram64_run16 0 0 4 7 (-28069434922940) true = box34500_14_gram64_right := by decide +kernel

private def box34500_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram64_left.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a18280726072813284718271a26176212180634096749274617460748143804384717621327073407140))).map Grid.toRows)
private def box34500_14_gram65_run0 : Option (Grid 11) := box34500_14_gram65_run0Rows.map Grid.ofRows
private theorem box34500_14_gram65_run0_eq : (box34500_14_gram64_left.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a18280726072813284718271a26176212180634096749274617460748143804384717621327073407140)) = box34500_14_gram65_run0 := by decide +kernel

private def box34500_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram65_run0.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a18280726072813284718271a261762121806340967492746174))).map Grid.toRows)
private def box34500_14_gram65_run8 : Option (Grid 11) := box34500_14_gram65_run8Rows.map Grid.ofRows
private theorem box34500_14_gram65_run8_eq : (box34500_14_gram65_run0.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a18280726072813284718271a261762121806340967492746174)) = box34500_14_gram65_run8 := by decide +kernel

private def box34500_14_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram65_run8.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a1828072607281328471))).map Grid.toRows)
private def box34500_14_gram65_run16 : Option (Grid 11) := box34500_14_gram65_run16Rows.map Grid.ofRows
private theorem box34500_14_gram65_run16_eq : (box34500_14_gram65_run8.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a1828072607281328471)) = box34500_14_gram65_run16 := by decide +kernel

private def box34500_14_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram65_run16.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074))).map Grid.toRows)
private def box34500_14_gram65_run24 : Option (Grid 11) := box34500_14_gram65_run24Rows.map Grid.ofRows
private theorem box34500_14_gram65_run24_eq : (box34500_14_gram65_run16.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074)) = box34500_14_gram65_run24 := by decide +kernel

private def box34500_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram65_run24.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261))).map Grid.toRows)
private def box34500_14_gram65_run32 : Option (Grid 11) := box34500_14_gram65_run32Rows.map Grid.ofRows
private theorem box34500_14_gram65_run32_eq : (box34500_14_gram65_run24.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261)) = box34500_14_gram65_run32 := by decide +kernel

private def box34500_14_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram65_run32.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043))).map Grid.toRows)
private def box34500_14_gram65_run40 : Option (Grid 11) := box34500_14_gram65_run40Rows.map Grid.ofRows
private theorem box34500_14_gram65_run40_eq : (box34500_14_gram65_run32.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043)) = box34500_14_gram65_run40 := by decide +kernel

private def box34500_14_gram65_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram65_run40.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271))).map Grid.toRows)
private def box34500_14_gram65_run48 : Option (Grid 11) := box34500_14_gram65_run48Rows.map Grid.ofRows
private theorem box34500_14_gram65_run48_eq : (box34500_14_gram65_run40.bind (run row34500Orientation.signs 8 0x1083804381a2a1828072a15252a1a28184718271)) = box34500_14_gram65_run48 := by decide +kernel

private def box34500_14_gram65_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram65_run48.bind (run row34500Orientation.signs 2 0x10838043))).map Grid.toRows)
private def box34500_14_gram65_run56 : Option (Grid 11) := box34500_14_gram65_run56Rows.map Grid.ofRows
private theorem box34500_14_gram65_run56_eq : (box34500_14_gram65_run48.bind (run row34500Orientation.signs 2 0x10838043)) = box34500_14_gram65_run56 := by decide +kernel

private theorem box34500_14_gram65_run : box34500_14_gram64_left.bind (run row34500Orientation.signs 58 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a18280726072813284718271a26176212180634096749274617460748143804384717621327073407140) = box34500_14_gram65_run56 :=
  run_from_eq row34500Orientation.signs 8 50 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a18280726072813284718271a26176212180634096749274617460748143804384717621327073407140 box34500_14_gram65_run0_eq (run_from_eq row34500Orientation.signs 8 42 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a18280726072813284718271a261762121806340967492746174 box34500_14_gram65_run8_eq (run_from_eq row34500Orientation.signs 8 34 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a1828072607281328471 box34500_14_gram65_run16_eq (run_from_eq row34500Orientation.signs 8 26 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074 box34500_14_gram65_run24_eq (run_from_eq row34500Orientation.signs 8 18 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261 box34500_14_gram65_run32_eq (run_from_eq row34500Orientation.signs 8 10 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043 box34500_14_gram65_run40_eq (run_from_eq row34500Orientation.signs 8 2 0x1083804381a2a1828072a15252a1a28184718271 box34500_14_gram65_run48_eq (box34500_14_gram65_run56_eq)))))))

def box34500_14_gram65 : Tree 11 := .close 58 0x1083804381a2a1828072a15252a1a28184718271a2615261218081a661a5a16565938043a182813265a1a281867184718271a261762121806340a1656394967461746074659352938043a18280726072813284718271a26176212180634096749274617460748143804384717621327073407140
private theorem box34500_14_gram65_checked : box34500_14_gram65.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box34500_14_gram65_run (by decide +kernel)

private def box34500_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram64_right.bind (run row34500Orientation.signs 8 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186a165967465749274617460748143804380726072867184718271762173407140))).map Grid.toRows)
private def box34500_14_gram66_run0 : Option (Grid 11) := box34500_14_gram66_run0Rows.map Grid.ofRows
private theorem box34500_14_gram66_run0_eq : (box34500_14_gram64_right.bind (run row34500Orientation.signs 8 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186a165967465749274617460748143804380726072867184718271762173407140)) = box34500_14_gram66_run0 := by decide +kernel

private def box34500_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram66_run0.bind (run row34500Orientation.signs 8 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186a1659674657492746174607481438043))).map Grid.toRows)
private def box34500_14_gram66_run8 : Option (Grid 11) := box34500_14_gram66_run8Rows.map Grid.ofRows
private theorem box34500_14_gram66_run8_eq : (box34500_14_gram66_run0.bind (run row34500Orientation.signs 8 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186a1659674657492746174607481438043)) = box34500_14_gram66_run8 := by decide +kernel

private def box34500_14_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram66_run8.bind (run row34500Orientation.signs 8 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186))).map Grid.toRows)
private def box34500_14_gram66_run16 : Option (Grid 11) := box34500_14_gram66_run16Rows.map Grid.ofRows
private theorem box34500_14_gram66_run16_eq : (box34500_14_gram66_run8.bind (run row34500Orientation.signs 8 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186)) = box34500_14_gram66_run16 := by decide +kernel

private def box34500_14_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram66_run16.bind (run row34500Orientation.signs 8 0x821081a621a5a1656174659352938043a182a2818671))).map Grid.toRows)
private def box34500_14_gram66_run24 : Option (Grid 11) := box34500_14_gram66_run24Rows.map Grid.ofRows
private theorem box34500_14_gram66_run24_eq : (box34500_14_gram66_run16.bind (run row34500Orientation.signs 8 0x821081a621a5a1656174659352938043a182a2818671)) = box34500_14_gram66_run24 := by decide +kernel

private def box34500_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_14_gram66_run24.bind (run row34500Orientation.signs 3 0x821081a621a5))).map Grid.toRows)
private def box34500_14_gram66_run32 : Option (Grid 11) := box34500_14_gram66_run32Rows.map Grid.ofRows
private theorem box34500_14_gram66_run32_eq : (box34500_14_gram66_run24.bind (run row34500Orientation.signs 3 0x821081a621a5)) = box34500_14_gram66_run32 := by decide +kernel

private theorem box34500_14_gram66_run : box34500_14_gram64_right.bind (run row34500Orientation.signs 35 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186a165967465749274617460748143804380726072867184718271762173407140) = box34500_14_gram66_run32 :=
  run_from_eq row34500Orientation.signs 8 27 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186a165967465749274617460748143804380726072867184718271762173407140 box34500_14_gram66_run0_eq (run_from_eq row34500Orientation.signs 8 19 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186a1659674657492746174607481438043 box34500_14_gram66_run8_eq (run_from_eq row34500Orientation.signs 8 11 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186 box34500_14_gram66_run16_eq (run_from_eq row34500Orientation.signs 8 3 0x821081a621a5a1656174659352938043a182a2818671 box34500_14_gram66_run24_eq (box34500_14_gram66_run32_eq))))

def box34500_14_gram66 : Tree 11 := .close 35 0x821081a621a5a1656174659352938043a182a281867184718271a2617621218063403287a186a165967465749274617460748143804380726072867184718271762173407140
private theorem box34500_14_gram66_checked : box34500_14_gram66.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box34500_14_gram66_run (by decide +kernel)

def box34500_14_gram64 : Tree 11 := .split 20 0x52612180843061748072827176212180804380728271804132702140847173414270714071307320 4 7 (-28069434922940) box34500_14_gram65 box34500_14_gram66
private theorem box34500_14_gram64_checked : box34500_14_gram64.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram64_run box34500_14_gram64_left_eq box34500_14_gram64_right_eq box34500_14_gram65_checked box34500_14_gram66_checked

def box34500_14_gram60 : Tree 11 := .split 2 0x92744270 0 7 (176009099206376) box34500_14_gram61 box34500_14_gram64
private theorem box34500_14_gram60_checked : box34500_14_gram60.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram60_run box34500_14_gram60_left_eq box34500_14_gram60_right_eq box34500_14_gram61_checked box34500_14_gram64_checked

def box34500_14_gram44 : Tree 11 := .split 0 0x0 4 7 (-52726045636846) box34500_14_gram45 box34500_14_gram60
private theorem box34500_14_gram44_checked : box34500_14_gram44.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram44_run box34500_14_gram44_left_eq box34500_14_gram44_right_eq box34500_14_gram45_checked box34500_14_gram60_checked

def box34500_14_gram34 : Tree 11 := .split 0 0x0 0 7 (151352488492470) box34500_14_gram35 box34500_14_gram44
private theorem box34500_14_gram34_checked : box34500_14_gram34.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram34_run box34500_14_gram34_left_eq box34500_14_gram34_right_eq box34500_14_gram35_checked box34500_14_gram44_checked

def box34500_14_gram10 : Tree 11 := .split 0 0x0 4 7 (-102039267064658) box34500_14_gram11 box34500_14_gram34
private theorem box34500_14_gram10_checked : box34500_14_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_14_gram10_run box34500_14_gram10_left_eq box34500_14_gram10_right_eq box34500_14_gram11_checked box34500_14_gram34_checked

def box34500_14_gram0 : Tree 11 := .split 6 0x3210a1655493509391539043 0 7 (102039267064658) box34500_14_gram1 box34500_14_gram10
private theorem box34500_14_gram0_checked : box34500_14_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_14_start = true :=
  Tree.checkToFrom_split_eq box34500_14_gram0_run box34500_14_gram0_left_eq box34500_14_gram0_right_eq box34500_14_gram1_checked box34500_14_gram10_checked

def box34500_14 : CoherenceTree 11 := .box box34500_14_gram0

theorem box34500_14_checked : box34500_14.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (200235844854287, 200665709920282) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (200235844854287, 200665709920282)) (t := box34500_14_gram0)
    box34500_14_start_eq box34500_14_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
