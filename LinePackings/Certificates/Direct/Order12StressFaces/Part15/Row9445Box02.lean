module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9445 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9445_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9445Pattern row9445Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box9445_2_start : Option (Grid 12) := box9445_2_startRows.map Grid.ofRows
private theorem box9445_2_start_eq : (some (angleStart row9445Pattern row9445Cuts (206743370393976, 207482242207841))) = box9445_2_start := by decide +kernel

private def box9445_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_2_start.bind (run row9445Orientation.signs 7 0x4031431076b94031326096744361))).map Grid.toRows)
private def box9445_2_gram0_run0 : Option (Grid 12) := box9445_2_gram0_run0Rows.map Grid.ofRows
private theorem box9445_2_gram0_run0_eq : (box9445_2_start.bind (run row9445Orientation.signs 7 0x4031431076b94031326096744361)) = box9445_2_gram0_run0 := by decide +kernel

private theorem box9445_2_gram0_run : box9445_2_start.bind (run row9445Orientation.signs 7 0x4031431076b94031326096744361) = box9445_2_gram0_run0 :=
  box9445_2_gram0_run0_eq

private def box9445_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_2_gram0_run0 0 0 6 9 (-119264092133872) false).map Grid.toRows)
private def box9445_2_gram0_left : Option (Grid 12) := box9445_2_gram0_leftRows.map Grid.ofRows
private theorem box9445_2_gram0_left_eq : splitChild? row9445Orientation.signs box9445_2_gram0_run0 0 0 6 9 (-119264092133872) false = box9445_2_gram0_left := by decide +kernel

private def box9445_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_2_gram0_run0 0 0 6 9 (-119264092133872) true).map Grid.toRows)
private def box9445_2_gram0_right : Option (Grid 12) := box9445_2_gram0_rightRows.map Grid.ofRows
private theorem box9445_2_gram0_right_eq : splitChild? row9445Orientation.signs box9445_2_gram0_run0 0 0 6 9 (-119264092133872) true = box9445_2_gram0_right := by decide +kernel

private def box9445_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_2_gram0_left.bind (run row9445Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9445_2_gram1_run0 : Option (Grid 12) := box9445_2_gram1_run0Rows.map Grid.ofRows
private theorem box9445_2_gram1_run0_eq : (box9445_2_gram0_left.bind (run row9445Orientation.signs 5 0x97b676b996b776b996b7)) = box9445_2_gram1_run0 := by decide +kernel

private theorem box9445_2_gram1_run : box9445_2_gram0_left.bind (run row9445Orientation.signs 5 0x97b676b996b776b996b7) = box9445_2_gram1_run0 :=
  box9445_2_gram1_run0_eq

def box9445_2_gram1 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9445_2_gram1_checked : box9445_2_gram1.checkToFrom row9445Orientation.signs (fun _ => false) box9445_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box9445_2_gram1_run (by decide +kernel)

private def box9445_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_2_gram0_right.bind (run row9445Orientation.signs 11 0x32402130403132404310403143104031431040314310))).map Grid.toRows)
private def box9445_2_gram2_run0 : Option (Grid 12) := box9445_2_gram2_run0Rows.map Grid.ofRows
private theorem box9445_2_gram2_run0_eq : (box9445_2_gram0_right.bind (run row9445Orientation.signs 11 0x32402130403132404310403143104031431040314310)) = box9445_2_gram2_run0 := by decide +kernel

private theorem box9445_2_gram2_run : box9445_2_gram0_right.bind (run row9445Orientation.signs 11 0x32402130403132404310403143104031431040314310) = box9445_2_gram2_run0 :=
  box9445_2_gram2_run0_eq

private def box9445_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_2_gram2_run0 0 0 6 9 (-84615700609930) false).map Grid.toRows)
private def box9445_2_gram2_left : Option (Grid 12) := box9445_2_gram2_leftRows.map Grid.ofRows
private theorem box9445_2_gram2_left_eq : splitChild? row9445Orientation.signs box9445_2_gram2_run0 0 0 6 9 (-84615700609930) false = box9445_2_gram2_left := by decide +kernel

private def box9445_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_2_gram2_run0 0 0 6 9 (-84615700609930) true).map Grid.toRows)
private def box9445_2_gram2_right : Option (Grid 12) := box9445_2_gram2_rightRows.map Grid.ofRows
private theorem box9445_2_gram2_right_eq : splitChild? row9445Orientation.signs box9445_2_gram2_run0 0 0 6 9 (-84615700609930) true = box9445_2_gram2_right := by decide +kernel

private def box9445_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_2_gram2_left.bind (run row9445Orientation.signs 32 0x21a772b6a1b5b2a5a295b194a274a1749164a1839263b1639163716351638143a3426532b1326132726132616321213051203210b598539893b7b376b276b19461747263716321632130321085ba53a8b598b398639893b7a387b37661747163216385ba87b976b974b9a9b8b3986398b4969864))).map Grid.toRows)
private def box9445_2_gram3_run0 : Option (Grid 12) := box9445_2_gram3_run0Rows.map Grid.ofRows
private theorem box9445_2_gram3_run0_eq : (box9445_2_gram2_left.bind (run row9445Orientation.signs 32 0x21a772b6a1b5b2a5a295b194a274a1749164a1839263b1639163716351638143a3426532b1326132726132616321213051203210b598539893b7b376b276b19461747263716321632130321085ba53a8b598b398639893b7a387b37661747163216385ba87b976b974b9a9b8b3986398b4969864)) = box9445_2_gram3_run0 := by decide +kernel

private def box9445_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_2_gram3_run0.bind (run row9445Orientation.signs 26 0x21a772b6a1b5b2a5a295b194a274a1749164a1839263b1639163716351638143a3426532b1326132726132616321213051203210))).map Grid.toRows)
private def box9445_2_gram3_run32 : Option (Grid 12) := box9445_2_gram3_run32Rows.map Grid.ofRows
private theorem box9445_2_gram3_run32_eq : (box9445_2_gram3_run0.bind (run row9445Orientation.signs 26 0x21a772b6a1b5b2a5a295b194a274a1749164a1839263b1639163716351638143a3426532b1326132726132616321213051203210)) = box9445_2_gram3_run32 := by decide +kernel

private theorem box9445_2_gram3_run : box9445_2_gram2_left.bind (run row9445Orientation.signs 58 0x21a772b6a1b5b2a5a295b194a274a1749164a1839263b1639163716351638143a3426532b1326132726132616321213051203210b598539893b7b376b276b19461747263716321632130321085ba53a8b598b398639893b7a387b37661747163216385ba87b976b974b9a9b8b3986398b4969864) = box9445_2_gram3_run32 :=
  run_from_eq row9445Orientation.signs 32 26 0x21a772b6a1b5b2a5a295b194a274a1749164a1839263b1639163716351638143a3426532b1326132726132616321213051203210b598539893b7b376b276b19461747263716321632130321085ba53a8b598b398639893b7a387b37661747163216385ba87b976b974b9a9b8b3986398b4969864 box9445_2_gram3_run0_eq (box9445_2_gram3_run32_eq)

def box9445_2_gram3 : Tree 12 := .close 58 0x21a772b6a1b5b2a5a295b194a274a1749164a1839263b1639163716351638143a3426532b1326132726132616321213051203210b598539893b7b376b276b19461747263716321632130321085ba53a8b598b398639893b7a387b37661747163216385ba87b976b974b9a9b8b3986398b4969864
private theorem box9445_2_gram3_checked : box9445_2_gram3.checkToFrom row9445Orientation.signs (fun _ => false) box9445_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box9445_2_gram3_run (by decide +kernel)

private def box9445_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_2_gram2_right.bind (run row9445Orientation.signs 32 0x3120329893b721b68296b376b2a592a5a295b194a274917498649263916372612130321096746174726371632163324074b9a9b8b3986398b896b4969376437676949864))).map Grid.toRows)
private def box9445_2_gram4_run0 : Option (Grid 12) := box9445_2_gram4_run0Rows.map Grid.ofRows
private theorem box9445_2_gram4_run0_eq : (box9445_2_gram2_right.bind (run row9445Orientation.signs 32 0x3120329893b721b68296b376b2a592a5a295b194a274917498649263916372612130321096746174726371632163324074b9a9b8b3986398b896b4969376437676949864)) = box9445_2_gram4_run0 := by decide +kernel

private def box9445_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_2_gram4_run0.bind (run row9445Orientation.signs 2 0x31203298))).map Grid.toRows)
private def box9445_2_gram4_run32 : Option (Grid 12) := box9445_2_gram4_run32Rows.map Grid.ofRows
private theorem box9445_2_gram4_run32_eq : (box9445_2_gram4_run0.bind (run row9445Orientation.signs 2 0x31203298)) = box9445_2_gram4_run32 := by decide +kernel

private theorem box9445_2_gram4_run : box9445_2_gram2_right.bind (run row9445Orientation.signs 34 0x3120329893b721b68296b376b2a592a5a295b194a274917498649263916372612130321096746174726371632163324074b9a9b8b3986398b896b4969376437676949864) = box9445_2_gram4_run32 :=
  run_from_eq row9445Orientation.signs 32 2 0x3120329893b721b68296b376b2a592a5a295b194a274917498649263916372612130321096746174726371632163324074b9a9b8b3986398b896b4969376437676949864 box9445_2_gram4_run0_eq (box9445_2_gram4_run32_eq)

def box9445_2_gram4 : Tree 12 := .close 34 0x3120329893b721b68296b376b2a592a5a295b194a274917498649263916372612130321096746174726371632163324074b9a9b8b3986398b896b4969376437676949864
private theorem box9445_2_gram4_checked : box9445_2_gram4.checkToFrom row9445Orientation.signs (fun _ => false) box9445_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box9445_2_gram4_run (by decide +kernel)

def box9445_2_gram2 : Tree 12 := .split 11 0x32402130403132404310403143104031431040314310 6 9 (-84615700609930) box9445_2_gram3 box9445_2_gram4
private theorem box9445_2_gram2_checked : box9445_2_gram2.checkToFrom row9445Orientation.signs (fun _ => false) box9445_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box9445_2_gram2_run box9445_2_gram2_left_eq box9445_2_gram2_right_eq box9445_2_gram3_checked box9445_2_gram4_checked

def box9445_2_gram0 : Tree 12 := .split 7 0x4031431076b94031326096744361 6 9 (-119264092133872) box9445_2_gram1 box9445_2_gram2
private theorem box9445_2_gram0_checked : box9445_2_gram0.checkToFrom row9445Orientation.signs (fun _ => false) box9445_2_start = true :=
  Tree.checkToFrom_split_eq box9445_2_gram0_run box9445_2_gram0_left_eq box9445_2_gram0_right_eq box9445_2_gram1_checked box9445_2_gram2_checked

def box9445_2 : CoherenceTree 12 := .box box9445_2_gram0

theorem box9445_2_checked : box9445_2.withAngles row9445Pattern row9445Orientation.signs row9445Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9445Pattern) (s := row9445Orientation.signs) (cuts := row9445Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box9445_2_gram0)
    box9445_2_start_eq box9445_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
