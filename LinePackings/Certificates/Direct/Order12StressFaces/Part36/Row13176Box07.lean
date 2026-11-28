module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box13176_7_start : Option (Grid 12) := box13176_7_startRows.map Grid.ofRows
private theorem box13176_7_start_eq : (some (angleStart row13176Pattern row13176Cuts (207482242207841, 207851678114774))) = box13176_7_start := by decide +kernel

private def box13176_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_start.bind (run row13176Orientation.signs 32 0x60b8b074405142a6b2a55074a25142512130327061baa15470544051b17451745074b054908386b964b993b854b754a7b1a751a7a9b6a276a8b597b451b4a17487b3a072))).map Grid.toRows)
private def box13176_7_gram0_run0 : Option (Grid 12) := box13176_7_gram0_run0Rows.map Grid.ofRows
private theorem box13176_7_gram0_run0_eq : (box13176_7_start.bind (run row13176Orientation.signs 32 0x60b8b074405142a6b2a55074a25142512130327061baa15470544051b17451745074b054908386b964b993b854b754a7b1a751a7a9b6a276a8b597b451b4a17487b3a072)) = box13176_7_gram0_run0 := by decide +kernel

private def box13176_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_gram0_run0.bind (run row13176Orientation.signs 2 0x60b8b074))).map Grid.toRows)
private def box13176_7_gram0_run32 : Option (Grid 12) := box13176_7_gram0_run32Rows.map Grid.ofRows
private theorem box13176_7_gram0_run32_eq : (box13176_7_gram0_run0.bind (run row13176Orientation.signs 2 0x60b8b074)) = box13176_7_gram0_run32 := by decide +kernel

private theorem box13176_7_gram0_run : box13176_7_start.bind (run row13176Orientation.signs 34 0x60b8b074405142a6b2a55074a25142512130327061baa15470544051b17451745074b054908386b964b993b854b754a7b1a751a7a9b6a276a8b597b451b4a17487b3a072) = box13176_7_gram0_run32 :=
  run_from_eq row13176Orientation.signs 32 2 0x60b8b074405142a6b2a55074a25142512130327061baa15470544051b17451745074b054908386b964b993b854b754a7b1a751a7a9b6a276a8b597b451b4a17487b3a072 box13176_7_gram0_run0_eq (box13176_7_gram0_run32_eq)

private def box13176_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_7_gram0_run32 0 0 1 6 (24431151990286) false).map Grid.toRows)
private def box13176_7_gram0_left : Option (Grid 12) := box13176_7_gram0_leftRows.map Grid.ofRows
private theorem box13176_7_gram0_left_eq : splitChild? row13176Orientation.signs box13176_7_gram0_run32 0 0 1 6 (24431151990286) false = box13176_7_gram0_left := by decide +kernel

private def box13176_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_7_gram0_run32 0 0 1 6 (24431151990286) true).map Grid.toRows)
private def box13176_7_gram0_right : Option (Grid 12) := box13176_7_gram0_rightRows.map Grid.ofRows
private theorem box13176_7_gram0_right_eq : splitChild? row13176Orientation.signs box13176_7_gram0_run32 0 0 1 6 (24431151990286) true = box13176_7_gram0_right := by decide +kernel

private def box13176_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_gram0_left.bind (run row13176Orientation.signs 32 0x20a882a6a286a086827672b587a582a5b2856085a875826565a4a054506286a176a165a16471a861a851405160b887b681a681a5a8656174b07470546472506276a165a1))).map Grid.toRows)
private def box13176_7_gram1_run0 : Option (Grid 12) := box13176_7_gram1_run0Rows.map Grid.ofRows
private theorem box13176_7_gram1_run0_eq : (box13176_7_gram0_left.bind (run row13176Orientation.signs 32 0x20a882a6a286a086827672b587a582a5b2856085a875826565a4a054506286a176a165a16471a861a851405160b887b681a681a5a8656174b07470546472506276a165a1)) = box13176_7_gram1_run0 := by decide +kernel

private def box13176_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_gram1_run0.bind (run row13176Orientation.signs 2 0x20a882a6))).map Grid.toRows)
private def box13176_7_gram1_run32 : Option (Grid 12) := box13176_7_gram1_run32Rows.map Grid.ofRows
private theorem box13176_7_gram1_run32_eq : (box13176_7_gram1_run0.bind (run row13176Orientation.signs 2 0x20a882a6)) = box13176_7_gram1_run32 := by decide +kernel

private theorem box13176_7_gram1_run : box13176_7_gram0_left.bind (run row13176Orientation.signs 34 0x20a882a6a286a086827672b587a582a5b2856085a875826565a4a054506286a176a165a16471a861a851405160b887b681a681a5a8656174b07470546472506276a165a1) = box13176_7_gram1_run32 :=
  run_from_eq row13176Orientation.signs 32 2 0x20a882a6a286a086827672b587a582a5b2856085a875826565a4a054506286a176a165a16471a861a851405160b887b681a681a5a8656174b07470546472506276a165a1 box13176_7_gram1_run0_eq (box13176_7_gram1_run32_eq)

def box13176_7_gram1 : Tree 12 := .close 34 0x20a882a6a286a086827672b587a582a5b2856085a875826565a4a054506286a176a165a16471a861a851405160b887b681a681a5a8656174b07470546472506276a165a1
private theorem box13176_7_gram1_checked : box13176_7_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box13176_7_gram1_run (by decide +kernel)

private def box13176_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_gram0_right.bind (run row13176Orientation.signs 3 0xa27697b676a1))).map Grid.toRows)
private def box13176_7_gram2_run0 : Option (Grid 12) := box13176_7_gram2_run0Rows.map Grid.ofRows
private theorem box13176_7_gram2_run0_eq : (box13176_7_gram0_right.bind (run row13176Orientation.signs 3 0xa27697b676a1)) = box13176_7_gram2_run0 := by decide +kernel

private theorem box13176_7_gram2_run : box13176_7_gram0_right.bind (run row13176Orientation.signs 3 0xa27697b676a1) = box13176_7_gram2_run0 :=
  box13176_7_gram2_run0_eq

private def box13176_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_7_gram2_run0 0 0 0 9 (-57155186554356) false).map Grid.toRows)
private def box13176_7_gram2_left : Option (Grid 12) := box13176_7_gram2_leftRows.map Grid.ofRows
private theorem box13176_7_gram2_left_eq : splitChild? row13176Orientation.signs box13176_7_gram2_run0 0 0 0 9 (-57155186554356) false = box13176_7_gram2_left := by decide +kernel

private def box13176_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_7_gram2_run0 0 0 0 9 (-57155186554356) true).map Grid.toRows)
private def box13176_7_gram2_right : Option (Grid 12) := box13176_7_gram2_rightRows.map Grid.ofRows
private theorem box13176_7_gram2_right_eq : splitChild? row13176Orientation.signs box13176_7_gram2_run0 0 0 0 9 (-57155186554356) true = box13176_7_gram2_right := by decide +kernel

private theorem box13176_7_gram3_run : box13176_7_gram2_left.bind (run row13176Orientation.signs 0 0x0) = box13176_7_gram2_left :=
  run_from_zero row13176Orientation.signs 0 box13176_7_gram2_left

private def box13176_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_7_gram2_left 0 0 2 8 (-127449491916909) false).map Grid.toRows)
private def box13176_7_gram3_left : Option (Grid 12) := box13176_7_gram3_leftRows.map Grid.ofRows
private theorem box13176_7_gram3_left_eq : splitChild? row13176Orientation.signs box13176_7_gram2_left 0 0 2 8 (-127449491916909) false = box13176_7_gram3_left := by decide +kernel

private def box13176_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_7_gram2_left 0 0 2 8 (-127449491916909) true).map Grid.toRows)
private def box13176_7_gram3_right : Option (Grid 12) := box13176_7_gram3_rightRows.map Grid.ofRows
private theorem box13176_7_gram3_right_eq : splitChild? row13176Orientation.signs box13176_7_gram2_left 0 0 2 8 (-127449491916909) true = box13176_7_gram3_right := by decide +kernel

private def box13176_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_gram3_left.bind (run row13176Orientation.signs 13 0x65a1652121306120321060b921a59062213032b8b296a2969286))).map Grid.toRows)
private def box13176_7_gram4_run0 : Option (Grid 12) := box13176_7_gram4_run0Rows.map Grid.ofRows
private theorem box13176_7_gram4_run0_eq : (box13176_7_gram3_left.bind (run row13176Orientation.signs 13 0x65a1652121306120321060b921a59062213032b8b296a2969286)) = box13176_7_gram4_run0 := by decide +kernel

private theorem box13176_7_gram4_run : box13176_7_gram3_left.bind (run row13176Orientation.signs 13 0x65a1652121306120321060b921a59062213032b8b296a2969286) = box13176_7_gram4_run0 :=
  box13176_7_gram4_run0_eq

def box13176_7_gram4 : Tree 12 := .close 13 0x65a1652121306120321060b921a59062213032b8b296a2969286
private theorem box13176_7_gram4_checked : box13176_7_gram4.checkToFrom row13176Orientation.signs (fun _ => false) box13176_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box13176_7_gram4_run (by decide +kernel)

private def box13176_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_gram3_right.bind (run row13176Orientation.signs 15 0x312021a621a5a15451a2615265a1a251213061203210a28621a5a285a862))).map Grid.toRows)
private def box13176_7_gram5_run0 : Option (Grid 12) := box13176_7_gram5_run0Rows.map Grid.ofRows
private theorem box13176_7_gram5_run0_eq : (box13176_7_gram3_right.bind (run row13176Orientation.signs 15 0x312021a621a5a15451a2615265a1a251213061203210a28621a5a285a862)) = box13176_7_gram5_run0 := by decide +kernel

private theorem box13176_7_gram5_run : box13176_7_gram3_right.bind (run row13176Orientation.signs 15 0x312021a621a5a15451a2615265a1a251213061203210a28621a5a285a862) = box13176_7_gram5_run0 :=
  box13176_7_gram5_run0_eq

def box13176_7_gram5 : Tree 12 := .close 15 0x312021a621a5a15451a2615265a1a251213061203210a28621a5a285a862
private theorem box13176_7_gram5_checked : box13176_7_gram5.checkToFrom row13176Orientation.signs (fun _ => false) box13176_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box13176_7_gram5_run (by decide +kernel)

def box13176_7_gram3 : Tree 12 := .split 0 0x0 2 8 (-127449491916909) box13176_7_gram4 box13176_7_gram5
private theorem box13176_7_gram3_checked : box13176_7_gram3.checkToFrom row13176Orientation.signs (fun _ => false) box13176_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box13176_7_gram3_run box13176_7_gram3_left_eq box13176_7_gram3_right_eq box13176_7_gram4_checked box13176_7_gram5_checked

private def box13176_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_gram2_right.bind (run row13176Orientation.signs 32 0x904390525042407170415041431095b893b8409892a642a6a296928682a5a985b875a875847595a4a9748754a961a2518790849097409130213090b88475b07464a140718790327061b9709397419130))).map Grid.toRows)
private def box13176_7_gram6_run0 : Option (Grid 12) := box13176_7_gram6_run0Rows.map Grid.ofRows
private theorem box13176_7_gram6_run0_eq : (box13176_7_gram2_right.bind (run row13176Orientation.signs 32 0x904390525042407170415041431095b893b8409892a642a6a296928682a5a985b875a875847595a4a9748754a961a2518790849097409130213090b88475b07464a140718790327061b9709397419130)) = box13176_7_gram6_run0 := by decide +kernel

private def box13176_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_7_gram6_run0.bind (run row13176Orientation.signs 8 0x904390525042407170415041431095b8))).map Grid.toRows)
private def box13176_7_gram6_run32 : Option (Grid 12) := box13176_7_gram6_run32Rows.map Grid.ofRows
private theorem box13176_7_gram6_run32_eq : (box13176_7_gram6_run0.bind (run row13176Orientation.signs 8 0x904390525042407170415041431095b8)) = box13176_7_gram6_run32 := by decide +kernel

private theorem box13176_7_gram6_run : box13176_7_gram2_right.bind (run row13176Orientation.signs 40 0x904390525042407170415041431095b893b8409892a642a6a296928682a5a985b875a875847595a4a9748754a961a2518790849097409130213090b88475b07464a140718790327061b9709397419130) = box13176_7_gram6_run32 :=
  run_from_eq row13176Orientation.signs 32 8 0x904390525042407170415041431095b893b8409892a642a6a296928682a5a985b875a875847595a4a9748754a961a2518790849097409130213090b88475b07464a140718790327061b9709397419130 box13176_7_gram6_run0_eq (box13176_7_gram6_run32_eq)

def box13176_7_gram6 : Tree 12 := .close 40 0x904390525042407170415041431095b893b8409892a642a6a296928682a5a985b875a875847595a4a9748754a961a2518790849097409130213090b88475b07464a140718790327061b9709397419130
private theorem box13176_7_gram6_checked : box13176_7_gram6.checkToFrom row13176Orientation.signs (fun _ => false) box13176_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box13176_7_gram6_run (by decide +kernel)

def box13176_7_gram2 : Tree 12 := .split 3 0xa27697b676a1 0 9 (-57155186554356) box13176_7_gram3 box13176_7_gram6
private theorem box13176_7_gram2_checked : box13176_7_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box13176_7_gram2_run box13176_7_gram2_left_eq box13176_7_gram2_right_eq box13176_7_gram3_checked box13176_7_gram6_checked

def box13176_7_gram0 : Tree 12 := .split 34 0x60b8b074405142a6b2a55074a25142512130327061baa15470544051b17451745074b054908386b964b993b854b754a7b1a751a7a9b6a276a8b597b451b4a17487b3a072 1 6 (24431151990286) box13176_7_gram1 box13176_7_gram2
private theorem box13176_7_gram0_checked : box13176_7_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_7_start = true :=
  Tree.checkToFrom_split_eq box13176_7_gram0_run box13176_7_gram0_left_eq box13176_7_gram0_right_eq box13176_7_gram1_checked box13176_7_gram2_checked

def box13176_7 : CoherenceTree 12 := .box box13176_7_gram0

theorem box13176_7_checked : box13176_7.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box13176_7_gram0)
    box13176_7_start_eq box13176_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
