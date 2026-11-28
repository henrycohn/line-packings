module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29514 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29514_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29514Pattern row29514Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box29514_3_start : Option (Grid 12) := box29514_3_startRows.map Grid.ofRows
private theorem box29514_3_start_eq : (some (angleStart row29514Pattern row29514Cuts (205265626766245, 205635062673177))) = box29514_3_start := by decide +kernel

private def box29514_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_3_start.bind (run row29514Orientation.signs 13 0x954154702130637494b39743b043507195314270327073407310))).map Grid.toRows)
private def box29514_3_gram0_run0 : Option (Grid 12) := box29514_3_gram0_run0Rows.map Grid.ofRows
private theorem box29514_3_gram0_run0_eq : (box29514_3_start.bind (run row29514Orientation.signs 13 0x954154702130637494b39743b043507195314270327073407310)) = box29514_3_gram0_run0 := by decide +kernel

private theorem box29514_3_gram0_run : box29514_3_start.bind (run row29514Orientation.signs 13 0x954154702130637494b39743b043507195314270327073407310) = box29514_3_gram0_run0 :=
  box29514_3_gram0_run0_eq

private def box29514_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_3_gram0_run0 0 0 2 4 (-101809194821288) false).map Grid.toRows)
private def box29514_3_gram0_left : Option (Grid 12) := box29514_3_gram0_leftRows.map Grid.ofRows
private theorem box29514_3_gram0_left_eq : splitChild? row29514Orientation.signs box29514_3_gram0_run0 0 0 2 4 (-101809194821288) false = box29514_3_gram0_left := by decide +kernel

private def box29514_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_3_gram0_run0 0 0 2 4 (-101809194821288) true).map Grid.toRows)
private def box29514_3_gram0_right : Option (Grid 12) := box29514_3_gram0_rightRows.map Grid.ofRows
private theorem box29514_3_gram0_right_eq : splitChild? row29514Orientation.signs box29514_3_gram0_run0 0 0 2 4 (-101809194821288) true = box29514_3_gram0_right := by decide +kernel

private def box29514_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_3_gram0_left.bind (run row29514Orientation.signs 30 0x21b992a8a985b175b165b764b264a264a6536143214364726342a632b532b132324095ba4276a9856472b3429571b54042763274b1646472b0422140))).map Grid.toRows)
private def box29514_3_gram1_run0 : Option (Grid 12) := box29514_3_gram1_run0Rows.map Grid.ofRows
private theorem box29514_3_gram1_run0_eq : (box29514_3_gram0_left.bind (run row29514Orientation.signs 30 0x21b992a8a985b175b165b764b264a264a6536143214364726342a632b532b132324095ba4276a9856472b3429571b54042763274b1646472b0422140)) = box29514_3_gram1_run0 := by decide +kernel

private theorem box29514_3_gram1_run : box29514_3_gram0_left.bind (run row29514Orientation.signs 30 0x21b992a8a985b175b165b764b264a264a6536143214364726342a632b532b132324095ba4276a9856472b3429571b54042763274b1646472b0422140) = box29514_3_gram1_run0 :=
  box29514_3_gram1_run0_eq

def box29514_3_gram1 : Tree 12 := .close 30 0x21b992a8a985b175b165b764b264a264a6536143214364726342a632b532b132324095ba4276a9856472b3429571b54042763274b1646472b0422140
private theorem box29514_3_gram1_checked : box29514_3_gram1.checkToFrom row29514Orientation.signs (fun _ => false) box29514_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box29514_3_gram1_run (by decide +kernel)

private theorem box29514_3_gram2_run : box29514_3_gram0_right.bind (run row29514Orientation.signs 0 0x0) = box29514_3_gram0_right :=
  run_from_zero row29514Orientation.signs 0 box29514_3_gram0_right

private def box29514_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_3_gram0_right 0 0 2 4 (-59857067374599) false).map Grid.toRows)
private def box29514_3_gram2_left : Option (Grid 12) := box29514_3_gram2_leftRows.map Grid.ofRows
private theorem box29514_3_gram2_left_eq : splitChild? row29514Orientation.signs box29514_3_gram0_right 0 0 2 4 (-59857067374599) false = box29514_3_gram2_left := by decide +kernel

private def box29514_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_3_gram0_right 0 0 2 4 (-59857067374599) true).map Grid.toRows)
private def box29514_3_gram2_right : Option (Grid 12) := box29514_3_gram2_rightRows.map Grid.ofRows
private theorem box29514_3_gram2_right_eq : splitChild? row29514Orientation.signs box29514_3_gram0_right 0 0 2 4 (-59857067374599) true = box29514_3_gram2_right := by decide +kernel

private def box29514_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_3_gram2_left.bind (run row29514Orientation.signs 14 0xb54050415470b16550415470b54063406140b064b042604250416472))).map Grid.toRows)
private def box29514_3_gram3_run0 : Option (Grid 12) := box29514_3_gram3_run0Rows.map Grid.ofRows
private theorem box29514_3_gram3_run0_eq : (box29514_3_gram2_left.bind (run row29514Orientation.signs 14 0xb54050415470b16550415470b54063406140b064b042604250416472)) = box29514_3_gram3_run0 := by decide +kernel

private theorem box29514_3_gram3_run : box29514_3_gram2_left.bind (run row29514Orientation.signs 14 0xb54050415470b16550415470b54063406140b064b042604250416472) = box29514_3_gram3_run0 :=
  box29514_3_gram3_run0_eq

private def box29514_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_3_gram3_run0 0 0 2 4 (-80833131097944) false).map Grid.toRows)
private def box29514_3_gram3_left : Option (Grid 12) := box29514_3_gram3_leftRows.map Grid.ofRows
private theorem box29514_3_gram3_left_eq : splitChild? row29514Orientation.signs box29514_3_gram3_run0 0 0 2 4 (-80833131097944) false = box29514_3_gram3_left := by decide +kernel

private def box29514_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_3_gram3_run0 0 0 2 4 (-80833131097944) true).map Grid.toRows)
private def box29514_3_gram3_right : Option (Grid 12) := box29514_3_gram3_rightRows.map Grid.ofRows
private theorem box29514_3_gram3_right_eq : splitChild? row29514Orientation.signs box29514_3_gram3_run0 0 0 2 4 (-80833131097944) true = box29514_3_gram3_right := by decide +kernel

private def box29514_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_3_gram3_left.bind (run row29514Orientation.signs 21 0x914391b2943294b192b192313240b14021402130b16521b4b2643264b164b064614364726342b0426042))).map Grid.toRows)
private def box29514_3_gram4_run0 : Option (Grid 12) := box29514_3_gram4_run0Rows.map Grid.ofRows
private theorem box29514_3_gram4_run0_eq : (box29514_3_gram3_left.bind (run row29514Orientation.signs 21 0x914391b2943294b192b192313240b14021402130b16521b4b2643264b164b064614364726342b0426042)) = box29514_3_gram4_run0 := by decide +kernel

private theorem box29514_3_gram4_run : box29514_3_gram3_left.bind (run row29514Orientation.signs 21 0x914391b2943294b192b192313240b14021402130b16521b4b2643264b164b064614364726342b0426042) = box29514_3_gram4_run0 :=
  box29514_3_gram4_run0_eq

def box29514_3_gram4 : Tree 12 := .close 21 0x914391b2943294b192b192313240b14021402130b16521b4b2643264b164b064614364726342b0426042
private theorem box29514_3_gram4_checked : box29514_3_gram4.checkToFrom row29514Orientation.signs (fun _ => false) box29514_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box29514_3_gram4_run (by decide +kernel)

private def box29514_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_3_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240))).map Grid.toRows)
private def box29514_3_gram5_run0 : Option (Grid 12) := box29514_3_gram5_run0Rows.map Grid.ofRows
private theorem box29514_3_gram5_run0_eq : (box29514_3_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240)) = box29514_3_gram5_run0 := by decide +kernel

private theorem box29514_3_gram5_run : box29514_3_gram3_right.bind (run row29514Orientation.signs 3 0x312021433240) = box29514_3_gram5_run0 :=
  box29514_3_gram5_run0_eq

def box29514_3_gram5 : Tree 12 := .close 3 0x312021433240
private theorem box29514_3_gram5_checked : box29514_3_gram5.checkToFrom row29514Orientation.signs (fun _ => false) box29514_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box29514_3_gram5_run (by decide +kernel)

def box29514_3_gram3 : Tree 12 := .split 14 0xb54050415470b16550415470b54063406140b064b042604250416472 2 4 (-80833131097944) box29514_3_gram4 box29514_3_gram5
private theorem box29514_3_gram3_checked : box29514_3_gram3.checkToFrom row29514Orientation.signs (fun _ => false) box29514_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box29514_3_gram3_run box29514_3_gram3_left_eq box29514_3_gram3_right_eq box29514_3_gram4_checked box29514_3_gram5_checked

private def box29514_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_3_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29514_3_gram6_run0 : Option (Grid 12) := box29514_3_gram6_run0Rows.map Grid.ofRows
private theorem box29514_3_gram6_run0_eq : (box29514_3_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140)) = box29514_3_gram6_run0 := by decide +kernel

private theorem box29514_3_gram6_run : box29514_3_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140) = box29514_3_gram6_run0 :=
  box29514_3_gram6_run0_eq

def box29514_3_gram6 : Tree 12 := .close 3 0x432132402140
private theorem box29514_3_gram6_checked : box29514_3_gram6.checkToFrom row29514Orientation.signs (fun _ => false) box29514_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box29514_3_gram6_run (by decide +kernel)

def box29514_3_gram2 : Tree 12 := .split 0 0x0 2 4 (-59857067374599) box29514_3_gram3 box29514_3_gram6
private theorem box29514_3_gram2_checked : box29514_3_gram2.checkToFrom row29514Orientation.signs (fun _ => false) box29514_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box29514_3_gram2_run box29514_3_gram2_left_eq box29514_3_gram2_right_eq box29514_3_gram3_checked box29514_3_gram6_checked

def box29514_3_gram0 : Tree 12 := .split 13 0x954154702130637494b39743b043507195314270327073407310 2 4 (-101809194821288) box29514_3_gram1 box29514_3_gram2
private theorem box29514_3_gram0_checked : box29514_3_gram0.checkToFrom row29514Orientation.signs (fun _ => false) box29514_3_start = true :=
  Tree.checkToFrom_split_eq box29514_3_gram0_run box29514_3_gram0_left_eq box29514_3_gram0_right_eq box29514_3_gram1_checked box29514_3_gram2_checked

def box29514_3 : CoherenceTree 12 := .box box29514_3_gram0

theorem box29514_3_checked : box29514_3.withAngles row29514Pattern row29514Orientation.signs row29514Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29514Pattern) (s := row29514Orientation.signs) (cuts := row29514Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29514_3_gram0)
    box29514_3_start_eq box29514_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
