module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27959_8_start : Option (Grid 12) := box27959_8_startRows.map Grid.ofRows
private theorem box27959_8_start_eq : (some (angleStart row27959Pattern row27959Cuts (208590549928640, 208959985835573))) = box27959_8_start := by decide +kernel

private def box27959_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_start.bind (run row27959Orientation.signs 8 0x32107398215097a8a781a18484718541))).map Grid.toRows)
private def box27959_8_gram0_run0 : Option (Grid 12) := box27959_8_gram0_run0Rows.map Grid.ofRows
private theorem box27959_8_gram0_run0_eq : (box27959_8_start.bind (run row27959Orientation.signs 8 0x32107398215097a8a781a18484718541)) = box27959_8_gram0_run0 := by decide +kernel

private theorem box27959_8_gram0_run : box27959_8_start.bind (run row27959Orientation.signs 8 0x32107398215097a8a781a18484718541) = box27959_8_gram0_run0 :=
  box27959_8_gram0_run0_eq

private def box27959_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_8_gram0_run0 0 0 3 7 (97896084844835) false).map Grid.toRows)
private def box27959_8_gram0_left : Option (Grid 12) := box27959_8_gram0_leftRows.map Grid.ofRows
private theorem box27959_8_gram0_left_eq : splitChild? row27959Orientation.signs box27959_8_gram0_run0 0 0 3 7 (97896084844835) false = box27959_8_gram0_left := by decide +kernel

private def box27959_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_8_gram0_run0 0 0 3 7 (97896084844835) true).map Grid.toRows)
private def box27959_8_gram0_right : Option (Grid 12) := box27959_8_gram0_rightRows.map Grid.ofRows
private theorem box27959_8_gram0_right_eq : splitChild? row27959Orientation.signs box27959_8_gram0_run0 0 0 3 7 (97896084844835) true = box27959_8_gram0_right := by decide +kernel

private theorem box27959_8_gram1_run : box27959_8_gram0_left.bind (run row27959Orientation.signs 0 0x0) = box27959_8_gram0_left :=
  run_from_zero row27959Orientation.signs 0 box27959_8_gram0_left

private def box27959_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_8_gram0_left 0 0 3 7 (62789188473581) false).map Grid.toRows)
private def box27959_8_gram1_left : Option (Grid 12) := box27959_8_gram1_leftRows.map Grid.ofRows
private theorem box27959_8_gram1_left_eq : splitChild? row27959Orientation.signs box27959_8_gram0_left 0 0 3 7 (62789188473581) false = box27959_8_gram1_left := by decide +kernel

private def box27959_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_8_gram0_left 0 0 3 7 (62789188473581) true).map Grid.toRows)
private def box27959_8_gram1_right : Option (Grid 12) := box27959_8_gram1_rightRows.map Grid.ofRows
private theorem box27959_8_gram1_right_eq : splitChild? row27959Orientation.signs box27959_8_gram0_left 0 0 3 7 (62789188473581) true = box27959_8_gram1_right := by decide +kernel

private def box27959_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram1_left.bind (run row27959Orientation.signs 15 0x9781917397815341923052739173a2539143437132704375978353717031))).map Grid.toRows)
private def box27959_8_gram2_run0 : Option (Grid 12) := box27959_8_gram2_run0Rows.map Grid.ofRows
private theorem box27959_8_gram2_run0_eq : (box27959_8_gram1_left.bind (run row27959Orientation.signs 15 0x9781917397815341923052739173a2539143437132704375978353717031)) = box27959_8_gram2_run0 := by decide +kernel

private theorem box27959_8_gram2_run : box27959_8_gram1_left.bind (run row27959Orientation.signs 15 0x9781917397815341923052739173a2539143437132704375978353717031) = box27959_8_gram2_run0 :=
  box27959_8_gram2_run0_eq

private def box27959_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_8_gram2_run0 0 0 3 7 (45235740287954) false).map Grid.toRows)
private def box27959_8_gram2_left : Option (Grid 12) := box27959_8_gram2_leftRows.map Grid.ofRows
private theorem box27959_8_gram2_left_eq : splitChild? row27959Orientation.signs box27959_8_gram2_run0 0 0 3 7 (45235740287954) false = box27959_8_gram2_left := by decide +kernel

private def box27959_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_8_gram2_run0 0 0 3 7 (45235740287954) true).map Grid.toRows)
private def box27959_8_gram2_right : Option (Grid 12) := box27959_8_gram2_rightRows.map Grid.ofRows
private theorem box27959_8_gram2_right_eq : splitChild? row27959Orientation.signs box27959_8_gram2_run0 0 0 3 7 (45235740287954) true = box27959_8_gram2_right := by decide +kernel

private def box27959_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram2_left.bind (run row27959Orientation.signs 32 0x321021a932b7b397a2b692b6b2a696a5a184ba74a7939573b273927391732173b753b453a253a3529781847153413270b397a2b69783b273527391738173ba53b753a253a3525371437170313270))).map Grid.toRows)
private def box27959_8_gram3_run0 : Option (Grid 12) := box27959_8_gram3_run0Rows.map Grid.ofRows
private theorem box27959_8_gram3_run0_eq : (box27959_8_gram2_left.bind (run row27959Orientation.signs 32 0x321021a932b7b397a2b692b6b2a696a5a184ba74a7939573b273927391732173b753b453a253a3529781847153413270b397a2b69783b273527391738173ba53b753a253a3525371437170313270)) = box27959_8_gram3_run0 := by decide +kernel

private def box27959_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram3_run0.bind (run row27959Orientation.signs 7 0x321021a932b7b397a2b692b6b2a6))).map Grid.toRows)
private def box27959_8_gram3_run32 : Option (Grid 12) := box27959_8_gram3_run32Rows.map Grid.ofRows
private theorem box27959_8_gram3_run32_eq : (box27959_8_gram3_run0.bind (run row27959Orientation.signs 7 0x321021a932b7b397a2b692b6b2a6)) = box27959_8_gram3_run32 := by decide +kernel

private theorem box27959_8_gram3_run : box27959_8_gram2_left.bind (run row27959Orientation.signs 39 0x321021a932b7b397a2b692b6b2a696a5a184ba74a7939573b273927391732173b753b453a253a3529781847153413270b397a2b69783b273527391738173ba53b753a253a3525371437170313270) = box27959_8_gram3_run32 :=
  run_from_eq row27959Orientation.signs 32 7 0x321021a932b7b397a2b692b6b2a696a5a184ba74a7939573b273927391732173b753b453a253a3529781847153413270b397a2b69783b273527391738173ba53b753a253a3525371437170313270 box27959_8_gram3_run0_eq (box27959_8_gram3_run32_eq)

def box27959_8_gram3 : Tree 12 := .close 39 0x321021a932b7b397a2b692b6b2a696a5a184ba74a7939573b273927391732173b753b453a253a3529781847153413270b397a2b69783b273527391738173ba53b753a253a3525371437170313270
private theorem box27959_8_gram3_checked : box27959_8_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27959_8_gram3_run (by decide +kernel)

private def box27959_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram2_right.bind (run row27959Orientation.signs 32 0x421042a921a9a2b692b6b2a696b4ba74a174a793b273927391732173b753b453a2534253a3529471534140313270b397a2b69783b2735273ba53b753a3525371437170313270))).map Grid.toRows)
private def box27959_8_gram4_run0 : Option (Grid 12) := box27959_8_gram4_run0Rows.map Grid.ofRows
private theorem box27959_8_gram4_run0_eq : (box27959_8_gram2_right.bind (run row27959Orientation.signs 32 0x421042a921a9a2b692b6b2a696b4ba74a174a793b273927391732173b753b453a2534253a3529471534140313270b397a2b69783b2735273ba53b753a3525371437170313270)) = box27959_8_gram4_run0 := by decide +kernel

private def box27959_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram4_run0.bind (run row27959Orientation.signs 3 0x421042a921a9))).map Grid.toRows)
private def box27959_8_gram4_run32 : Option (Grid 12) := box27959_8_gram4_run32Rows.map Grid.ofRows
private theorem box27959_8_gram4_run32_eq : (box27959_8_gram4_run0.bind (run row27959Orientation.signs 3 0x421042a921a9)) = box27959_8_gram4_run32 := by decide +kernel

private theorem box27959_8_gram4_run : box27959_8_gram2_right.bind (run row27959Orientation.signs 35 0x421042a921a9a2b692b6b2a696b4ba74a174a793b273927391732173b753b453a2534253a3529471534140313270b397a2b69783b2735273ba53b753a3525371437170313270) = box27959_8_gram4_run32 :=
  run_from_eq row27959Orientation.signs 32 3 0x421042a921a9a2b692b6b2a696b4ba74a174a793b273927391732173b753b453a2534253a3529471534140313270b397a2b69783b2735273ba53b753a3525371437170313270 box27959_8_gram4_run0_eq (box27959_8_gram4_run32_eq)

def box27959_8_gram4 : Tree 12 := .close 35 0x421042a921a9a2b692b6b2a696b4ba74a174a793b273927391732173b753b453a2534253a3529471534140313270b397a2b69783b2735273ba53b753a3525371437170313270
private theorem box27959_8_gram4_checked : box27959_8_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box27959_8_gram4_run (by decide +kernel)

def box27959_8_gram2 : Tree 12 := .split 15 0x9781917397815341923052739173a2539143437132704375978353717031 3 7 (45235740287954) box27959_8_gram3 box27959_8_gram4
private theorem box27959_8_gram2_checked : box27959_8_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27959_8_gram2_run box27959_8_gram2_left_eq box27959_8_gram2_right_eq box27959_8_gram3_checked box27959_8_gram4_checked

private def box27959_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram1_right.bind (run row27959Orientation.signs 10 0xa7849283827384713270b8974375978381737031))).map Grid.toRows)
private def box27959_8_gram5_run0 : Option (Grid 12) := box27959_8_gram5_run0Rows.map Grid.ofRows
private theorem box27959_8_gram5_run0_eq : (box27959_8_gram1_right.bind (run row27959Orientation.signs 10 0xa7849283827384713270b8974375978381737031)) = box27959_8_gram5_run0 := by decide +kernel

private theorem box27959_8_gram5_run : box27959_8_gram1_right.bind (run row27959Orientation.signs 10 0xa7849283827384713270b8974375978381737031) = box27959_8_gram5_run0 :=
  box27959_8_gram5_run0_eq

private def box27959_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_8_gram5_run0 0 0 3 7 (80342636659208) false).map Grid.toRows)
private def box27959_8_gram5_left : Option (Grid 12) := box27959_8_gram5_leftRows.map Grid.ofRows
private theorem box27959_8_gram5_left_eq : splitChild? row27959Orientation.signs box27959_8_gram5_run0 0 0 3 7 (80342636659208) false = box27959_8_gram5_left := by decide +kernel

private def box27959_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_8_gram5_run0 0 0 3 7 (80342636659208) true).map Grid.toRows)
private def box27959_8_gram5_right : Option (Grid 12) := box27959_8_gram5_rightRows.map Grid.ofRows
private theorem box27959_8_gram5_right_eq : splitChild? row27959Orientation.signs box27959_8_gram5_run0 0 0 3 7 (80342636659208) true = box27959_8_gram5_right := by decide +kernel

private def box27959_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram5_left.bind (run row27959Orientation.signs 26 0x312021a93297a2b692b6b2a696b4ba74a274a174b27392739173b753b4534253a791947153413270a18497839173817343717031))).map Grid.toRows)
private def box27959_8_gram6_run0 : Option (Grid 12) := box27959_8_gram6_run0Rows.map Grid.ofRows
private theorem box27959_8_gram6_run0_eq : (box27959_8_gram5_left.bind (run row27959Orientation.signs 26 0x312021a93297a2b692b6b2a696b4ba74a274a174b27392739173b753b4534253a791947153413270a18497839173817343717031)) = box27959_8_gram6_run0 := by decide +kernel

private theorem box27959_8_gram6_run : box27959_8_gram5_left.bind (run row27959Orientation.signs 26 0x312021a93297a2b692b6b2a696b4ba74a274a174b27392739173b753b4534253a791947153413270a18497839173817343717031) = box27959_8_gram6_run0 :=
  box27959_8_gram6_run0_eq

def box27959_8_gram6 : Tree 12 := .close 26 0x312021a93297a2b692b6b2a696b4ba74a274a174b27392739173b753b4534253a791947153413270a18497839173817343717031
private theorem box27959_8_gram6_checked : box27959_8_gram6.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27959_8_gram6_run (by decide +kernel)

private def box27959_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram5_right.bind (run row27959Orientation.signs 32 0x42a8a2b6ba53b253a543a352a2818271427121305287a2b6a395ba84b8739573b753b453b2538571847182715271534132702130978381734253437132717031))).map Grid.toRows)
private def box27959_8_gram7_run0 : Option (Grid 12) := box27959_8_gram7_run0Rows.map Grid.ofRows
private theorem box27959_8_gram7_run0_eq : (box27959_8_gram5_right.bind (run row27959Orientation.signs 32 0x42a8a2b6ba53b253a543a352a2818271427121305287a2b6a395ba84b8739573b753b453b2538571847182715271534132702130978381734253437132717031)) = box27959_8_gram7_run0 := by decide +kernel

private theorem box27959_8_gram7_run : box27959_8_gram5_right.bind (run row27959Orientation.signs 32 0x42a8a2b6ba53b253a543a352a2818271427121305287a2b6a395ba84b8739573b753b453b2538571847182715271534132702130978381734253437132717031) = box27959_8_gram7_run0 :=
  box27959_8_gram7_run0_eq

def box27959_8_gram7 : Tree 12 := .close 32 0x42a8a2b6ba53b253a543a352a2818271427121305287a2b6a395ba84b8739573b753b453b2538571847182715271534132702130978381734253437132717031
private theorem box27959_8_gram7_checked : box27959_8_gram7.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27959_8_gram7_run (by decide +kernel)

def box27959_8_gram5 : Tree 12 := .split 10 0xa7849283827384713270b8974375978381737031 3 7 (80342636659208) box27959_8_gram6 box27959_8_gram7
private theorem box27959_8_gram5_checked : box27959_8_gram5.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27959_8_gram5_run box27959_8_gram5_left_eq box27959_8_gram5_right_eq box27959_8_gram6_checked box27959_8_gram7_checked

def box27959_8_gram1 : Tree 12 := .split 0 0x0 3 7 (62789188473581) box27959_8_gram2 box27959_8_gram5
private theorem box27959_8_gram1_checked : box27959_8_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_8_gram1_run box27959_8_gram1_left_eq box27959_8_gram1_right_eq box27959_8_gram2_checked box27959_8_gram5_checked

private def box27959_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram0_right.bind (run row27959Orientation.signs 32 0x21a8a2b6a18482738173ba53b253a352a15253715271a340213032107398b397a084b79397838073a0626052a2818271705140517031502121303210739897832173b753504343713271))).map Grid.toRows)
private def box27959_8_gram8_run0 : Option (Grid 12) := box27959_8_gram8_run0Rows.map Grid.ofRows
private theorem box27959_8_gram8_run0_eq : (box27959_8_gram0_right.bind (run row27959Orientation.signs 32 0x21a8a2b6a18482738173ba53b253a352a15253715271a340213032107398b397a084b79397838073a0626052a2818271705140517031502121303210739897832173b753504343713271)) = box27959_8_gram8_run0 := by decide +kernel

private def box27959_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_8_gram8_run0.bind (run row27959Orientation.signs 5 0x21a8a2b6a18482738173))).map Grid.toRows)
private def box27959_8_gram8_run32 : Option (Grid 12) := box27959_8_gram8_run32Rows.map Grid.ofRows
private theorem box27959_8_gram8_run32_eq : (box27959_8_gram8_run0.bind (run row27959Orientation.signs 5 0x21a8a2b6a18482738173)) = box27959_8_gram8_run32 := by decide +kernel

private theorem box27959_8_gram8_run : box27959_8_gram0_right.bind (run row27959Orientation.signs 37 0x21a8a2b6a18482738173ba53b253a352a15253715271a340213032107398b397a084b79397838073a0626052a2818271705140517031502121303210739897832173b753504343713271) = box27959_8_gram8_run32 :=
  run_from_eq row27959Orientation.signs 32 5 0x21a8a2b6a18482738173ba53b253a352a15253715271a340213032107398b397a084b79397838073a0626052a2818271705140517031502121303210739897832173b753504343713271 box27959_8_gram8_run0_eq (box27959_8_gram8_run32_eq)

def box27959_8_gram8 : Tree 12 := .close 37 0x21a8a2b6a18482738173ba53b253a352a15253715271a340213032107398b397a084b79397838073a0626052a2818271705140517031502121303210739897832173b753504343713271
private theorem box27959_8_gram8_checked : box27959_8_gram8.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_8_gram8_run (by decide +kernel)

def box27959_8_gram0 : Tree 12 := .split 8 0x32107398215097a8a781a18484718541 3 7 (97896084844835) box27959_8_gram1 box27959_8_gram8
private theorem box27959_8_gram0_checked : box27959_8_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_8_start = true :=
  Tree.checkToFrom_split_eq box27959_8_gram0_run box27959_8_gram0_left_eq box27959_8_gram0_right_eq box27959_8_gram1_checked box27959_8_gram8_checked

def box27959_8 : CoherenceTree 12 := .box box27959_8_gram0

theorem box27959_8_checked : box27959_8.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27959_8_gram0)
    box27959_8_start_eq box27959_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
