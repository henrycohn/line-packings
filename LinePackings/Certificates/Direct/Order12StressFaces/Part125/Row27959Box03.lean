module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27959Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27959 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27959_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27959Pattern row27959Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27959_3_start : Option (Grid 12) := box27959_3_startRows.map Grid.ofRows
private theorem box27959_3_start_eq : (some (angleStart row27959Pattern row27959Cuts (206743370393976, 207112806300908))) = box27959_3_start := by decide +kernel

private def box27959_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_3_start.bind (run row27959Orientation.signs 7 0x7398215097a8a781a041a1848471))).map Grid.toRows)
private def box27959_3_gram0_run0 : Option (Grid 12) := box27959_3_gram0_run0Rows.map Grid.ofRows
private theorem box27959_3_gram0_run0_eq : (box27959_3_start.bind (run row27959Orientation.signs 7 0x7398215097a8a781a041a1848471)) = box27959_3_gram0_run0 := by decide +kernel

private theorem box27959_3_gram0_run : box27959_3_start.bind (run row27959Orientation.signs 7 0x7398215097a8a781a041a1848471) = box27959_3_gram0_run0 :=
  box27959_3_gram0_run0_eq

private def box27959_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_3_gram0_run0 0 0 3 7 (91907571274512) false).map Grid.toRows)
private def box27959_3_gram0_left : Option (Grid 12) := box27959_3_gram0_leftRows.map Grid.ofRows
private theorem box27959_3_gram0_left_eq : splitChild? row27959Orientation.signs box27959_3_gram0_run0 0 0 3 7 (91907571274512) false = box27959_3_gram0_left := by decide +kernel

private def box27959_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_3_gram0_run0 0 0 3 7 (91907571274512) true).map Grid.toRows)
private def box27959_3_gram0_right : Option (Grid 12) := box27959_3_gram0_rightRows.map Grid.ofRows
private theorem box27959_3_gram0_right_eq : splitChild? row27959Orientation.signs box27959_3_gram0_run0 0 0 3 7 (91907571274512) true = box27959_3_gram0_right := by decide +kernel

private def box27959_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_3_gram0_left.bind (run row27959Orientation.signs 2 0x43759783))).map Grid.toRows)
private def box27959_3_gram1_run0 : Option (Grid 12) := box27959_3_gram1_run0Rows.map Grid.ofRows
private theorem box27959_3_gram1_run0_eq : (box27959_3_gram0_left.bind (run row27959Orientation.signs 2 0x43759783)) = box27959_3_gram1_run0 := by decide +kernel

private theorem box27959_3_gram1_run : box27959_3_gram0_left.bind (run row27959Orientation.signs 2 0x43759783) = box27959_3_gram1_run0 :=
  box27959_3_gram1_run0_eq

private def box27959_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_3_gram1_run0 0 0 3 7 (57069302836302) false).map Grid.toRows)
private def box27959_3_gram1_left : Option (Grid 12) := box27959_3_gram1_leftRows.map Grid.ofRows
private theorem box27959_3_gram1_left_eq : splitChild? row27959Orientation.signs box27959_3_gram1_run0 0 0 3 7 (57069302836302) false = box27959_3_gram1_left := by decide +kernel

private def box27959_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27959Orientation.signs box27959_3_gram1_run0 0 0 3 7 (57069302836302) true).map Grid.toRows)
private def box27959_3_gram1_right : Option (Grid 12) := box27959_3_gram1_rightRows.map Grid.ofRows
private theorem box27959_3_gram1_right_eq : splitChild? row27959Orientation.signs box27959_3_gram1_run0 0 0 3 7 (57069302836302) true = box27959_3_gram1_right := by decide +kernel

private def box27959_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_3_gram1_left.bind (run row27959Orientation.signs 21 0x90a4a0529471a2b6b27352739173ba53b753a253a053a352978153414031327091739143437150717031))).map Grid.toRows)
private def box27959_3_gram2_run0 : Option (Grid 12) := box27959_3_gram2_run0Rows.map Grid.ofRows
private theorem box27959_3_gram2_run0_eq : (box27959_3_gram1_left.bind (run row27959Orientation.signs 21 0x90a4a0529471a2b6b27352739173ba53b753a253a053a352978153414031327091739143437150717031)) = box27959_3_gram2_run0 := by decide +kernel

private theorem box27959_3_gram2_run : box27959_3_gram1_left.bind (run row27959Orientation.signs 21 0x90a4a0529471a2b6b27352739173ba53b753a253a053a352978153414031327091739143437150717031) = box27959_3_gram2_run0 :=
  box27959_3_gram2_run0_eq

def box27959_3_gram2 : Tree 12 := .close 21 0x90a4a0529471a2b6b27352739173ba53b753a253a053a352978153414031327091739143437150717031
private theorem box27959_3_gram2_checked : box27959_3_gram2.checkToFrom row27959Orientation.signs (fun _ => false) box27959_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27959_3_gram2_run (by decide +kernel)

private def box27959_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_3_gram1_right.bind (run row27959Orientation.signs 32 0x7594957495b2954194a0b2a6ba53a072a352a28182712190a2b692b6b2a6ba53a753a352a28182712190a2b692b6b2a696b49273ba53a352a781a2819471a2b6a184a08492838273917321739073ba53b253a352847153414031327097838173807343717031))).map Grid.toRows)
private def box27959_3_gram3_run0 : Option (Grid 12) := box27959_3_gram3_run0Rows.map Grid.ofRows
private theorem box27959_3_gram3_run0_eq : (box27959_3_gram1_right.bind (run row27959Orientation.signs 32 0x7594957495b2954194a0b2a6ba53a072a352a28182712190a2b692b6b2a6ba53a753a352a28182712190a2b692b6b2a696b49273ba53a352a781a2819471a2b6a184a08492838273917321739073ba53b253a352847153414031327097838173807343717031)) = box27959_3_gram3_run0 := by decide +kernel

private def box27959_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_3_gram3_run0.bind (run row27959Orientation.signs 19 0x7594957495b2954194a0b2a6ba53a072a352a28182712190a2b692b6b2a6ba53a753a352a281))).map Grid.toRows)
private def box27959_3_gram3_run32 : Option (Grid 12) := box27959_3_gram3_run32Rows.map Grid.ofRows
private theorem box27959_3_gram3_run32_eq : (box27959_3_gram3_run0.bind (run row27959Orientation.signs 19 0x7594957495b2954194a0b2a6ba53a072a352a28182712190a2b692b6b2a6ba53a753a352a281)) = box27959_3_gram3_run32 := by decide +kernel

private theorem box27959_3_gram3_run : box27959_3_gram1_right.bind (run row27959Orientation.signs 51 0x7594957495b2954194a0b2a6ba53a072a352a28182712190a2b692b6b2a6ba53a753a352a28182712190a2b692b6b2a696b49273ba53a352a781a2819471a2b6a184a08492838273917321739073ba53b253a352847153414031327097838173807343717031) = box27959_3_gram3_run32 :=
  run_from_eq row27959Orientation.signs 32 19 0x7594957495b2954194a0b2a6ba53a072a352a28182712190a2b692b6b2a6ba53a753a352a28182712190a2b692b6b2a696b49273ba53a352a781a2819471a2b6a184a08492838273917321739073ba53b253a352847153414031327097838173807343717031 box27959_3_gram3_run0_eq (box27959_3_gram3_run32_eq)

def box27959_3_gram3 : Tree 12 := .close 51 0x7594957495b2954194a0b2a6ba53a072a352a28182712190a2b692b6b2a6ba53a753a352a28182712190a2b692b6b2a696b49273ba53a352a781a2819471a2b6a184a08492838273917321739073ba53b253a352847153414031327097838173807343717031
private theorem box27959_3_gram3_checked : box27959_3_gram3.checkToFrom row27959Orientation.signs (fun _ => false) box27959_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27959_3_gram3_run (by decide +kernel)

def box27959_3_gram1 : Tree 12 := .split 2 0x43759783 3 7 (57069302836302) box27959_3_gram2 box27959_3_gram3
private theorem box27959_3_gram1_checked : box27959_3_gram1.checkToFrom row27959Orientation.signs (fun _ => false) box27959_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27959_3_gram1_run box27959_3_gram1_left_eq box27959_3_gram1_right_eq box27959_3_gram2_checked box27959_3_gram3_checked

private def box27959_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27959_3_gram0_right.bind (run row27959Orientation.signs 21 0xa2b6ba53b253a352a281537182715271a341213032107398a18497838173213032107398978343713271))).map Grid.toRows)
private def box27959_3_gram4_run0 : Option (Grid 12) := box27959_3_gram4_run0Rows.map Grid.ofRows
private theorem box27959_3_gram4_run0_eq : (box27959_3_gram0_right.bind (run row27959Orientation.signs 21 0xa2b6ba53b253a352a281537182715271a341213032107398a18497838173213032107398978343713271)) = box27959_3_gram4_run0 := by decide +kernel

private theorem box27959_3_gram4_run : box27959_3_gram0_right.bind (run row27959Orientation.signs 21 0xa2b6ba53b253a352a281537182715271a341213032107398a18497838173213032107398978343713271) = box27959_3_gram4_run0 :=
  box27959_3_gram4_run0_eq

def box27959_3_gram4 : Tree 12 := .close 21 0xa2b6ba53b253a352a281537182715271a341213032107398a18497838173213032107398978343713271
private theorem box27959_3_gram4_checked : box27959_3_gram4.checkToFrom row27959Orientation.signs (fun _ => false) box27959_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box27959_3_gram4_run (by decide +kernel)

def box27959_3_gram0 : Tree 12 := .split 7 0x7398215097a8a781a041a1848471 3 7 (91907571274512) box27959_3_gram1 box27959_3_gram4
private theorem box27959_3_gram0_checked : box27959_3_gram0.checkToFrom row27959Orientation.signs (fun _ => false) box27959_3_start = true :=
  Tree.checkToFrom_split_eq box27959_3_gram0_run box27959_3_gram0_left_eq box27959_3_gram0_right_eq box27959_3_gram1_checked box27959_3_gram4_checked

def box27959_3 : CoherenceTree 12 := .box box27959_3_gram0

theorem box27959_3_checked : box27959_3.withAngles row27959Pattern row27959Orientation.signs row27959Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27959Pattern) (s := row27959Orientation.signs) (cuts := row27959Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27959_3_gram0)
    box27959_3_start_eq box27959_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
